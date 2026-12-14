module
public import GMM
public import GMMReferences
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

section PartEmpirical
noncomputable section
namespace GMM.VC
open MeasureTheory Finset
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] {n : ℕ}

def empirical (z : Fin n → X) : Measure X :=
  ((n : ℝ≥0∞)⁻¹) • (∑ i, Measure.dirac (z i))

theorem empirical_probability (hn : 0 < n) (z : Fin n → X) :
    IsProbabilityMeasure (empirical z) := by
  constructor
  rw [empirical,Measure.smul_apply, Measure.finsetSum_apply]
  simp [hn.ne', ENNReal.inv_mul_cancel]

theorem integral_empirical (hn : 0 < n) (z : Fin n → X) (f : X → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂empirical z) = (∑ i, f (z i))/n := by
  have _ := empirical_probability hn z
  rw [empirical,integral_smul_measure,integral_finsetSum_measure]
  · simp [integral_dirac' f _ hf.stronglyMeasurable,ENNReal.toReal_inv,smul_eq_mul,
      div_eq_mul_inv,mul_comm]
  · exact fun _ _ => integrable_dirac' hf.stronglyMeasurable (by simp)

theorem empirical_real (hn : 0 < n) (z : Fin n → X) (S : Set X) (hS : MeasurableSet S) :
    (empirical z).real S = (∑ i, S.indicator (fun _ => (1:ℝ)) (z i)) / n := by
  rw [← integral_indicator_one hS]
  exact integral_empirical hn z _ (measurable_const.indicator hS)

end GMM.VC
end
end PartEmpirical

section PartLayerFit
noncomputable section
namespace GMM.Concentration
open MeasureTheory Finset GMM.Fit

variable {X : Type*} [MeasurableSpace X] {r n m : ℕ}
  {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem tail_integrable (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ) (R : ℝ) :
    IntegrableOn (fun t => μ.real {x | t ≤ f x}) (Set.Ioc 0 R) := by
  have hm : Antitone (fun t => μ.real {x | t ≤ f x}) :=
    fun _ _ ht => measureReal_mono fun _ h => ht.trans h
  apply Integrable.of_bound hm.measurable.aestronglyMeasurable 1
  refine Filter.Eventually.of_forall (fun t => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

private theorem layer {f : X → ℝ} (hf : Measurable f) {R D : ℝ} (hR : 0 ≤ R)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ R)
    (hd : ∀ t ∈ Set.Ioc 0 R, |μ.real {x | t ≤ f x} - ν.real {x | t ≤ f x}| ≤ D) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ D * R := by
  have hl (ρ : Measure X) [IsProbabilityMeasure ρ] :
      (∫ x, f x ∂ρ) = ∫ t in Set.Ioc 0 R, ρ.real {x | t ≤ f x} := by
    have hi : Integrable f ρ := Integrable.of_bound hf.aestronglyMeasurable R
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]
        exact (hb x).2)
    exact hi.integral_eq_integral_Ioc_meas_le
      (Filter.Eventually.of_forall fun x => (hb x).1) (Filter.Eventually.of_forall fun x => (hb x).2)
  rw [hl μ,hl ν,← integral_sub (tail_integrable μ f R) (tail_integrable ν f R)]
  have h : ∀ᵐ t ∂volume.restrict (Set.Ioc (0:ℝ) R),
      ‖μ.real {x | t ≤ f x} - ν.real {x | t ≤ f x}‖ ≤ D := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact hd t ht
  simpa [Real.norm_eq_abs, Measure.real, Real.volume_Ioc, hR] using
    norm_integral_le_of_norm_le_const h

private def cut (f g : X → ℝ) (R : ℝ) := {x | 0 ≤ g x}.indicator (fun x => f x + R)

private theorem cut_meas {f g : X → ℝ} {R : ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (cut f g R) :=
  (hf.add measurable_const).indicator (measurableSet_le measurable_const hg)

omit [MeasurableSpace X] in
private theorem cut_bound {f g : X → ℝ} {R : ℝ} (hR : 0 ≤ R) (hb : ∀ x, |f x| ≤ R) (x : X) :
    0 ≤ cut f g R x ∧ cut f g R x ≤ 2*R := by
  unfold cut
  by_cases h : 0 ≤ g x
  · rw [Set.indicator_of_mem (show x ∈ {x | 0 ≤ g x} from h)]
    constructor <;> linarith [(abs_le.mp (hb x)).1, (abs_le.mp (hb x)).2]
  · rw [Set.indicator_of_notMem (show x ∉ {x | 0 ≤ g x} from h)]
    exact ⟨le_rfl,by positivity⟩

private theorem cut_error {f g : X → ℝ} {D R : ℝ} (hf : Measurable f) (hg : Measurable g)
    (hR : 0 ≤ R) (hb : ∀ x, |f x| ≤ R)
    (h : ∀ t : ℝ, |μ.real {x | 0 ≤ g x ∧ t ≤ f x} - ν.real {x | 0 ≤ g x ∧ t ≤ f x}| ≤ D) :
    |(∫ x, cut f g R x ∂μ) - ∫ x, cut f g R x ∂ν| ≤ D * (2*R) := by
  apply layer (cut_meas hf hg) (by positivity) (cut_bound hR hb)
  intro t ht
  have he : {x | t ≤ cut f g R x} = {x | 0 ≤ g x ∧ t-R ≤ f x} := by
    ext x
    by_cases h : 0 ≤ g x
    · simp [cut,h]
    · simp [cut,h,ht.1.not_ge]
  rw [he]
  exact h (t-R)

private theorem cut_formula (μ : Measure X) [IsProbabilityMeasure μ]
    {f g : X → ℝ} {R : ℝ} (hf : Measurable f) (hg : Measurable g)
    (hR : 0 ≤ R) (hb : ∀ x, |f x| ≤ R) :
    (∫ x, f x * sgn (g x) ∂μ) =
      (∫ x, cut f g R x ∂μ) - (∫ x, cut (-f) g R x ∂μ) +
      (∫ x, cut (-f) (fun _ => 0) R x ∂μ) - R := by
  have hi {u v : X → ℝ} (hu : Measurable u) (hv : Measurable v) (h : ∀ x, |u x| ≤ R) :
      Integrable (cut u v R) μ := by
    apply Integrable.of_bound (cut_meas hu hv).aestronglyMeasurable (2*R)
    refine Filter.Eventually.of_forall fun x => ?_
    have he := cut_bound (g := v) hR h x
    rw [Real.norm_eq_abs,abs_of_nonneg he.1]
    exact he.2
  have hb' : ∀ x, |(-f) x| ≤ R := by simpa using hb
  have ha := hi hf hg hb
  have hb'' := hi hf.neg hg hb'
  have hc := hi hf.neg (measurable_const (a := (0:ℝ))) hb'
  have hf' : (fun x => f x * sgn (g x)) = fun x =>
      cut f g R x - cut (-f) g R x + cut (-f) (fun _ => 0) R x - R := by
    funext x
    rcases lt_or_ge (g x) 0 with h|h
    · simp [cut,sgn,h,h.not_ge]
    · simp [cut,sgn,h,h.not_gt]
  have hsub : Integrable (fun x => cut f g R x - cut (-f) g R x) μ := ha.sub hb''
  have hadd : Integrable (fun x => cut f g R x - cut (-f) g R x + cut (-f) (fun _ => 0) R x) μ :=
    hsub.add hc
  rw [hf',integral_sub hadd (integrable_const R),integral_add hsub hc,integral_sub ha hb'']
  simp

/-- Indicator discrepancy for intersections of two affine halfspaces. -/
def HalfspaceBound (μ ν : Measure X) (Z : X → V r) (D : ℝ) : Prop :=
  ∀ a u : V r, ∀ s t : ℝ,
    |μ.real {x | s ≤ score Z u x ∧ t ≤ score Z a x} -
      ν.real {x | s ≤ score Z u x ∧ t ≤ score Z a x}| ≤ D

variable {Z : X → V r} {D R : ℝ}

/-- Three bounded layers suffice for a signed linear score, including at
atoms on the separating hyperplane. -/
theorem HalfspaceBound.signed (h : HalfspaceBound μ ν Z D)
    (hZ : ∀ a, Measurable (score Z a)) (hR : 0 ≤ R) (a u : V r)
    (hb : ∀ x, |score Z a x| ≤ R) :
    |(∫ x, score Z a x * sgn (score Z u x) ∂μ) -
      ∫ x, score Z a x * sgn (score Z u x) ∂ν| ≤ 6 * R * D := by
  have hn : score Z (-a) = -score Z a := by funext x; simp [score]
  have hz : score Z 0 = fun _ => 0 := by funext x; simp [score]
  have hb' : ∀ x, |(-score Z a) x| ≤ R := by simpa using hb
  have h₁ := cut_error (hZ a) (hZ u) hR hb (h a u 0)
  have h₂ := cut_error (hZ a).neg (hZ u) hR hb' (D := D) (μ := μ) (ν := ν)
    (by simpa only [hn] using h (-a) u 0)
  have h₃ := cut_error (hZ a).neg (measurable_const (a := (0:ℝ))) hR hb' (D := D) (μ := μ) (ν := ν)
    (by simpa only [hn,hz] using h (-a) 0 0)
  rw [cut_formula μ (hZ a) (hZ u) hR hb,cut_formula ν (hZ a) (hZ u) hR hb]
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

theorem HalfspaceBound.sign (h : HalfspaceBound μ ν Z D)
    (hZ : ∀ a, Measurable (score Z a)) (u : V r) :
    |(∫ x, sgn (score Z u x) ∂μ) - ∫ x, sgn (score Z u x) ∂ν| ≤ 2 * D := by
  let S := {x | 0 ≤ score Z u x}
  have hS : MeasurableSet S := measurableSet_le measurable_const (hZ _)
  have h₁ : |μ.real S - ν.real S| ≤ D := by simpa [S] using h u u 0 0
  have he (ρ : Measure X) [IsProbabilityMeasure ρ] :
      (∫ x, sgn (score Z u x) ∂ρ) = 2 * ρ.real S - 1 := by
    have hf : (fun x => sgn (score Z u x)) =
        fun x => 2 * S.indicator (fun _ => (1:ℝ)) x - 1 := by
      funext x
      rcases lt_or_ge (score Z u x) 0 with h|h
      · simp [S,sgn,h,h.not_ge]
      · norm_num [S,sgn,h,h.not_gt]
    rw [hf,integral_sub (((integrable_const _).indicator hS).const_mul 2) (integrable_const _),
      integral_const_mul,show (∫ x, S.indicator (fun _ => (1:ℝ)) x ∂ρ) = ρ.real S from
        integral_indicator_one hS]
    simp
  rw [he μ,he ν,abs_le]
  rw [abs_le] at h₁
  constructor <;> linarith

#print axioms GMM.Concentration.HalfspaceBound.signed
end GMM.Concentration
end
end PartLayerFit

section PartVC
noncomputable section
namespace GMM.VC
open MeasureTheory Finset
open scoped BigOperators

variable {X ι : Type*} {n : ℕ}

def Rademacher (C : ι → Set X) (n : ℕ) (B : ℝ) : Prop :=
  ∀ z : Fin n → X, (∑ σ : Fin n → Bool, ⨆ i, |∑ j, (if σ j then (1:ℝ) else -1) *
    (C i).indicator (fun _ => (1:ℝ)) (z j)|) / 2^n ≤ B

end GMM.VC
end
end PartVC

section PartSymmetrization
noncomputable section
namespace GMM.VC
open MeasureTheory Finset
open scoped BigOperators

variable {X ι : Type*} {n : ℕ}


private def countOn (S : Set X) (z : Fin n → X) :=
  ∑ j, S.indicator (fun _ => (1:ℝ)) (z j)

private def gap (C : ι → Set X) (p : (Fin n → X) × (Fin n → X)) :=
  ⨆ i, |countOn (C i) p.1 - countOn (C i) p.2|

private def rad (C : ι → Set X) (σ : Fin n → Bool) (z : Fin n → X) :=
  ⨆ i, |∑ j, (if σ j then (1:ℝ) else -1) * (C i).indicator (fun _ => (1:ℝ)) (z j)|

private theorem bounded_signs (S : Set X) (σ : Fin n → Bool) (z : Fin n → X) :
    |∑ j, (if σ j then (1:ℝ) else -1) * S.indicator (fun _ => (1:ℝ)) (z j)| ≤ n := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, (1:ℝ) := by
      apply sum_le_sum
      intro j _
      by_cases h : z j ∈ S <;> cases hσ : σ j <;> simp [h]
    _ = _ := by simp

private theorem bounded_gap (S : Set X) (p : (Fin n → X) × (Fin n → X)) :
    |countOn S p.1 - countOn S p.2| ≤ 2*n := by
  have h (z : Fin n → X) : |countOn S z| ≤ n := by
    simpa [countOn] using bounded_signs S (fun _ => true) z
  linarith [abs_sub (countOn S p.1) (countOn S p.2), h p.1,h p.2]

private def flip (σ : Fin n → Bool) (a : Fin n → X × X) (j : Fin n) :=
  if σ j then a j else (a j).swap


private theorem flipped (C : ι → Set X) (a : Fin n → X × X) (σ : Fin n → Bool) :
    gap C ((fun j => (flip σ a j).1), (fun j => (flip σ a j).2)) ≤
      rad C σ (fun j => (a j).1) + rad C σ (fun j => (a j).2) := by
  have hr (z : Fin n → X) (i : ι) :
      |∑ j, (if σ j then (1:ℝ) else -1) * (C i).indicator (fun _ => (1:ℝ)) (z j)| ≤
        rad C σ z := by
    apply le_ciSup _ i
    exact ⟨n,by rintro _ ⟨k,rfl⟩; exact bounded_signs _ _ _⟩
  have hn (z : Fin n → X) : 0 ≤ rad C σ z := Real.iSup_nonneg fun _ => abs_nonneg _
  refine Real.iSup_le (fun i => ?_) (add_nonneg (hn _) (hn _))
  let U (z : Fin n → X) := ∑ j, (if σ j then (1:ℝ) else -1) *
    (C i).indicator (fun _ => (1:ℝ)) (z j)
  have eq : countOn (C i) (fun j => (flip σ a j).1) - countOn (C i) (fun j => (flip σ a j).2) =
      U (fun j => (a j).1) - U (fun j => (a j).2) := by
    unfold countOn U
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    cases h : σ j <;> simp [flip,h]
    ring
  simp only [eq]
  exact (abs_sub _ _).trans (add_le_add (hr _ i) (hr _ i))


private theorem count_change (j : Fin n) (z w : Fin n → X)
    (hz : ∀ k, k ≠ j → z k = w k) (S : Set X) : |countOn S z - countOn S w| ≤ 1 := by
  unfold countOn
  rw [← sum_sub_distrib,sum_eq_single_of_mem j (mem_univ j)]
  · by_cases h₁ : z j ∈ S <;> by_cases h₂ : w j ∈ S <;> simp [h₁,h₂]
  · intro k _ hk
    rw [hz k hk,sub_self]

private theorem gap_change (C : ι → Set X) (j : Fin n) (z w : Fin n → X)
    (hz : ∀ k, k ≠ j → z k = w k) (y : Fin n → X) :
    |gap C (z,y) - gap C (w,y)| ≤ 1 := by
  have key (u v : Fin n → X) (hu : ∀ k, k ≠ j → u k = v k) :
      gap C (u,y) ≤ gap C (v,y) + 1 := by
    have hnn : 0 ≤ gap C (v,y) := Real.iSup_nonneg fun _ => abs_nonneg _
    apply Real.iSup_le _ (by linarith)
    intro i
    have hl : |countOn (C i) v - countOn (C i) y| ≤ gap C (v,y) := by
      apply le_ciSup _ i
      exact ⟨2*n,by rintro _ ⟨k,rfl⟩; exact bounded_gap (C k) (v,y)⟩
    change |countOn (C i) u - countOn (C i) y| ≤ _
    exact (abs_sub_le _ _ _).trans ((add_le_add (count_change j u v hu _) hl).trans_eq (add_comm _ _))
  have h₁ := key z w hz
  have h₂ := key w z (fun k hk => (hz k hk).symm)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable [MeasurableSpace X] [Countable ι] {μ : Measure X} [IsProbabilityMeasure μ]
  {C : ι → Set X}

private theorem meas_count {S : Set X} (hS : MeasurableSet S) :
    Measurable (countOn (n := n) S) := by
  unfold countOn
  exact Finset.measurable_fun_sum _ fun i _ =>
    (measurable_const.indicator hS).comp (measurable_pi_apply i)

private theorem gap_integrable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    (hc : ∀ i, MeasurableSet (C i)) {f : Ω → (Fin n → X) × (Fin n → X)} (hf : Measurable f) :
    Integrable (fun w => gap C (f w)) ν := by
  have hm : Measurable (fun w => gap C (f w)) := by
    apply Measurable.iSup
    intro i
    simpa only [Real.norm_eq_abs, Pi.sub_apply, Function.comp_apply] using (((meas_count (hc i)).comp hf.fst).sub
      ((meas_count (hc i)).comp hf.snd)).norm
  apply Integrable.of_bound hm.aestronglyMeasurable (2*n)
  refine Filter.Eventually.of_forall (fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ gap C (f w) from
    Real.iSup_nonneg fun _ => abs_nonneg _)]
  exact Real.iSup_le (fun _ => bounded_gap _ _) (by positivity)

private abbrev iid (μ : Measure X) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

private theorem mean_count {S : Set X} (hS : MeasurableSet S) :
    (∫ z, countOn S z ∂(iid μ n)) = n*μ.real S := by
  have hi (j : Fin n) : Integrable (fun z : Fin n → X => S.indicator (fun _ => (1:ℝ)) (z j))
      (iid μ n) := by
    have h := (integrable_const (μ := μ) (1:ℝ)).indicator hS
    exact ((measurePreserving_eval (fun _ : Fin n => μ) j).integrable_comp
      h.aestronglyMeasurable).mpr h
  have he (j : Fin n) : (∫ z : Fin n → X, S.indicator (fun _ => (1:ℝ)) (z j) ∂(iid μ n)) =
      μ.real S := by
    rw [integral_comp_eval (μ := fun _ : Fin n => μ) (i := j)
      (f := S.indicator (fun _ => (1:ℝ))) (measurable_const.indicator hS).aestronglyMeasurable]
    exact integral_indicator_one hS
  unfold countOn
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp_rw [he]
  simp

private abbrev paired (X : Type*) [MeasurableSpace X] (n : ℕ) :=
  MeasurableEquiv.arrowProdEquivProdArrow X X (Fin n)

private theorem swap_bound (μ : Measure X) [IsProbabilityMeasure μ]
    (hc : ∀ i, MeasurableSet (C i)) {B : ℝ} (hr : Rademacher C n B) :
    (∫ p, gap C p ∂((iid μ n).prod (iid μ n))) ≤ 2*B := by
  let ν := iid (μ.prod μ) n
  let g : (Fin n → X × X) → ℝ := fun a => gap C (paired X n a)
  have hg : Integrable g ν := gap_integrable _ hc (paired X n).measurable
  have hflip (σ : Fin n → Bool) : MeasurePreserving (flip σ) ν ν := by
    let f (j : Fin n) (p : X × X) := if σ j then p else p.swap
    have h (j : Fin n) : MeasurePreserving (f j) (μ.prod μ) (μ.prod μ) := by
      cases hσ : σ j
      · simpa [f,hσ] using (Measure.measurePreserving_swap (μ := μ) (ν := μ))
      · rw [show f j = id from by funext p; simp [f,hσ]]
        exact MeasurePreserving.id _
    exact measurePreserving_pi _ _ (f := f) h
  have hh (σ : Fin n → Bool) : Integrable (fun a => g (flip σ a)) ν :=
    ((hflip σ).integrable_comp hg.aestronglyMeasurable).mpr hg
  have hi (σ : Fin n → Bool) : (∫ a, g (flip σ a) ∂ν) = ∫ a, g a ∂ν := by
    have h := hflip σ
    rw [← integral_map h.measurable.aemeasurable (f := g) (by
      rw [h.map_eq]
      exact hg.aestronglyMeasurable), h.map_eq]
  have hs (a : Fin n → X × X) : (∑ σ, g (flip σ a)) / (2:ℝ)^n ≤ 2*B := by
    have h := sum_le_sum (s := univ) fun σ _ => flipped C a σ
    rw [sum_add_distrib] at h
    apply (div_le_div_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^n)).trans
    rw [add_div,two_mul]
    exact add_le_add (hr _) (hr _)
  have hm := integral_mono ((integrable_finsetSum univ fun σ _ => hh σ).div_const ((2:ℝ)^n))
    (integrable_const (2*B)) hs
  rw [integral_div,integral_finsetSum _ (fun σ _ => hh σ)] at hm
  simp_rw [hi] at hm
  simp [mul_div_cancel_left₀] at hm
  rw [← (measurePreserving_arrowProdEquivProdArrow X X (Fin n) (fun _ => μ)
    (fun _ => μ)).integral_comp' (gap C)]
  exact hm

/-- Mean empirical discrepancy for iid draws. A second independent sample
provides the majorant, so no measurable choice of a maximizing set is needed. -/
theorem symmetrization_trace (μ : Measure X) [IsProbabilityMeasure μ] (C : ι → Set X)
    (hc : ∀ i, MeasurableSet (C i)) (hn : 0 < n) {B : ℝ} (hr : Rademacher C n B) :
    ∃ e : (Fin n → X) → ℝ, Integrable e (Measure.pi fun _ => μ) ∧ (∀ z, 0 ≤ e z) ∧
      (∀ z (S : Set X), MeasurableSet S → (∀ w : Fin n → X, ∃ i,
        (∀ j, z j ∈ S ↔ z j ∈ C i) ∧ (∀ j, w j ∈ S ↔ w j ∈ C i)) →
        |(∑ j, S.indicator (fun _ => (1:ℝ)) (z j)) / n - μ.real S| ≤ e z) ∧
      (∫ z, e z ∂(Measure.pi fun _ => μ)) ≤ 2*B/n ∧
      Measurable e ∧ (∀ z, |e z| ≤ 2) ∧
      (∀ j : Fin n, ∀ z w, (∀ k, k ≠ j → z k = w k) → |e z - e w| ≤ 1/(n:ℝ)) := by
  let ν := iid μ n
  have h : Integrable (gap C) (ν.prod ν) := gap_integrable _ hc measurable_id
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨fun z => (∫ w, gap C (z,w) ∂ν)/n, h.integral_prod_left.div_const _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun z => div_nonneg (integral_nonneg fun w => Real.iSup_nonneg fun _ => abs_nonneg _) hn'.le
  · intro z S hS cover
    have hi : Integrable (countOn S) ν := by
      apply Integrable.of_bound (meas_count hS).aestronglyMeasurable n
      refine Filter.Eventually.of_forall fun w => ?_
      simpa [countOn, Real.norm_eq_abs] using bounded_signs S (fun _ => true) w
    have hg : Integrable (fun w => gap C (z,w)) ν :=
      gap_integrable ν hc (measurable_const.prodMk measurable_id)
    have et : (∫ w, countOn S z - countOn S w ∂ν) = countOn S z - n*μ.real S := by
      rw [integral_sub (integrable_const _) hi, mean_count hS]
      simp
    have h₁ := norm_integral_le_integral_norm (μ := ν) (fun w => countOn S z - countOn S w)
    simp only [et,Real.norm_eq_abs] at h₁
    have h₂ : (∫ w, |countOn S z - countOn S w| ∂ν) ≤ ∫ w, gap C (z,w) ∂ν := by
      apply integral_mono ((integrable_const _).sub hi).abs hg
      intro w
      obtain ⟨i,hz,hw⟩ := cover w
      have hc' (q : Fin n → X) (he : ∀ j, q j ∈ S ↔ q j ∈ C i) : countOn S q = countOn (C i) q := by
        unfold countOn
        apply sum_congr rfl
        intro j _
        by_cases hj : q j ∈ S
        · simp [hj,(he j).mp hj]
        · simp [hj,mt (he j).mpr hj]
      change |countOn S z - countOn S w| ≤ _
      rw [hc' z hz, hc' w hw]
      apply le_ciSup _ i
      exact ⟨2*n,by rintro _ ⟨k,rfl⟩; exact bounded_gap (C k) (z,w)⟩
    have hh := div_le_div_of_nonneg_right (h₁.trans h₂) hn'.le
    change |countOn S z / n - μ.real S| ≤ _
    rw [show countOn S z / n - μ.real S =
      (countOn S z - n * μ.real S) / n by field_simp,
      abs_div,abs_of_pos hn']
    exact hh
  · rw [integral_div, ← integral_prod _ h]
    exact div_le_div_of_nonneg_right (swap_bound μ hc hr) hn'.le

  · have hm : Measurable (gap C (n := n)) := by
      apply Measurable.iSup
      intro i
      simpa only [Real.norm_eq_abs, Pi.sub_apply, Function.comp_apply] using
        ((((meas_count (n := n) (hc i)).comp measurable_fst).sub
          ((meas_count (n := n) (hc i)).comp measurable_snd)).norm)
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable.div_const _
  · intro z
    have hh : |∫ w, gap C (z,w) ∂ν| ≤ 2*n := by
      have hm : ∀ᵐ w ∂ν, ‖gap C (z,w)‖ ≤ 2*n := by
        refine Filter.Eventually.of_forall (fun w => ?_)
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ gap C (z,w) from
          Real.iSup_nonneg fun _ => abs_nonneg _)]
        exact Real.iSup_le (fun i => bounded_gap (C i) (z,w)) (by positivity)
      simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hm
    rw [abs_div,abs_of_pos hn',div_le_iff₀ hn']
    exact hh
  · intro j z w hzw
    have hi (u : Fin n → X) : Integrable (fun y => gap C (u,y)) ν :=
      gap_integrable ν hc (measurable_const.prodMk measurable_id)
    rw [← sub_div, abs_div, abs_of_pos hn', ← integral_sub (hi z) (hi w)]
    apply div_le_div_of_nonneg_right _ hn'.le
    have hm : ∀ᵐ y ∂ν, ‖gap C (z,y) - gap C (w,y)‖ ≤ 1 := by
      simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall
        (f := ae ν) (gap_change C j z w hzw)
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hm

theorem symmetrization (μ : Measure X) [IsProbabilityMeasure μ] (C : ι → Set X)
    (hc : ∀ i, MeasurableSet (C i)) (hn : 0 < n) {B : ℝ} (hr : Rademacher C n B) :
    ∃ e : (Fin n → X) → ℝ, Integrable e (Measure.pi fun _ => μ) ∧ (∀ z, 0 ≤ e z) ∧
      (∀ z i, |(∑ j, (C i).indicator (fun _ => (1:ℝ)) (z j)) / n - μ.real (C i)| ≤ e z) ∧
      (∫ z, e z ∂(Measure.pi fun _ => μ)) ≤ 2*B/n := by
  obtain ⟨e,hi,hnn,he,hb,_⟩ := symmetrization_trace μ C hc hn hr
  exact ⟨e,hi,hnn,fun z i => he z (C i) (hc i) fun _ =>
    ⟨i,fun _ => Iff.rfl,fun _ => Iff.rfl⟩,hb⟩

#print axioms GMM.VC.symmetrization
end GMM.VC
end
end PartSymmetrization

section PartVCGrowth
/-! Growth of the class of intersections of two linear thresholds.
The ambient sample is arbitrary and may contain repetitions. -/
noncomputable section
namespace GMM.VC
open Finset

variable {X ι I : Type*} [Fintype I] {n : ℕ}

/-- All binary traces on a sample, including samples with repeated entries. -/
def patterns (C : ι → Set X) (z : Fin n → X) : Finset (Finset (Fin n)) := by
  classical
  exact univ.filter fun T => ∃ i, ∀ j, j ∈ T ↔ z j ∈ C i

@[simp] theorem mem_patterns {C : ι → Set X} {z : Fin n → X} {T : Finset (Fin n)} :
    T ∈ patterns C z ↔ ∃ i, ∀ j, j ∈ T ↔ z j ∈ C i := by
  classical
  simp [patterns]

def thresholds (F : X → I → ℝ) : (I → ℝ) → Set X :=
  fun a => {y | 0 ≤ dotProduct a (F y)}

def PairClass (C : ι → Set X) (F : X → I → ℝ) : Prop :=
  ∀ i, ∃ a b : I → ℝ, ∀ y, y ∈ C i ↔ 0 ≤ dotProduct a (F y) ∧ 0 ≤ dotProduct b (F y)

theorem patterns_pair_le (C : ι → Set X) (F : X → I → ℝ) (z : Fin n → X)
    (h : PairClass C F) :
    (patterns C z).card ≤ (patterns (thresholds F) z).card ^ 2 := by
  classical
  let H := patterns (thresholds F) z
  have hs : patterns C z ⊆ (H ×ˢ H).image (fun s => s.1 ∩ s.2) := by
    intro T hT
    obtain ⟨i,hi⟩ := mem_patterns.mp hT
    obtain ⟨a,b,hab⟩ := h i
    let A := fun c => univ.filter (fun j => z j ∈ thresholds F c)
    have ha (c : I → ℝ) : A c ∈ H := mem_patterns.mpr ⟨c, by simp [A]⟩
    refine mem_image.mpr ⟨(A a,A b),mem_product.mpr ⟨ha a,ha b⟩,?_⟩
    ext j
    change j ∈ A a ∩ A b ↔ j ∈ T
    unfold A
    rw [mem_inter,mem_filter,mem_filter,hi j,hab]
    simp only [mem_univ,true_and]
    rfl
  exact (card_le_card hs).trans (card_image_le.trans (by rw [card_product,sq]))

private theorem coeff_nonpos {J : Type*} [Fintype J] (v : J → I → ℝ)
    (h : ∀ c : J → ℝ, ∃ a : I → ℝ, ∀ j, c j ≤ 0 ↔ 0 ≤ dotProduct a (v j))
    (c : J → ℝ) (hc : ∑ j, c j • v j = 0) (j : J) : c j ≤ 0 := by
  obtain ⟨a,ha⟩ := h c
  have hh := congrArg (dotProduct a) hc
  simp only [dotProduct_sum,dotProduct_smul,smul_eq_mul,dotProduct_zero] at hh
  by_contra! hp
  apply hh.not_lt
  refine sum_neg' ?_ ⟨j,mem_univ _,mul_neg_of_pos_of_neg hp
    (lt_of_not_ge (mt (ha j).mpr hp.not_ge))⟩
  intro k _
  rcases le_or_gt (c k) 0 with hle|hg
  · exact mul_nonpos_of_nonpos_of_nonneg hle ((ha k).mp hle)
  · exact (mul_neg_of_pos_of_neg hg (lt_of_not_ge (mt (ha k).mpr hg.not_ge))).le

/-- The homogeneous linear thresholds cannot shatter a linearly dependent
family of feature vectors. -/
theorem vc_thresholds (F : X → I → ℝ) (z : Fin n → X) :
    (patterns (thresholds F) z).vcDim ≤ Fintype.card I := by
  classical
  apply Finset.sup_le
  intro s hs
  let v : s → I → ℝ := fun j => F (z j)
  have h (c : s → ℝ) : ∃ a : I → ℝ, ∀ j, c j ≤ 0 ↔ 0 ≤ dotProduct a (v j) := by
    let T := (univ.filter fun j : s => c j ≤ 0).image Subtype.val
    have hsub : T ⊆ s := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact j.property
    obtain ⟨u,hu,he⟩ := (mem_shatterer.mp hs) hsub
    obtain ⟨a,ha⟩ := mem_patterns.mp hu
    refine ⟨a,fun j => ?_⟩
    have hj : j.val ∈ T ↔ c j ≤ 0 := by
      constructor
      · intro hmem
        obtain ⟨k,hk,hkj⟩ := mem_image.mp hmem
        have heq : k = j := Subtype.ext hkj
        exact heq ▸ (mem_filter.mp hk).2
      · exact fun hle => mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hle⟩,rfl⟩
    rw [← hj,← he,mem_inter,and_iff_right j.property,ha]
    rfl
  have hli : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have hc' : ∑ j, (-c j) • v j = 0 := by simp only [neg_smul,sum_neg_distrib,hc,neg_zero]
    exact le_antisymm (coeff_nonpos v h c hc j)
      (neg_nonpos.mp (coeff_nonpos v h (fun i => -c i) hc' j))
  simpa [Module.finrank_pi] using hli.fintype_card_le_finrank

theorem patterns_thresholds (F : X → I → ℝ) (z : Fin n → X) :
    (patterns (thresholds F) z).card ≤
      ∑ j ∈ range (Fintype.card I + 1), n.choose j := by
  classical
  let A := patterns (thresholds F) z
  have h : A.card ≤ ∑ j ∈ Finset.Iic A.vcDim, (Fintype.card (Fin n)).choose j :=
    (card_le_card_shatterer A).trans card_shatterer_le_sum_vcDim
  rw [Fintype.card_fin] at h
  apply h.trans
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le ((mem_Iic.mp hk).trans (vc_thresholds F z)))
  · exact fun _ _ _ => Nat.zero_le _

/-- The number of possible traces of an intersection of two thresholds
is bounded by the square of the Sauer–Shelah estimate. -/
theorem patterns_pair (C : ι → Set X) (F : X → I → ℝ) (z : Fin n → X)
    (h : PairClass C F) :
    (patterns C z).card ≤ (∑ j ∈ range (Fintype.card I + 1), n.choose j)^2 :=
  (patterns_pair_le C F z h).trans (Nat.pow_le_pow_left (patterns_thresholds F z) 2)

end GMM.VC
end
#print axioms GMM.VC.vc_thresholds
#print axioms GMM.VC.patterns_pair
end PartVCGrowth

section PartVCTrace
noncomputable section
namespace GMM.VC
open Finset MeasureTheory TopologicalSpace Filter
open scoped Topology
variable {X I : Type*} [Fintype I] {n : ℕ}

def densePairs (F : X → I → ℝ) (k : ℕ × ℕ) :=
  {x | 0 ≤ dotProduct (denseSeq (I → ℝ) k.1) (F x) ∧
    0 ≤ dotProduct (denseSeq (I → ℝ) k.2) (F x)}

theorem pair_class_densePairs (F : X → I → ℝ) : PairClass (densePairs F) F :=
  fun k => ⟨denseSeq (I → ℝ) k.1, denseSeq (I → ℝ) k.2,fun _ => Iff.rfl⟩

/-- Add a small positive offset on a finite sample before perturbing
the coefficients. All boundary points remain in the closed halfspace. -/
private theorem halfspace_trace (F : X → I → ℝ) (j : I) (hj : ∀ x, F x j = 1)
    (s : Finset X) (a : I → ℝ) :
    ∃ k, ∀ x ∈ s, 0 ≤ dotProduct a (F x) ↔ 0 ≤ dotProduct (denseSeq (I → ℝ) k) (F x) := by
  classical
  let δ (x : X) : ℝ := if dotProduct a (F x) < 0 then -dotProduct a (F x) else 1
  let T := s.image δ ∪ {1}
  obtain ⟨d,hd,hmin⟩ := T.exists_min_image id ⟨1,mem_union_right _ (mem_singleton_self _)⟩
  have hd' : 0 < d := by
    rcases mem_union.mp hd with hm|hm
    · obtain ⟨x,_,rfl⟩ := mem_image.mp hm
      unfold δ
      split <;> linarith
    · rw [mem_singleton.mp hm]
      exact one_pos
  let b := a + Pi.single j (d/2)
  have he : ∀ᶠ c : I → ℝ in 𝓝 b, ∀ x ∈ s,
      0 ≤ dotProduct a (F x) ↔ 0 ≤ dotProduct c (F x) := by
    apply (eventually_all_finite s.finite_toSet).mpr
    intro x hx
    have hdot : dotProduct b (F x) = dotProduct a (F x) + d/2 := by
      unfold b
      rw [add_dotProduct,single_dotProduct,hj,mul_one]
    have hc : Continuous (fun c : I → ℝ => dotProduct c (F x)) := by
      unfold dotProduct
      fun_prop
    by_cases hh : 0 ≤ dotProduct a (F x)
    · have hp : 0 < dotProduct b (F x) := by linarith
      filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds hp)] with c hc'
      exact iff_of_true hh (le_of_lt hc')
    · have hm : d ≤ δ x := hmin _ (mem_union_left _ (mem_image.mpr ⟨x,hx,rfl⟩))
      rw [show δ x = -dotProduct a (F x) from ite_eq_left (lt_of_not_ge hh)] at hm
      have hp : dotProduct b (F x) < 0 := by linarith
      filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds hp)] with c hc'
      exact iff_of_false hh (not_le_of_gt hc')
  obtain ⟨U,hU,ho,hb⟩ := mem_nhds_iff.mp he
  obtain ⟨k,hk⟩ := (denseRange_denseSeq (I → ℝ)).exists_mem_open ho ⟨b,hb⟩
  exact ⟨k,hU hk⟩

variable [MeasurableSpace X]

theorem measurable_pair {F : X → I → ℝ} (hf : ∀ i, Measurable fun x => F x i)
    (a b : I → ℝ) : MeasurableSet {x | 0 ≤ dotProduct a (F x) ∧ 0 ≤ dotProduct b (F x)} := by
  have hm (c : I → ℝ) : Measurable (fun x => dotProduct c (F x)) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (hf i)
  exact (measurableSet_le measurable_const (hm a)).inter
    (measurableSet_le measurable_const (hm b))

/-- The countable dense family realizes all traces, including when points
land on one or both hyperplanes. This yields a simultaneous bound for all
real coefficients, without a measurability requirement on the full supremum. -/
theorem pair_discrepancy_lip (μ : Measure X) [IsProbabilityMeasure μ]
    (F : X → I → ℝ) (hf : ∀ i, Measurable fun x => F x i)
    (j : I) (hj : ∀ x, F x j = 1) (hn : 0 < n) {B : ℝ} (hr : Rademacher (densePairs F) n B) :
    ∃ e : (Fin n → X) → ℝ, Integrable e (Measure.pi fun _ => μ) ∧ (∀ z, 0 ≤ e z) ∧
      (∀ z (a b : I → ℝ),
        let S := {x | 0 ≤ dotProduct a (F x) ∧ 0 ≤ dotProduct b (F x)}
        |(∑ i, S.indicator (fun _ => (1:ℝ)) (z i)) / n - μ.real S| ≤ e z) ∧
      (∫ z, e z ∂(Measure.pi fun _ => μ)) ≤ 2*B/n ∧
      Measurable e ∧ (∀ z, |e z| ≤ 2) ∧
      (∀ j : Fin n, ∀ z w, (∀ k, k ≠ j → z k = w k) → |e z - e w| ≤ 1/(n:ℝ)) := by
  classical
  obtain ⟨e,hi,hpos,he,hb⟩ := symmetrization_trace μ (densePairs F)
    (fun _ => measurable_pair hf _ _) hn hr
  refine ⟨e,hi,hpos,?_,hb⟩
  intro z a b
  apply he z _ (measurable_pair hf _ _)
  intro w
  let s := univ.image z ∪ univ.image w
  obtain ⟨k,hk⟩ := halfspace_trace F j hj s a
  obtain ⟨l,hl⟩ := halfspace_trace F j hj s b
  have hz (i : Fin n) : z i ∈ s := mem_union_left _ (mem_image_of_mem z (mem_univ _))
  have hw (i : Fin n) : w i ∈ s := mem_union_right _ (mem_image_of_mem w (mem_univ _))
  exact ⟨(k,l),fun i => and_congr (hk _ (hz i)) (hl _ (hz i)),
    fun i => and_congr (hk _ (hw i)) (hl _ (hw i))⟩

theorem pair_discrepancy (μ : Measure X) [IsProbabilityMeasure μ]
    (F : X → I → ℝ) (hf : ∀ i, Measurable fun x => F x i)
    (j : I) (hj : ∀ x, F x j = 1) (hn : 0 < n) {B : ℝ} (hr : Rademacher (densePairs F) n B) :
    ∃ e : (Fin n → X) → ℝ, Integrable e (Measure.pi fun _ => μ) ∧ (∀ z, 0 ≤ e z) ∧
      (∀ z (a b : I → ℝ),
        let S := {x | 0 ≤ dotProduct a (F x) ∧ 0 ≤ dotProduct b (F x)}
        |(∑ i, S.indicator (fun _ => (1:ℝ)) (z i)) / n - μ.real S| ≤ e z) ∧
      (∫ z, e z ∂(Measure.pi fun _ => μ)) ≤ 2*B/n := by
  obtain ⟨e,hi,hpos,he,hb,_⟩ := pair_discrepancy_lip μ F hf j hj hn hr
  exact ⟨e,hi,hpos,he,hb⟩

#print axioms GMM.VC.pair_discrepancy
end GMM.VC
end
end PartVCTrace

section PartEntropy
noncomputable section
namespace GMM.VC
open Finset
open scoped Classical
variable {X ι : Type*} {n : ℕ}

/-- Number of sample positions at which two binary classifications differ. -/
def mismatch (C : ι → Set X) (z : Fin n → X) (c s : ι) : ℕ :=
  (univ.filter fun j => (z j ∈ C c) ≠ (z j ∈ C s)).card

/-- Covers of the finite sample at all dyadic scales, measured in normalized
squared distance. The log of the required cardinality grows linearly in the scale. -/
def Entropy (C : ι → Set X) (n : ℕ) (K : ℝ) : Prop :=
  ∀ z : Fin n → X, ∀ i : ℕ, ∃ S : Finset ι,
    (S.card:ℝ) ≤ Real.exp (K * ((i:ℝ)+1)) ∧
    ∀ c : ι, ∃ s ∈ S, (mismatch C z c s : ℝ) ≤ (n:ℝ)/4^i

end GMM.VC
end
end PartEntropy

section PartRademacherSum
noncomputable section
namespace GMM.VC
open Finset
variable {X ι : Type*} {n : ℕ}

/-- A signed sum with the Boolean cube carrying the uniform law. -/
def signed (σ : Fin n → Bool) (x : Fin n → ℝ) : ℝ :=
  ∑ j, (if σ j then (1:ℝ) else -1) * x j

private theorem signed_mgf (x : Fin n → ℝ) (t : ℝ) :
    (∑ σ : Fin n → Bool, Real.exp (t * signed σ x)) ≤
      2^n * Real.exp (t^2 * ∑ j, (x j)^2) := by
  let f (j : Fin n) (b : Bool) := Real.exp (t * ((if b then (1:ℝ) else -1) * x j))
  have step (j : Fin n) : (∑ b : Bool, f j b) ≤ 2 * Real.exp (t^2*x j^2) := by
    calc
      _ = 2 * Real.cosh (t*x j) := by
        simp [f,Real.cosh_eq,neg_mul,mul_neg]
        ring
      _ ≤ 2 * Real.exp ((t*x j)^2/2) :=
        mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (by norm_num)
      _ ≤ 2 * Real.exp (t^2*x j^2) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
        rw [← mul_pow]
        linarith [sq_nonneg (t*x j)]
  calc
    _ = ∑ σ : Fin n → Bool, ∏ j, f j (σ j) := by
      apply sum_congr rfl
      intro σ _
      rw [signed, mul_sum, Real.exp_sum]
    _ = ∏ j, ∑ b : Bool, f j b := (Fintype.prod_sum (κ := fun _ => Bool) f).symm
    _ ≤ ∏ j, 2 * Real.exp (t^2*x j^2) :=
      prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => Real.exp_nonneg _)) (fun _ _ => step _)
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum, ← mul_sum]

/-- An exponential envelope for finitely many signed sums. Pointwise it
dominates every absolute sum. Its mean is controlled by the common Euclidean
radius and the square root of the log-cardinality bound. -/
theorem signed_envelope (S : Finset ι) (x : ι → Fin n → ℝ) {T L : ℝ}
    (hT : 0 < T) (hL : 1 ≤ L) (hS : (S.card:ℝ) ≤ Real.exp L)
    (hx : ∀ i ∈ S, (∑ j, (x i j)^2) ≤ T^2) :
    ∃ g : (Fin n → Bool) → ℝ,
      (∀ σ, ∀ i ∈ S, |signed σ (x i)| ≤ g σ) ∧
      (∑ σ, g σ) ≤ 2^n * (4 * Real.sqrt L * T) := by
  have hp : 0 < L := by linarith
  let t := Real.sqrt L / T
  have ht : 0 < t := by unfold t; positivity
  have ht' : t^2 * T^2 = L := by
    unfold t
    rw [div_pow,Real.sq_sqrt hp.le,div_mul_cancel₀ _ (by positivity)]
  let bump (u : ℝ) (i : ι) (σ : Fin n → Bool) :=
    Real.exp (u * signed σ (x i) - 2*L)
  have sum_bound (u : ℝ) (hu : u^2 = t^2) (i : ι) (hi : i ∈ S) :
      ∑ σ, bump u i σ ≤ 2^n * Real.exp (-L) := by
    simp only [bump,Real.exp_sub,← sum_div]
    calc
      _ ≤ 2^n * Real.exp (u^2 * ∑ j, (x i j)^2) / Real.exp (2*L) :=
        div_le_div_of_nonneg_right (signed_mgf _ _) (by positivity)
      _ ≤ 2^n * Real.exp L / Real.exp (2*L) := by
        have h : u^2 * (∑ j, (x i j)^2) ≤ L := by
          rw [hu]
          exact (mul_le_mul_of_nonneg_left (hx i hi) (sq_nonneg _)).trans_eq ht'
        gcongr
      _ = _ := by rw [mul_div_assoc, ← Real.exp_sub, show L-2*L = -L by ring]
  let pad (σ : Fin n → Bool) := ∑ i ∈ S, (bump t i σ + bump (-t) i σ)
  have pad_bound : (∑ σ, pad σ) ≤ 2^n * 2 := by
    unfold pad
    rw [sum_comm]
    calc
      _ ≤ ∑ _i ∈ S, (2^n * Real.exp (-L) + 2^n * Real.exp (-L)) := by
        apply sum_le_sum
        intro i hi
        rw [sum_add_distrib]
        exact add_le_add (sum_bound t rfl i hi) (sum_bound (-t) (neg_sq _) i hi)
      _ = (S.card:ℝ) * (2^n * Real.exp (-L) + 2^n * Real.exp (-L)) := by
        rw [sum_const,nsmul_eq_mul]
      _ ≤ Real.exp L * (2^n * Real.exp (-L) + 2^n * Real.exp (-L)) :=
        mul_le_mul_of_nonneg_right hS (by positivity)
      _ = _ := by rw [Real.exp_neg]; field_simp; ring
  refine ⟨fun σ => (2*L + pad σ)/t, ?_, ?_⟩
  · intro σ i hi
    have h : bump t i σ + bump (-t) i σ ≤ pad σ :=
      single_le_sum (f := fun k => bump t k σ + bump (-t) k σ)
        (fun _ _ => add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hi
    rw [le_div_iff₀ ht]
    have ht₁ : t * signed σ (x i) - 2*L + 1 ≤ bump t i σ := Real.add_one_le_exp _
    have ht₂ : -t * signed σ (x i) - 2*L + 1 ≤ bump (-t) i σ := Real.add_one_le_exp _
    rcases le_total 0 (signed σ (x i)) with hv|hv
    · rw [abs_of_nonneg hv]
      linarith [show 0 ≤ bump (-t) i σ from Real.exp_nonneg _]
    · rw [abs_of_nonpos hv]
      linarith [show 0 ≤ bump t i σ from Real.exp_nonneg _]
  · rw [← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, div_le_iff₀ ht]
    push_cast
    have htL : Real.sqrt L * T * t = L := by
      unfold t
      rw [mul_assoc, mul_div_cancel₀ _ hT.ne', ← sq, Real.sq_sqrt hp.le]
    calc
      _ ≤ 2^n * (4 * L) := by
        linarith [mul_le_mul_of_nonneg_left hL (show (0:ℝ) ≤ 2^n by positivity)]
      _ = 2^n * (4 * (Real.sqrt L * T * t)) := by rw [htL]
      _ = _ := by ring

#print axioms GMM.VC.signed_envelope
end GMM.VC
end
end PartRademacherSum

section PartChaining
noncomputable section
namespace GMM.VC
open Finset
open scoped Classical
variable {X ι : Type*} {n : ℕ} {C : ι → Set X}

private def sample (C : ι → Set X) (z : Fin n → X) (c : ι) (j : Fin n) :=
  (C c).indicator (fun _ => (1:ℝ)) (z j)

private theorem sample_sq (z : Fin n → X) (c s : ι) :
    (∑ j, (sample C z c j - sample C z s j)^2) = (mismatch C z c s : ℝ) := by
  calc
    _ = ∑ j ∈ univ.filter (fun j => (z j ∈ C c) ≠ (z j ∈ C s)), (1:ℝ) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases hc : z j ∈ C c <;> by_cases hs : z j ∈ C s <;> simp [sample,hc,hs]
    _ = _ := by simp [mismatch]

private theorem sample_eq (z : Fin n → X) (c s : ι)
    (hm : (mismatch C z c s : ℝ) ≤ (n:ℝ)/4^n) : sample C z c = sample C z s := by
  have hn : (n:ℝ) < 4^n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).trans_le
      (Nat.pow_le_pow_left (by decide : 2 ≤ 4) n)
  have hv : (mismatch C z c s : ℝ) < 1 := hm.trans_lt ((div_lt_one (by positivity)).mpr hn)
  have hz : mismatch C z c s < 1 := by exact_mod_cast hv
  funext j
  have he : (z j ∈ C c) = (z j ∈ C s) := by
    by_contra! h
    have : 0 < mismatch C z c s := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    omega
  simp only [sample, Set.indicator_apply,he]

private theorem weighted_sum (m : ℕ) :
    ∑ i ∈ range m, ((i:ℝ)+1)/2^i ≤ 4 := by
  have h : (∑ i ∈ range m, ((i:ℝ)+1)/2^i) = 4 - (2*(m:ℝ)+4)/2^m := by
    induction m with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ, ih, pow_succ]
      push_cast
      field_simp
      ring
  rw [h]
  exact sub_le_self _ (by positivity)

private theorem chain_cost {K : ℝ} (hk : 1 ≤ K) (m n : ℕ) :
    (∑ i ∈ range m, 4 * Real.sqrt (K*((i:ℝ)+1)) * (2*Real.sqrt n/2^i)) ≤
      32 * Real.sqrt K * Real.sqrt n := by
  have hkp : 0 ≤ K := by linarith
  calc
    _ ≤ ∑ i ∈ range m, 8 * Real.sqrt K * Real.sqrt n * (((i:ℝ)+1)/2^i) := by
      apply sum_le_sum
      intro i _
      rw [Real.sqrt_mul hkp]
      have hi : Real.sqrt ((i:ℝ)+1) ≤ (i:ℝ)+1 := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) i]
      calc
        _ ≤ 4 * (Real.sqrt K * ((i:ℝ)+1)) * (2*Real.sqrt n/2^i) := by gcongr
        _ = _ := by ring
    _ ≤ 8 * Real.sqrt K * Real.sqrt n * 4 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (weighted_sum _) (by positivity)
    _ = _ := by ring

/-- Finite chaining for the sample indicator vectors. At level i+1 use one
increment per center, with the nearest chosen center from the preceding
cover as its parent. The final cover has zero classification errors. -/
theorem Entropy.rademacher [Nonempty ι] {K : ℝ}
    (he : Entropy C n K) (hn : 0 < n) (hk : 1 ≤ K) :
    Rademacher C n (32 * Real.sqrt K * Real.sqrt n) := by
  intro z
  choose S hS hcover using he z
  choose f hf hdist using hcover
  let Q : ℕ → ι → Fin n → ℝ
    | 0 => sample C z
    | i+1 => fun c j => sample C z c j - sample C z (f i c) j
  let T (i : ℕ) := 2 * Real.sqrt n / 2^i
  let L (i : ℕ) := K * ((i:ℝ)+1)
  have ht (i : ℕ) : 0 < T i := by unfold T; positivity
  have hl (i : ℕ) : 1 ≤ L i :=
    one_le_mul_of_one_le_of_one_le hk (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hq (i : ℕ) (c : ι) : ∑ j, (Q i c j)^2 ≤ (T i)^2 := by
    cases i with
    | zero =>
      calc
        _ ≤ ∑ _j : Fin n, (1:ℝ) := by
          apply sum_le_sum
          intro j _
          by_cases hc : z j ∈ C c <;> simp [Q,sample,hc]
        _ ≤ (T 0)^2 := by
          simp [T,mul_pow,Real.sq_sqrt]
          linarith [Nat.cast_nonneg (α := ℝ) n]
    | succ i =>
      change (∑ j, (sample C z c j - sample C z (f i c) j)^2) ≤ _
      rw [sample_sq]
      apply (hdist i c).trans_eq
      unfold T
      rw [pow_succ (2:ℝ) i, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_pow,
          ← pow_mul, Nat.mul_comm i, pow_mul, show (2:ℝ)^2 = 4 by norm_num]
      field_simp
  choose g hg hmean using fun i => signed_envelope (S i) (Q i) (ht i) (hl i) (hS i)
    (fun c _ => hq i c)
  have hchain (σ : Fin n → Bool) (k : ℕ) (c : ι) (hc : c ∈ S k) :
      |signed σ (sample C z c)| ≤ ∑ i ∈ range (k+1), g i σ := by
    induction k generalizing c with
    | zero => simpa using hg 0 σ c hc
    | succ i ih =>
      have hsub : signed σ (sample C z c) =
          signed σ (sample C z (f i c)) + signed σ (Q (i+1) c) := by
        simp only [signed,Q,mul_sub,sum_sub_distrib]
        ring
      rw [hsub,sum_range_succ]
      exact (abs_add_le _ _).trans (add_le_add (ih _ (hf i c)) (hg (i+1) σ c hc))
  change (∑ σ : Fin n → Bool, ⨆ c : ι, |signed σ (sample C z c)|) / 2^n ≤ _
  rw [div_le_iff₀ (by positivity),mul_comm _ (2^n:ℝ)]
  calc
    _ ≤ ∑ σ : Fin n → Bool, ∑ i ∈ range (n+1), g i σ := by
      apply sum_le_sum
      intro σ _
      apply ciSup_le
      intro c
      rw [sample_eq z c (f n c) (hdist n c)]
      exact hchain σ n _ (hf n c)
    _ ≤ ∑ i ∈ range (n+1), (2:ℝ)^n * (4 * Real.sqrt (L i) * T i) := by
      rw [sum_comm]
      exact sum_le_sum fun i _ => hmean i
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (chain_cost hk (n+1) n) (by positivity)

#print axioms GMM.VC.Entropy.rademacher
end GMM.VC
end
end PartChaining

section PartVCInverse
/-! A weighted binomial estimate for short random projections. Taking
the weight inversely proportional to the subsampling factor gives a
bound linear in the feature dimension in the exponent. -/
noncomputable section
namespace GMM.VC
open Finset Real

private theorem weighted (q d : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    r^d * ((∑ j ∈ range (d+1), q.choose j : ℕ) : ℝ) ≤
      Real.exp (((q:ℝ) + d) * r) := by
  rw [Nat.cast_sum,mul_sum]
  calc
    _ ≤ ∑ j ∈ range (d+1), r^j * 1^(q+d-j) * ((q+d).choose j : ℝ) := by
      apply sum_le_sum
      intro j hj
      rw [one_pow,mul_one]
      have hjd := Nat.le_of_lt_succ (mem_range.mp hj)
      exact mul_le_mul (pow_le_pow_of_le_one hr.le hr' hjd)
        (by exact_mod_cast Nat.choose_le_choose j (Nat.le_add_right q d))
        (by positivity) (by positivity)
    _ ≤ ∑ j ∈ range (q+d+1), r^j * 1^(q+d-j) * ((q+d).choose j : ℝ) := by
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)
    _ = (r+1)^(q+d) := (add_pow _ _ _).symm
    _ ≤ (Real.exp r)^(q+d) :=
      pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp r) _
    _ = _ := by rw [← Real.exp_nat_mul, Nat.cast_add]

private theorem scale_exp (i : ℕ) : (64:ℝ)*4^i ≤ Real.exp (6+2*(i:ℝ)) := by
  have ht : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ = (2:ℝ)^(6+2*i) := by rw [pow_add,pow_mul]; norm_num
    _ ≤ (Real.exp 1)^(6+2*i) := pow_le_pow_left₀ (by norm_num) ht _
    _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf

private theorem sum_choose_exp (q d i : ℕ) :
    ((∑ j ∈ range (d+1), q.choose j : ℕ) : ℝ) ≤
      Real.exp ((d:ℝ)*(6 + 2*i) + ((q:ℝ)+d) / (64*4^i)) := by
  have ha : 1 ≤ (64:ℝ)*4^i := by
    nlinarith [one_le_pow₀ (n := i) (show (1:ℝ) ≤ 4 by norm_num)]
  have hr : 0 < ((64:ℝ)*4^i)⁻¹ := by positivity
  have hw := weighted q d hr (inv_le_one_of_one_le₀ ha)
  have he : ((64:ℝ)*4^i)^d ≤ Real.exp ((d:ℝ)*(6+2*i)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (scale_exp i) _
  rw [Real.exp_add, div_eq_mul_inv]
  exact le_trans (le_of_eq (by
    rw [← mul_assoc,← mul_pow, mul_inv_cancel₀ (show (64:ℝ)*4^i ≠ 0 by positivity),
      one_pow, one_mul])) (mul_le_mul he hw (by positivity) (Real.exp_pos _).le)

private theorem invert_growth (m q d i : ℕ) (hd : 0 < d)
    (hm : m ≤ (∑ j ∈ range (d+1), q.choose j)^2)
    (hq : (q:ℝ) ≤ 4^i * (3 * Real.log m + 1) + 1) :
    (m:ℝ) ≤ Real.exp ((64 * (d:ℝ)) * ((i:ℝ)+1)) := by
  rcases m.eq_zero_or_pos with hz|hp
  · subst m; exact_mod_cast (Real.exp_pos _).le
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hp
  let A := (d:ℝ)*(6 + 2*i) + ((q:ℝ)+d) / (64*4^i)
  have he : (m:ℝ) ≤ Real.exp (A + A) := by
    rw [Real.exp_add, ← sq]
    have h := pow_le_pow_left₀ (by positivity) (sum_choose_exp q d i) 2
    exact le_trans (by exact_mod_cast hm) h
  have hl := (Real.log_le_iff_le_exp hmp).mpr he
  have hb : ((q:ℝ)+d) / (64*4^i) ≤ (3*Real.log m+2+d)/64 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have ho := one_le_pow₀ (n := i) (show (1:ℝ) ≤ 4 by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right ho (Nat.cast_nonneg (α := ℝ) d)]
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  apply (Real.log_le_iff_le_exp hmp).mp
  unfold A at hl
  nlinarith [Nat.cast_nonneg (α := ℝ) i, mul_nonneg (Nat.cast_nonneg (α := ℝ) d)
    (Nat.cast_nonneg (α := ℝ) i)]

/-- If a packing injects into a trace on this many points, its size is
exponentially bounded with no dependence on the original sample size. -/
theorem patterns_inverse {X ι I : Type*} [Fintype I] {C : ι → Set X} {F : X → I → ℝ}
    (h : PairClass C F) (hd : 0 < Fintype.card I) {m q i : ℕ}
    (z : Fin q → X) (hm : m ≤ (patterns C z).card)
    (hq : (q:ℝ) ≤ 4^i * (3 * Real.log m + 1) + 1) :
    (m:ℝ) ≤ Real.exp ((64 * (Fintype.card I:ℝ)) * ((i:ℝ)+1)) :=
  invert_growth m q _ i hd (hm.trans (patterns_pair C F z h)) hq

end GMM.VC
end
#print axioms GMM.VC.patterns_inverse
end PartVCInverse

section PartVCProjection
noncomputable section
namespace GMM.VC
open Finset
open scoped Classical
variable {X ι I : Type*} [Fintype I] {n i : ℕ} {C : ι → Set X} {z : Fin n → X}

private def Packed (C : ι → Set X) (z : Fin n → X) (i : ℕ) (S : Finset ι) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (n:ℝ) / 4^i < (mismatch C z a b : ℝ)

/-- A separated list of traces can be injected into the sample patterns. -/
private theorem into_patterns {S : Finset ι}
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ j, (z j ∈ C a) ≠ (z j ∈ C b)) :
    S.card ≤ (patterns C z).card := by
  let f := fun a => univ.filter (fun j => z j ∈ C a)
  apply card_le_card_of_injOn f
  · intro a _
    exact mem_patterns.mpr ⟨a,by simp [f]⟩
  · intro a ha b hb he
    by_contra hn
    obtain ⟨j,hj⟩ := h a ha b hb hn
    exact hj (propext (by simpa [f] using (show j ∈ f a ↔ j ∈ f b by rw [he])))

private theorem mismatch_symm (C : ι → Set X) (z : Fin n → X) (a b : ι) :
    mismatch C z a b = mismatch C z b a := by
  unfold mismatch
  congr 1
  ext j
  simp [iff_comm]

/-- A maximal packing covers the class. The number of traces bounds the
number of insertions, without any finiteness assumption on the class. -/
private theorem maximal (C : ι → Set X) (z : Fin n → X) (i : ℕ) :
    ∃ S : Finset ι, Packed C z i S ∧
      ∀ c : ι, ∃ s ∈ S, (mismatch C z c s : ℝ) ≤ (n:ℝ)/4^i := by
  suffices h : ∀ k : ℕ, ∀ S : Finset ι, Packed C z i S →
      (patterns C z).card < k + S.card →
      ∃ T : Finset ι, Packed C z i T ∧
        ∀ c : ι, ∃ s ∈ T, (mismatch C z c s : ℝ) ≤ (n:ℝ)/4^i by
    exact h ((patterns C z).card + 1) ∅ (by simp [Packed]) (by simp)
  intro k
  induction k with
  | zero =>
    intro S hs hlt
    have hle : S.card ≤ (patterns C z).card := by
      apply into_patterns
      intro a ha b hb hn
      have hp : 0 < (mismatch C z a b : ℝ) :=
        lt_of_le_of_lt (by positivity) (hs a ha b hb hn)
      have hpos : 0 < mismatch C z a b := by exact_mod_cast hp
      obtain ⟨j,hj⟩ := card_pos.mp hpos
      exact ⟨j,(mem_filter.mp hj).2⟩
    omega
  | succ k ih =>
    intro S hs hlt
    by_cases h : ∀ c : ι, ∃ s ∈ S, (mismatch C z c s : ℝ) ≤ (n:ℝ)/4^i
    · exact ⟨S,hs,h⟩
    push Not at h
    obtain ⟨c,hc⟩ := h
    have hn : c ∉ S := by
      intro hm
      have hbad := hc c hm
      simp [mismatch] at hbad
      exact (not_lt_of_ge (by positivity)) hbad
    apply ih (insert c S) _ (by rw [card_insert_of_notMem hn]; omega)
    intro a ha b hb hab
    rcases mem_insert.mp ha with rfl|ha'
    · exact hc b ((mem_insert.mp hb).resolve_left (Ne.symm hab))
    rcases mem_insert.mp hb with rfl|hb'
    · rw [mismatch_symm]
      exact hc _ ha'
    exact hs a ha' b hb' hab

/-- Choosing q independent coordinates leaves fewer than one expected
collision among all pairs. -/
private theorem small_failure {m q : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hq : 4^i * (3 * Real.log m + 1) ≤ (q:ℝ)) :
    (m:ℝ)^2 * ((n:ℝ) * Real.exp (- (1 / 4^i)))^q < (n:ℝ)^q := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hl := Real.log_nonneg hm'
  have hq' : 3 * Real.log m + 1 ≤ (q:ℝ) / 4^i := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact hq
  have hx : (m:ℝ)^2 * (Real.exp (-(1 / 4^i)))^q < 1 := by
    rw [← Real.exp_nat_mul]
    have he : (m:ℝ)^2 = Real.exp (2 * Real.log m) := by
      rw [two_mul,Real.exp_add,Real.exp_log (by positivity),sq]
    rw [he,← Real.exp_add,Real.exp_lt_one_iff]
    rw [mul_neg,← mul_div_assoc,mul_one]
    linarith
  rw [mul_pow,mul_left_comm]
  exact mul_lt_of_lt_one_right (by positivity) hx

private def restrictions (q : ℕ) (A : Finset (Fin n)) : Finset (Fin q → Fin n) :=
  univ.image (fun φ : Fin q → ↥A => fun j => (φ j).1)

private theorem restrictions_card (q : ℕ) (A : Finset (Fin n)) :
    (restrictions q A).card ≤ A.card^q := by
  unfold restrictions
  apply card_image_le.trans
  simp

private theorem restrictions_mem {q : ℕ} {A : Finset (Fin n)} {φ : Fin q → Fin n}
    (h : ∀ j, φ j ∈ A) : φ ∈ restrictions q A :=
  mem_image.mpr ⟨fun j => ⟨φ j,h j⟩,mem_univ _,rfl⟩

private def agree (C : ι → Set X) (z : Fin n → X) (p : ι × ι) : Finset (Fin n) :=
  univ.filter (fun j => (z j ∈ C p.1) = (z j ∈ C p.2))

private theorem agree_card {a b : ι}
    (h : (n:ℝ) / 4^i < (mismatch C z a b : ℝ)) :
    ((agree C z (a,b)).card : ℝ) ≤ (n:ℝ) * Real.exp (-(1 / 4^i)) := by
  have he : (agree C z (a,b)).card + mismatch C z a b = n := by
    unfold agree mismatch
    rw [card_filter_add_card_filter_not]
    simp
  have he' : ((agree C z (a,b)).card : ℝ) + (mismatch C z a b : ℝ) = n := by
    exact_mod_cast he
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Nat.cast_nonneg n))
  rw [mul_add,mul_neg,← mul_div_assoc,mul_one]
  linarith

/-- A short projection preserving every pair of distinct traces exists
by counting all bad coordinate tuples, allowing repeated coordinates. -/
private theorem project {S : Finset ι} (hn : 0 < n) (hs : Packed C z i S)
    (hm : 0 < S.card) :
    ∃ (q : ℕ) (φ : Fin q → Fin n),
      S.card ≤ (patterns C (z ∘ φ)).card ∧
      (q:ℝ) ≤ 4^i * (3 * Real.log S.card + 1) + 1 := by
  let q := ⌈4^i * (3 * Real.log S.card + 1)⌉₊
  let pairs := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  let bad := fun p => restrictions q (agree C z p)
  let B := pairs.biUnion bad
  let e := (n:ℝ) * Real.exp (-(1 / 4^i))
  have hb (p : ι × ι) (hp : p ∈ pairs) : ((bad p).card : ℝ) ≤ e^q := by
    obtain ⟨hm',hne⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hm'
    have hc : (bad p).card ≤ (agree C z p).card^q := restrictions_card _ _
    exact le_trans (by exact_mod_cast hc)
      (pow_le_pow_left₀ (by positivity) (agree_card (hs _ ha _ hb hne)) _)
  have hpairs : (pairs.card:ℝ) ≤ (S.card:ℝ)^2 := by
    have hc : pairs.card ≤ S.card^2 := (card_le_card (filter_subset _ _)).trans
      (by rw [card_product,sq])
    exact_mod_cast hc
  have hcard : (B.card:ℝ) < (n:ℝ)^q := by
    calc
      _ ≤ ∑ p ∈ pairs, ((bad p).card:ℝ) := by
        exact_mod_cast (card_biUnion_le (s := pairs) (t := bad))
      _ ≤ ∑ _p ∈ pairs, e^q := sum_le_sum hb
      _ = (pairs.card:ℝ) * e^q := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (S.card:ℝ)^2 * e^q := mul_le_mul_of_nonneg_right hpairs (by unfold e; positivity)
      _ < _ := small_failure hn hm (Nat.le_ceil _)
  have hlt : B.card < (univ : Finset (Fin q → Fin n)).card := by
    simp only [card_univ,Fintype.card_fun,Fintype.card_fin]
    exact_mod_cast hcard
  obtain ⟨φ,_,hφ⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨q,φ,?_,?_⟩
  · apply into_patterns
    intro a ha b hb hne
    by_contra! h
    apply hφ
    apply mem_biUnion.mpr
    refine ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hne⟩,?_⟩
    apply restrictions_mem
    exact fun j => mem_filter.mpr ⟨mem_univ _,h j⟩
  · have hl := Real.log_nonneg (show 1 ≤ (S.card:ℝ) by exact_mod_cast hm)
    exact (Nat.ceil_lt_add_one (by positivity)).le

/-- Exponential metric entropy with exponent linear in the feature dimension. -/
theorem net {F : X → I → ℝ} (h : PairClass C F) (hd : 0 < Fintype.card I)
    (hn : 0 < n) : Entropy C n (64 * (Fintype.card I:ℝ)) := by
  intro z i
  obtain ⟨S,hS,hcover⟩ := maximal C z i
  refine ⟨S,?_,hcover⟩
  by_cases hm : 0 < S.card
  · obtain ⟨q,φ,hq,hb⟩ := project hn hS hm
    exact patterns_inverse h hd _ hq hb
  · rw [Nat.eq_zero_of_not_pos hm,Nat.cast_zero]
    exact (Real.exp_pos _).le

#print axioms GMM.VC.net
end GMM.VC
end
end PartVCProjection

section PartMeanVC
noncomputable section
namespace GMM.VC
open MeasureTheory

variable {X I : Type*} [MeasurableSpace X] [Fintype I] {n : ℕ}

/-- Sharp mean discrepancy rate with dimension-free numerical constant
for arbitrary intersections of two affine halfspaces. -/
theorem mean_pair (μ : Measure X) [IsProbabilityMeasure μ]
    (F : X → I → ℝ) (hf : ∀ i, Measurable fun x => F x i)
    (j : I) (hj : ∀ x, F x j = 1) (hn : 0 < n) :
    ∃ e : (Fin n → X) → ℝ, Integrable e (Measure.pi fun _ => μ) ∧ (∀ z, 0 ≤ e z) ∧
      (∀ z (a b : I → ℝ),
        let S := {x | 0 ≤ dotProduct a (F x) ∧ 0 ≤ dotProduct b (F x)}
        |(empirical z).real S - μ.real S| ≤ e z) ∧
      (∫ z, e z ∂(Measure.pi fun _ => μ)) ≤ 512 * Real.sqrt ((Fintype.card I:ℝ)/n) ∧
      Measurable e ∧ (∀ z, |e z| ≤ 2) ∧
      (∀ j : Fin n, ∀ z w, (∀ k, k ≠ j → z k = w k) → |e z - e w| ≤ 1/(n:ℝ)) := by
  have hI : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨j⟩
  have hI' : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast hI
  have hEnt := net (pair_class_densePairs F) hI hn
  have hRad := hEnt.rademacher hn (by linarith)
  obtain ⟨e,hi,hpos,he,hb,hl⟩ := pair_discrepancy_lip μ F hf j hj hn hRad
  refine ⟨e,hi,hpos,?_,hb.trans ?_,hl⟩
  · intro z a b
    dsimp only
    rw [empirical_real hn z _ (measurable_pair hf a b)]
    exact he z a b
  · have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 64),
      show Real.sqrt 64 = 8 from by rw [show (64:ℝ) = 8^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    apply le_of_eq
    have hs : 0 < Real.sqrt n := by positivity
    field_simp
    nlinarith [Real.sq_sqrt hn'.le]

#print axioms GMM.VC.mean_pair
end GMM.VC
end
end PartMeanVC

section PartExpectedIID
noncomputable section
namespace GMM.Concentration
open MeasureTheory Finset GMM.Fit GMM.Optimize
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {r n m : ℕ} {Z : X → V r} {p : X → ℝ}

private def augment (Z : X → V r) (x : X) : Option (Fin r) → ℝ
  | none => 1
  | some j => Z x j

private def coeff (a : V r) (t : ℝ) : Option (Fin r) → ℝ
  | none => -t
  | some j => a j

omit [MeasurableSpace X] in
private theorem augment_dot (a : V r) (t : ℝ) (x : X) :
    0 ≤ coeff a t ⬝ᵥ augment Z x ↔ t ≤ score Z a x := by
  simp only [dotProduct,Fintype.sum_option,coeff,augment,mul_one,score]
  constructor <;> intro h <;> linarith

theorem sample_discrepancy (μ : Measure X) [IsProbabilityMeasure μ]
    (hZ : ∀ a, Measurable (score Z a)) (hr : 0 < r) (hn : 0 < n) :
    ∃ e : (Fin n → X) → ℝ, Integrable e (Measure.pi fun _ => μ) ∧ (∀ z, 0 ≤ e z) ∧
      (∀ z, HalfspaceBound (VC.empirical z) μ Z (e z)) ∧
      (∫ z, e z ∂(Measure.pi fun _ => μ)) ≤ 1024 * Real.sqrt ((r:ℝ)/n) := by
  have hf (j : Option (Fin r)) : Measurable (fun x => augment Z x j) := by
    cases j with
    | none => exact measurable_const
    | some j =>
      have he : score Z (Pi.single j 1) = fun x => augment Z x (some j) := by
        funext x
        simp [score,augment,single_dotProduct]
      exact he ▸ hZ (Pi.single j 1)
  obtain ⟨e,hi,hpos,he,hb,_⟩ := VC.mean_pair μ (augment Z) hf none (fun _ => rfl) hn
  refine ⟨e,hi,hpos,?_,hb.trans ?_⟩
  · intro z a u s t
    simpa only [augment_dot] using he z (coeff u s) (coeff a t)
  · rw [Fintype.card_option,Fintype.card_fin]
    push_cast
    have h : (1:ℝ) ≤ r := by exact_mod_cast hr
    have hh := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (show (r:ℝ) + 1 ≤ 4*r by linarith) (Nat.cast_nonneg (α := ℝ) n))
    rw [mul_div_assoc, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
      show Real.sqrt 4 = 2 from by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]] at hh
    linarith

def target (μ : Measure X) (p : X → ℝ) :=
  μ.withDensity (fun x => ENNReal.ofReal (p x))

theorem target_probability {μ : Measure X} (hp : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hp1 : (∫ x, p x ∂μ) = 1) : IsProbabilityMeasure (target μ p) := by
  constructor
  rw [target,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hp0)
    hp.aestronglyMeasurable] at hp1
  have ht : (∫⁻ x, ENNReal.ofReal (p x) ∂μ) ≠ ⊤ := by
    intro h
    simp [h] at hp1
  rw [← ENNReal.ofReal_toReal ht,hp1,ENNReal.ofReal_one]

theorem integral_target (μ : Measure X) (hp : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (f : X → ℝ) : (∫ x, f x ∂target μ p) = ∫ x, p x * f x ∂μ := by
  rw [target,integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp0 _),smul_eq_mul]

omit [MeasurableSpace X] in
private theorem unit_score {R : ℝ} (hz : ∀ x, ‖(WithLp.toLp 2 (Z x) : H r)‖ ≤ R)
    (a : V r) (ha : a ⬝ᵥ a ≤ 1) (x : X) : |score Z a x| ≤ R := by
  let u : H r := WithLp.toLp 2 a
  let v : H r := WithLp.toLp 2 (Z x)
  have h : u.ofLp ⬝ᵥ u.ofLp ≤ 1 := ha
  rw [← inner_dot,real_inner_self_eq_norm_sq] at h
  have hu : ‖u‖ ≤ 1 := by nlinarith
  change |u.ofLp ⬝ᵥ v.ofLp| ≤ R
  rw [← inner_dot]
  have h₁ := abs_real_inner_le_norm u v
  exact h₁.trans ((mul_le_of_le_one_left (norm_nonneg _) hu).trans (hz x))

variable {Ξ : Type*} [MeasurableSpace Ξ]

private theorem pushed_integral {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ξ} {μ : Measure Ω}
    {y : Ξ → Ω} {e : Ω → ℝ} (hy : MeasurePreserving y ν μ) (hi : Integrable e μ) :
    (∫ t, e (y t) ∂ν) = ∫ z, e z ∂μ := by
  rw [← integral_map hy.measurable.aemeasurable (f := e) (by
    rw [hy.map_eq]
    exact hi.aestronglyMeasurable), hy.map_eq]

/-- The two iid vectors need only have the right marginal laws.
Their joint law may use common randomness. -/
theorem expected_marginals (μ : Measure X) [IsProbabilityMeasure μ] (hp : Measurable p)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : (∫ x, p x ∂μ) = 1)
    (hZ : ∀ a, Measurable (score Z a)) {R : ℝ} (hR : 1 ≤ R)
    (hz : ∀ x, ‖(WithLp.toLp 2 (Z x) : H r)‖ ≤ R)
    (hr : 0 < r) (hn : 0 < n) (hm : 0 < m)
    {ν : Measure Ξ} {y : Ξ → Fin n → X} {y' : Ξ → Fin m → X}
    {z : Ξ → Fin n → V r} {z' : Ξ → Fin m → V r}
    (hy : MeasurePreserving y ν (Measure.pi fun _ => μ))
    (hy' : MeasurePreserving y' ν (Measure.pi fun _ => target μ p))
    (h₁ : ∀ t i, z t i = Z (y t i)) (h₂ : ∀ t i, z' t i = Z (y' t i)) :
    Expected ν μ p Z z z' R 6144 := by
  have := target_probability hp hp0 hp1
  obtain ⟨e,hi,he,h₃,hE⟩ := sample_discrepancy μ hZ hr hn
  obtain ⟨f,hj,hf,h₄,hF⟩ := sample_discrepancy (target μ p) hZ hr hm
  have hR' : 0 ≤ R := by linarith
  refine ⟨fun t => (6*R)*e (y t),fun t => 2*f (y' t),
    ((hy.integrable_comp hi.aestronglyMeasurable).mpr hi).const_mul _,
    ((hy'.integrable_comp hj.aestronglyMeasurable).mpr hj).const_mul _,
    fun _ => mul_nonneg (by positivity) (he _),fun _ => mul_nonneg (by norm_num) (hf _),
    ?_,?_,?_,?_⟩
  · intro t a ha u
    have := VC.empirical_probability hn (y t)
    have h := (h₃ (y t)).signed hZ hR' a u (unit_score hz a ha)
    rw [VC.integral_empirical hn (y t) (fun x => score Z a x * sgn (score Z u x)) ((hZ a).mul (measurable_test hZ u))] at h
    rw [empirical_dot]
    simp_rw [h₁]
    exact h
  · intro t u
    have := VC.empirical_probability hm (y' t)
    have h := (h₄ (y' t)).sign hZ u
    rw [VC.integral_empirical hm (y' t) _ (measurable_test hZ u),integral_target μ hp hp0] at h
    unfold labels
    simp_rw [h₂]
    exact h
  · rw [integral_const_mul,pushed_integral hy hi]
    exact (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 6*R)).trans_eq (by ring)
  · rw [integral_const_mul,pushed_integral hy' hj]
    exact (mul_le_mul_of_nonneg_left hF (by norm_num : (0:ℝ) ≤ 2)).trans
      (by linarith [Real.sqrt_nonneg ((r:ℝ)/m),mul_le_mul_of_nonneg_right hR (Real.sqrt_nonneg ((r:ℝ)/m))])

/-- Independent feature samples from the base and label samples from the
target density. The sample sizes are allowed to differ. -/
def sampleLaw (μ : Measure X) (p : X → ℝ) (n m : ℕ) :=
  (Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin m => target μ p)

/-- The empirical-process hypotheses of the fit follow from iid sampling
and the Euclidean feature bound. Neither the tests nor either empirical
error need be selected independently of the fitting data. -/
theorem expected_iid (μ : Measure X) [IsProbabilityMeasure μ] (hp : Measurable p)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : (∫ x, p x ∂μ) = 1)
    (hZ : ∀ a, Measurable (score Z a)) {R : ℝ} (hR : 1 ≤ R)
    (hz : ∀ x, ‖(WithLp.toLp 2 (Z x) : H r)‖ ≤ R)
    (hr : 0 < r) (hn : 0 < n) (hm : 0 < m) :
    Expected (sampleLaw μ p n m) μ p Z
      (fun z i => Z (z.1 i)) (fun z i => Z (z.2 i)) R 6144 := by
  have := target_probability hp hp0 hp1
  exact expected_marginals μ hp hp0 hp1 hZ hR hz hr hn hm
    (y := Prod.fst) (y' := Prod.snd) measurePreserving_fst measurePreserving_snd
    (fun _ _ => rfl) (fun _ _ => rfl)

#print axioms GMM.Concentration.expected_iid
end GMM.Concentration
end
end PartExpectedIID

section PartWindowFeatures
/-! Degree-two feature map for uniform windowed moments. The augmented
coordinate allows translations and arbitrary constant thresholds. -/
noncomputable section
namespace GMM.VC
open Finset MeasureTheory

variable {d : ℕ}

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Aug (d : ℕ) := Option (Fin d)
abbrev Feature (d : ℕ) := Aug d × Aug d
abbrev Coordinates (d : ℕ) := Fin d → Aug d → ℝ

def aug (x : Point d) : Aug d → ℝ
  | none => 1
  | some j => x j

def lift (x : Point d) : Feature d → ℝ := fun j => aug x j.1 * aug x j.2

@[simp] theorem lift_one (x : Point d) : lift x (none,none) = 1 := by simp [lift,aug]

theorem measurable_lift (j : Feature d) : Measurable fun x : Point d => lift x j := by
  have h (i : Aug d) : Measurable fun x : Point d => aug x i := by
    cases i with
    | none => exact measurable_const
    | some i => exact measurable_pi_apply i
  exact (h j.1).mul (h j.2)

theorem card_feature (d : ℕ) : Fintype.card (Feature d) = (d+1)^2 := by
  simp [Feature,Aug,sq]

def affine (T : Coordinates d) (x : Point d) : Point d :=
  fun i => dotProduct (T i) (aug x)

theorem affine_eq (T : Coordinates d) (x : Point d) (i : Fin d) :
    affine T x i = T i none + ∑ j, T i (some j) * x j := by
  simp [affine,dotProduct,Fintype.sum_option,aug]

def energy (T : Coordinates d) (R : ℝ) (x : Point d) : ℝ :=
  (∑ i, (affine T x i)^2)/(2*R^2)

def score (T : Coordinates d) (v : Point d) (x : Point d) : ℝ := dotProduct v (affine T x)

private def tensor (a b : Aug d → ℝ) : Feature d → ℝ := fun j => a j.1 * b j.2

private theorem tensor_lift (a b : Aug d → ℝ) (x : Point d) :
    dotProduct (tensor a b) (lift x) = dotProduct a (aug x) * dotProduct b (aug x) := by
  unfold dotProduct
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  unfold tensor lift
  ring

private def unitCoeff (d : ℕ) : Aug d → ℝ := Pi.single none 1

private theorem unit_eval (x : Point d) :
    dotProduct (unitCoeff d) (aug x) = 1 := by
  simp [unitCoeff,dotProduct, Pi.single_apply,aug]

theorem energy_lift (T : Coordinates d) (R : ℝ) :
    ∃ a : Feature d → ℝ, ∀ x : Point d, dotProduct a (lift x) = energy T R x := by
  refine ⟨(2*R^2)⁻¹ • (∑ i, tensor (T i) (T i)),?_⟩
  intro x
  simp only [smul_dotProduct,sum_dotProduct,tensor_lift,energy,affine,sq,smul_eq_mul]
  rw [div_eq_mul_inv,mul_comm]

theorem score_lift (T : Coordinates d) (v : Point d) :
    ∃ a : Feature d → ℝ, ∀ x : Point d, dotProduct a (lift x) = score T v x := by
  refine ⟨∑ i, v i • tensor (T i) (unitCoeff d),?_⟩
  intro x
  simp only [sum_dotProduct,smul_dotProduct,tensor_lift,unit_eval,mul_one,smul_eq_mul]
  rfl

theorem measurable_energy (T : Coordinates d) (R : ℝ) : Measurable (energy T R) := by
  obtain ⟨a,ha⟩ := energy_lift T R
  rw [← funext ha]
  exact Finset.measurable_fun_sum _ (fun i _ => measurable_const.mul (measurable_lift i))

theorem measurable_score (T : Coordinates d) (v : Point d) : Measurable (score T v) := by
  obtain ⟨a,ha⟩ := score_lift T v
  rw [← funext ha]
  exact Finset.measurable_fun_sum _ (fun i _ => measurable_const.mul (measurable_lift i))

theorem lift_pair (T : Coordinates d) (R : ℝ) (v : Point d) (s t : ℝ) :
    ∃ a b : Feature d → ℝ, ∀ x : Point d,
      (energy T R x ≤ t ∧ s ≤ score T v x) ↔
      (0 ≤ dotProduct a (lift x) ∧ 0 ≤ dotProduct b (lift x)) := by
  obtain ⟨a,ha⟩ := energy_lift T R
  obtain ⟨b,hb⟩ := score_lift T v
  let c := tensor (unitCoeff d) (unitCoeff d)
  refine ⟨t • c - a,b - s • c,?_⟩
  intro x
  simp [sub_dotProduct,smul_dotProduct,c,tensor_lift,unit_eval,ha,hb]

end GMM.VC
end
#print axioms GMM.VC.lift_pair
end PartWindowFeatures

section PartWindowSample
noncomputable section
namespace GMM.VC
open Finset

variable {d k n : ℕ} {B w ξ C : ℝ}

private theorem log_positive (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    0 ≤ Real.log (1/ξ) :=
  Real.log_nonneg ((one_le_div hξ).mpr hξ')

private theorem feature_cost (hd : 0 < d) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    (Fintype.card (Feature d) : ℝ) + Real.log (2/ξ) ≤
      5 * ((d:ℝ)^2 + Real.log (1/ξ)) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hl := log_positive hξ hξ'
  rw [card_feature,show 2/ξ = 2*(1/ξ) by ring,Real.log_mul (by norm_num) (by positivity)]
  push_cast
  nlinarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

/-- Explicit sample-size arithmetic. All dependence on the threshold
and the dimension is retained in the stated powers. -/
theorem window_sample (hd : 0 < d) (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (hw : 0 < w) (hB : 16 ≤ B) (hC : 10^10 ≤ C)
    (hn : C * ((d:ℝ)^2 + Real.log (1/ξ)) * B^(6120*k) / w^2 ≤ n) :
    0 < n ∧
    B^(60*k) * (1024 * Real.sqrt (((Fintype.card (Feature d):ℝ) + Real.log (2/ξ))/n)) ≤
      w / B^(3000*k) / 20 := by
  have hb : 0 < B := by linarith
  have hc : 0 < C := by linarith
  have hl := log_positive hξ hξ'
  have ha : 0 < (d:ℝ)^2 + Real.log (1/ξ) := add_pos_of_pos_of_nonneg (by positivity) hl
  have hn' : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hn
  refine ⟨by exact_mod_cast hn',?_⟩
  let D := (Fintype.card (Feature d):ℝ) + Real.log (2/ξ)
  have hD : 0 ≤ D := add_nonneg (by positivity)
    (Real.log_nonneg ((one_le_div hξ).mpr (by linarith)))
  have hcost : (20 * 1024)^2 * D ≤ C * ((d:ℝ)^2 + Real.log (1/ξ)) := by
    have h := mul_le_mul_of_nonneg_left (feature_cost hd hξ hξ')
      (show 0 ≤ ((20:ℝ)*1024)^2 by norm_num)
    apply h.trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) ha.le
  have hbound : ((20 * 1024)^2 * D) * B^(6120*k) ≤ n * w^2 :=
    (mul_le_mul_of_nonneg_right hcost (by positivity)).trans ((div_le_iff₀ (by positivity)).mp hn)
  have hsq : 20 * 1024 * Real.sqrt (D/n) * B^(3060*k) ≤ w := by
    apply le_of_sq_le_sq _ hw.le
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),← pow_mul,
      show 3060*k*2 = 6120*k by omega]
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hn',mul_comm (w^2)]
    exact hbound
  rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
  rw [show 3060*k = 60*k + 3000*k by omega,pow_add] at hsq
  exact (le_of_eq (by unfold D at *; ring)).trans hsq

end GMM.VC
end
#print axioms GMM.VC.window_sample
end PartWindowSample

section PartSlice
/-! Two applications of integration over level sets. First, discrepancy
on superlevel sets controls the mean of a bounded nonnegative variable.
Then a second layer integral accounts for the Gaussian weight. -/
noncomputable section
namespace GMM.VC
open MeasureTheory Set Filter Real
variable {X : Type*} [MeasurableSpace X] {f A : X → ℝ}

private theorem tail_integrable (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (M : ℝ) :
    IntegrableOn (fun s => μ.real {x | s ≤ f x}) (Ioc 0 M) := by
  have h : Antitone (fun s => μ.real {x | s ≤ f x}) := by
    intro s t hst
    exact measureReal_mono (fun x hx => hst.trans hx)
  refine (integrable_const (μ := volume.restrict (Ioc 0 M)) (μ.real univ)).mono'
    h.measurable.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono (subset_univ _)

theorem bounded_slice (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M e : ℝ} (hM : 0 ≤ M) (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (hb : ∀ x, f x ≤ M)
    (h : ∀ s : ℝ, 0 < s → |μ.real {x | s ≤ f x} - ν.real {x | s ≤ f x}| ≤ e) :
    |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| ≤ e * M := by
  have ht (ρ : Measure X) [IsFiniteMeasure ρ] :
      (∫ x, f x ∂ρ) = ∫ s in Ioc 0 M, ρ.real {x | s ≤ f x} := by
    have hi : Integrable f ρ := (integrable_const M).mono' hf.aestronglyMeasurable
      (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hp x)]; exact hb x))
    exact hi.integral_eq_integral_Ioc_meas_le (Eventually.of_forall hp) (Eventually.of_forall hb)
  rw [ht μ,ht ν,← integral_sub (tail_integrable μ f M) (tail_integrable ν f M),← Real.norm_eq_abs]
  have hm : (volume.restrict (Ioc (0:ℝ) M)).real univ = M := by
    rw [Measure.real,Measure.restrict_apply_univ,← Measure.real,Real.volume_real_Ioc,sub_zero,max_eq_left hM]
  apply le_trans _ (congrArg (fun y => e * y) hm).le
  exact norm_integral_le_of_norm_le_const (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs]
    exact h s hs.1)

def slice (A f : X → ℝ) (t : ℝ) (x : X) : ℝ :=
  if A x ≤ t then Real.exp (-t) * f x else 0

variable {D : ℝ}

private theorem slice_measurable (hA : Measurable A) (hf : Measurable f) :
    Measurable (Function.uncurry (slice A f)) := by
  unfold Function.uncurry slice
  exact Measurable.ite (measurableSet_le (hA.comp measurable_snd) measurable_fst)
    (measurable_fst.neg.exp.mul (hf.comp measurable_snd)) measurable_const

omit [MeasurableSpace X] in
private theorem slice_bound (hD : 0 ≤ D) (hp : ∀ x, 0 ≤ f x)
    (hb : ∀ x t, A x ≤ t → f x ≤ D * Real.exp (t/2)) (t : ℝ) (x : X) :
    0 ≤ slice A f t x ∧ slice A f t x ≤ D * Real.exp ((-1/2)*t) := by
  unfold slice
  split
  next h =>
    refine ⟨mul_nonneg (Real.exp_pos _).le (hp x),?_⟩
    calc
      _ ≤ Real.exp (-t) * (D * Real.exp (t/2)) :=
        mul_le_mul_of_nonneg_left (hb x t h) (Real.exp_pos _).le
      _ = _ := by rw [mul_left_comm,← Real.exp_add]; congr 2; ring
  next => exact ⟨le_rfl,by positivity⟩

private theorem half_integrable :
    Integrable (fun t : ℝ => Real.exp ((-1/2)*t)) (volume.restrict (Ici 0)) :=
  by
    change IntegrableOn _ _ _
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_exp_mul_Ioi (by norm_num) 0

private theorem slice_integrable (μ : Measure X) [IsFiniteMeasure μ]
    (hA : Measurable A) (hf : Measurable f) (hD : 0 ≤ D) (hp : ∀ x, 0 ≤ f x)
    (hb : ∀ x t, A x ≤ t → f x ≤ D * Real.exp (t/2)) :
    Integrable (Function.uncurry (slice A f)) ((volume.restrict (Ici 0)).prod μ) := by
  refine ((half_integrable.const_mul D).comp_fst μ).mono'
    (slice_measurable hA hf).aestronglyMeasurable ?_
  filter_upwards with z
  have h := slice_bound hD hp hb z.1 z.2
  rw [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

omit [MeasurableSpace X] in
private theorem slice_identity (hA : ∀ x, 0 ≤ A x) (x : X) :
    (∫ t in Ici (0:ℝ), slice A f t x) = Real.exp (-A x) * f x := by
  have h : (fun t => slice A f t x) =
      (Ici (A x)).indicator (fun t => Real.exp (-t) * f x) := by
    ext t
    simp only [slice,indicator,mem_Ici]
  rw [h,setIntegral_indicator measurableSet_Ici,inter_eq_right.mpr (Ici_subset_Ici.mpr (hA x)),
    integral_mul_const,integral_Ici_eq_integral_Ioi,integral_exp_neg_Ioi]

/-- A discrepancy bound on the intersection of an energy sublevel and
a score superlevel controls an unnormalized, exponentially weighted mean. -/
theorem weighted_slice (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {e : ℝ} (hA : Measurable A) (hA' : ∀ x, 0 ≤ A x)
    (hf : Measurable f) (hD : 0 ≤ D) (hp : ∀ x, 0 ≤ f x)
    (hb : ∀ x t, A x ≤ t → f x ≤ D * Real.exp (t/2))
    (h : ∀ t s : ℝ, 0 < s → |μ.real {x | A x ≤ t ∧ s ≤ f x} -
      ν.real {x | A x ≤ t ∧ s ≤ f x}| ≤ e) :
    Integrable (fun x => Real.exp (-A x) * f x) μ ∧
    |(∫ x, Real.exp (-A x) * f x ∂μ) - (∫ x, Real.exp (-A x) * f x ∂ν)| ≤ 2 * D * e := by
  have hi (ρ : Measure X) [IsFiniteMeasure ρ] := slice_integrable ρ hA hf hD hp hb
  have he (ρ : Measure X) [IsFiniteMeasure ρ] :
      (∫ x, Real.exp (-A x) * f x ∂ρ) =
      ∫ t in Ici (0:ℝ), ∫ x, slice A f t x ∂ρ := by
    rw [integral_integral_swap (hi ρ)]
    simp_rw [slice_identity hA']
  constructor
  · have h' := (hi μ).integral_prod_right
    change Integrable (fun x => ∫ t in Ici (0:ℝ), slice A f t x) μ at h'
    simpa only [slice_identity hA'] using h'
  have hi' (ρ : Measure X) [IsFiniteMeasure ρ] :
      Integrable (fun t => ∫ x, slice A f t x ∂ρ) (volume.restrict (Ici 0)) :=
    (hi ρ).integral_prod_left
  rw [he μ,he ν,← integral_sub (hi' μ) (hi' ν),
    ← Real.norm_eq_abs]
  have hlim : (∫ t in Ici (0:ℝ), (e*D) * Real.exp ((-1/2)*t)) = 2*D*e := by
    rw [integral_const_mul,integral_Ici_eq_integral_Ioi,
      integral_exp_mul_Ioi (show (-1/2:ℝ) < 0 by norm_num)]
    simp only [mul_zero,Real.exp_zero]
    ring
  apply le_trans _ hlim.le
  apply norm_integral_le_of_norm_le (half_integrable.const_mul (e*D))
  filter_upwards with t
  rw [Real.norm_eq_abs,mul_assoc]
  have hm : Measurable (slice A f t) := by
    exact (slice_measurable hA hf).comp (measurable_const.prodMk measurable_id)
  apply bounded_slice μ ν (mul_nonneg hD (Real.exp_pos _).le) hm
    (fun x => (slice_bound hD hp hb t x).1) (fun x => (slice_bound hD hp hb t x).2)
  intro s hs
  have hs' : {x | s ≤ slice A f t x} = {x | A x ≤ t ∧ s / Real.exp (-t) ≤ f x} := by
    ext x
    by_cases hle : A x ≤ t
    · simp [slice,hle,div_le_iff₀ (Real.exp_pos _),mul_comm]
    · simp [slice,hle,hs.not_ge]
  rw [hs']
  exact h t _ (div_pos hs (Real.exp_pos _))

end GMM.VC
end
#print axioms GMM.VC.weighted_slice
end PartSlice

section PartWindowBound
/-! A bound on positive powers inside an ellipsoid. Half the exponential
decay is reserved for integrating the energy threshold. -/
noncomputable section
namespace GMM.VC
open Finset
variable {d k j : ℕ} {B : ℝ}

theorem energy_nonneg (T : Coordinates d) (R : ℝ) (x : Point d) :
    0 ≤ energy T R x := by
  unfold energy
  positivity

private theorem inside_score (T : Coordinates d) (v x : Point d)
    (hB : 16 ≤ B) (hd : (d:ℝ) ≤ B) (hv : ∑ i, (v i)^2 ≤ 9*(d:ℝ))
    {t : ℝ} (ht : energy T (B^10) x ≤ t) :
    max (score T v x) 0 ≤ B^12 * ((t+1)/2) := by
  have hb : 1 ≤ B := by linarith
  have hb' : 0 < B := by linarith
  have ht' := (energy_nonneg T (B^10) x).trans ht
  have hs : ∑ i, (affine T x i)^2 ≤ t * (2*(B^10)^2) :=
    (div_le_iff₀ (by positivity)).mp ht
  have hB₄ : 18*(d:ℝ) ≤ B^4 := by
    have h3 : 18 ≤ B^3 := by
      exact (show (18:ℝ) ≤ 16^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hB _)
    rw [show (4:ℕ) = 3+1 by rfl,pow_succ]
    exact mul_le_mul h3 hd (by positivity) (by positivity)
  have he : (score T v x)^2 ≤ (B^12*((t+1)/2))^2 := by
    calc
      _ ≤ (∑ i, (v i)^2) * (∑ i, (affine T x i)^2) :=
        sum_mul_sq_le_sq_mul_sq univ v (affine T x)
      _ ≤ (9*(d:ℝ)) * (t*(2*(B^10)^2)) := mul_le_mul hv hs (by positivity) (by positivity)
      _ = (18*(d:ℝ)) * (t * B^20) := by ring
      _ ≤ B^4 * (t*B^20) := mul_le_mul_of_nonneg_right hB₄ (by positivity)
      _ = (B^12)^2 * t := by ring
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (t-1)]) (sq_nonneg _)
  exact max_le (le_of_sq_le_sq he (by positivity)) (by positivity)

theorem inside_power (T : Coordinates d) (v x : Point d) (hB : 16 ≤ B)
    (hd : (d:ℝ) ≤ B) (hk : (k:ℝ) ≤ B) (hj : j ≤ 4*k) (hv : ∑ i, (v i)^2 ≤ 9*(d:ℝ))
    (t : ℝ) (ht : energy T (B^10) x ≤ t) :
    (max (score T v x) 0)^j ≤ B^(14*j+1) * Real.exp (t/2) := by
  have hb : 0 < B := by linarith
  have ht' := (energy_nonneg T (B^10) x).trans ht
  have hf : (j.factorial:ℝ) ≤ (B^2)^j := by
    have h₁ : (j:ℝ) ≤ 4*k := by exact_mod_cast hj
    have h₂ : (j.factorial:ℝ) ≤ (j:ℝ)^j := by exact_mod_cast Nat.factorial_le_pow j
    exact h₂.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) _)
  have hex : ((t+1)/2)^j ≤ Real.exp ((t+1)/2) * (j.factorial:ℝ) :=
    (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp _ (by positivity) j)
  have hb' : Real.exp (1/2) ≤ B :=
    (Real.exp_le_exp.mpr (show (1:ℝ)/2 ≤ 1 by norm_num)).trans (by linarith [Real.exp_one_lt_three])
  calc
    _ ≤ (B^12 * ((t+1)/2))^j := pow_le_pow_left₀ (le_max_right _ _)
      (inside_score T v x hB hd hv ht) _
    _ = (B^12)^j * ((t+1)/2)^j := mul_pow _ _ _
    _ ≤ (B^12)^j * (Real.exp ((t+1)/2) * (j.factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left hex (by positivity)
    _ = (B^12)^j * ((Real.exp (t/2) * Real.exp (1/2)) * (j.factorial:ℝ)) := by
      rw [add_div,Real.exp_add]
    _ ≤ (B^12)^j * ((Real.exp (t/2) * B) * (B^2)^j) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hb' (by positivity)) hf
          (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      rw [pow_add,show (14:ℕ) = 12 + 2 by rfl,← pow_mul B 12,← pow_mul B 2,
        add_mul,pow_add B (12*j),pow_one]
      ring

end GMM.VC
end
#print axioms GMM.VC.inside_power
end PartWindowBound

section PartMomentTransfer
/-! Uniform discrepancy on the lifted pairs of halfspaces transfers to
all Gaussian-windowed directional moments, including order zero. -/
noncomputable section
namespace GMM.VC
open Finset MeasureTheory
variable {d k j : ℕ} {B e : ℝ}

def windowed (T : Coordinates d) (B : ℝ) (v : Point d) (j : ℕ) (x : Point d) : ℝ :=
  Real.exp (-energy T (B^10) x) * (score T v x)^j

theorem measurable_windowed (T : Coordinates d) (B : ℝ) (v : Point d) (j : ℕ) :
    Measurable (windowed T B v j) :=
  (measurable_energy T _).neg.exp.mul ((measurable_score T v).pow_const j)

def PairBound (μ ν : Measure (Point d)) (e : ℝ) : Prop :=
  ∀ a b : Feature d → ℝ, let S := {x | 0 ≤ dotProduct a (lift x) ∧ 0 ≤ dotProduct b (lift x)}
  |μ.real S - ν.real S| ≤ e

private theorem PairBound.swap {μ ν : Measure (Point d)} (h : PairBound μ ν e) :
    PairBound ν μ e := by
  intro a b
  dsimp
  rw [abs_sub_comm]
  exact h a b

private theorem superlevel {μ ν : Measure (Point d)} (h : PairBound μ ν e)
    (T : Coordinates d) (R : ℝ) (v : Point d) (s t : ℝ) :
    |μ.real {x | energy T R x ≤ t ∧ s ≤ score T v x} -
      ν.real {x | energy T R x ≤ t ∧ s ≤ score T v x}| ≤ e := by
  obtain ⟨a,b,hab⟩ := lift_pair T R v s t
  simp_rw [hab]
  exact h a b

private theorem power_superlevel {μ ν : Measure (Point d)} (h : PairBound μ ν e) (he : 0 ≤ e)
    (T : Coordinates d) (R : ℝ) (v : Point d) (j : ℕ) (t s : ℝ) (hs : 0 < s) :
    |μ.real {x | energy T R x ≤ t ∧ s ≤ (max (score T v x) 0)^j} -
      ν.real {x | energy T R x ≤ t ∧ s ≤ (max (score T v x) 0)^j}| ≤ e := by
  by_cases hj : j = 0
  · subst j
    by_cases hs' : s ≤ 1
    · simpa [hs',score] using superlevel h T R 0 0 t
    · simpa [hs'] using he
  let a := s ^ (1/(j:ℝ))
  have ha : 0 < a := by unfold a; positivity
  have heq : a^j = s := by
    have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast hj
    unfold a
    rw [← Real.rpow_mul_natCast hs.le,one_div,inv_mul_cancel₀ hj',Real.rpow_one]
  have hh (x : Point d) : s ≤ (max (score T v x) 0)^j ↔ a ≤ score T v x := by
    have h' := pow_le_pow_iff_left₀ ha.le (le_max_right (score T v x) 0) hj
    rw [heq] at h'
    simpa [le_max_iff,ha.not_ge] using h'
  simp_rw [hh]
  exact superlevel h T R v a t

private def posMoment (T : Coordinates d) (B : ℝ) (v : Point d) (j : ℕ) (x : Point d) :=
  Real.exp (-energy T (B^10) x) * (max (score T v x) 0)^j

private theorem pos_bound (μ ν : Measure (Point d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : PairBound μ ν e) (he : 0 ≤ e) (hB : 16 ≤ B) (hd : (d:ℝ) ≤ B)
    (hk : (k:ℝ) ≤ B) (T : Coordinates d) (v : Point d) (hv : ∑ i, (v i)^2 ≤ 9*(d:ℝ))
    (hj : j ≤ 4*k) :
    Integrable (posMoment T B v j) μ ∧
    |(∫ x, posMoment T B v j x ∂μ) - (∫ x, posMoment T B v j x ∂ν)| ≤
      2 * B^(14*j+1) * e := by
  have hb : 0 < B := by linarith
  exact weighted_slice μ ν (measurable_energy _ _) (energy_nonneg _ _)
    (((measurable_score T v).max measurable_const).pow_const j) (by positivity)
    (fun _ => pow_nonneg (le_max_right _ _) j)
    (fun x t => inside_power T v x hB hd hk hj hv t)
    (power_superlevel h he T (B^10) v j)

private theorem split_moment (T : Coordinates d) (B : ℝ) (v : Point d) (hj : j ≠ 0)
    (x : Point d) :
    windowed T B v j x = posMoment T B v j x + (-1)^j * posMoment T B (-v) j x := by
  have hv : score T (-v) x = -score T v x := by simp [score]
  unfold windowed posMoment
  rw [hv]
  rcases le_total 0 (score T v x) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),zero_pow hj]
    ring
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_pow hj]
    rw [mul_left_comm ((-1:ℝ)^j),← mul_pow,neg_one_mul,neg_neg]
    ring

/-- The deterministic step of the uniform windowed moment estimate.
It applies to arbitrary finite measures, in particular to a sample law
and the population law. -/
theorem moment_transfer (μ ν : Measure (Point d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : PairBound μ ν e) (he : 0 ≤ e) (hB : 16 ≤ B) (hd : (d:ℝ) ≤ B)
    (hk : (k:ℝ) ≤ B) (hk' : 0 < k)
    (T : Coordinates d) (v : Point d) (hv : ∑ i, (v i)^2 ≤ 9*(d:ℝ)) (hj : j ≤ 4*k) :
    Integrable (windowed T B v j) μ ∧
    |(∫ x, windowed T B v j x ∂μ) - (∫ x, windowed T B v j x ∂ν)| ≤ B^(60*k) * e := by
  have hb : 1 ≤ B := by linarith
  have hb' : 0 < B := by linarith
  have hcost : 2*B^(14*j+1)*e + 2*B^(14*j+1)*e ≤ B^(60*k)*e := by
    calc
      _ = (4 * B^(14*j+1))*e := by ring
      _ ≤ (B * B^(14*j+1))*e := by gcongr; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
          rw [← pow_succ']
          exact pow_le_pow_right₀ hb (by omega)) he
  have hv' : ∑ i, ((-v) i)^2 ≤ 9*(d:ℝ) := by simpa using hv
  have h₁ := pos_bound μ ν h he hB hd hk T v hv hj
  by_cases hz : j = 0
  · subst j
    have heq : windowed T B v 0 = posMoment T B v 0 := by ext; simp [windowed,posMoment]
    rw [heq]
    exact ⟨h₁.1,h₁.2.trans ((le_add_of_nonneg_right (by positivity)).trans hcost)⟩
  have h₂ := pos_bound μ ν h he hB hd hk T (-v) hv' hj
  have h₃ := pos_bound ν μ h.swap he hB hd hk T v hv hj
  have h₄ := pos_bound ν μ h.swap he hB hd hk T (-v) hv' hj
  simp_rw [funext (split_moment T B v hz)]
  refine ⟨h₁.1.add (h₂.1.const_mul _),?_⟩
  rw [integral_add h₁.1 (h₂.1.const_mul _),integral_add h₃.1 (h₄.1.const_mul _),
    integral_const_mul,integral_const_mul,add_sub_add_comm,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact (add_le_add h₁.2 h₂.2).trans hcost

end GMM.VC
end
#print axioms GMM.VC.moment_transfer
end PartMomentTransfer

section PartDeviation
noncomputable section
namespace GMM.VC
open MeasureTheory ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

private theorem bounded_int {f : X → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 2) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 2 (Filter.Eventually.of_forall
    fun x => by simpa only [Real.norm_eq_abs] using hb x)

private theorem bounded_exp_int {f : X → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 2) (t : ℝ) :
    Integrable (fun x => Real.exp (t * f x)) μ :=
  integrable_exp_mul_of_mem_Icc hf.aemeasurable
    (Filter.Eventually.of_forall fun x => abs_le.mp (hb x))

private theorem mean_bound {f : X → ℝ} (hf : Integrable f μ)
    {c : ℝ} (hb : ∀ x, |f x| ≤ c) : |∫ x, f x ∂μ| ≤ c := by
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  exact (integral_mono hf.norm (integrable_const c) fun x => by
    simpa only [Real.norm_eq_abs] using hb x).trans_eq (by simp)

private theorem one_coordinate {f : X → ℝ} {d : ℝ}
    (hf : Measurable f) (hd : 0 ≤ d) (hv : ∀ x y, |f x - f y| ≤ d) (t : ℝ) :
    (∫ x, Real.exp (t * f x) ∂μ) ≤
      Real.exp (t * ∫ x, f x ∂μ) * Real.exp (d^2 * t^2 / 2) := by
  obtain ⟨y⟩ := nonempty_of_isProbabilityMeasure μ
  have hy : ∀ᵐ x ∂μ, f x ∈ Set.Icc (f y - d) (f y + d) := by
    refine Filter.Eventually.of_forall fun x => ?_
    have h := abs_le.mp (hv x y)
    constructor <;> linarith
  have hmg := (hasSubgaussianMGF_of_mem_Icc hf.aemeasurable hy).mgf_le t
  push_cast at hmg
  rw [Real.norm_eq_abs, show f y + d - (f y - d) = 2*d by ring,
    abs_of_nonneg (by positivity), mul_div_cancel_left₀ _ (by norm_num)] at hmg
  apply le_trans _ (mul_le_mul_of_nonneg_left hmg (Real.exp_nonneg _))
  unfold ProbabilityTheory.mgf
  rw [← integral_const_mul]
  apply le_of_eq
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring

private def combine {n : ℕ} : X × (Fin n → X) ≃ᵐ (Fin (n+1) → X) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm

private theorem combine_zero {n : ℕ} (x : X) (z : Fin n → X) :
    combine (x,z) 0 = x := by
  rw [combine,MeasurableEquiv.piFinSuccAbove_symm_apply]
  exact Fin.insertNth_apply_same (α := fun _ => X) 0 x z

private theorem combine_succ {n : ℕ} (x : X) (z : Fin n → X) (j : Fin n) :
    combine (x,z) j.succ = z j := by
  rw [combine,MeasurableEquiv.piFinSuccAbove_symm_apply, ← Fin.zero_succAbove j]
  exact Fin.insertNth_apply_succAbove (α := fun _ => X) 0 x z j

private theorem split_integral {n : ℕ} {f : (Fin (n+1) → X) → ℝ}
    (hf : Integrable f (Measure.pi fun _ => μ)) :
    (∫ z, f z ∂(Measure.pi fun _ => μ)) =
      ∫ z : Fin n → X, ∫ x, f (combine (x,z)) ∂μ ∂(Measure.pi fun _ => μ) := by
  have mp : MeasurePreserving (combine (X := X) (n := n))
      (μ.prod (Measure.pi fun _ => μ)) (Measure.pi fun _ => μ) :=
    MeasurePreserving.symm _ (measurePreserving_piFinSuccAbove (fun _ => μ) 0)
  rw [← mp.integral_comp' f]
  exact integral_prod_symm (f ∘ combine) ((mp.integrable_comp hf.aestronglyMeasurable).mpr hf)

/-- Iterating the one-coordinate exponential bound gives a product-measure
estimate with variance proxy n d² when each coordinate changes f by at most d. -/
theorem difference_mgf {n : ℕ} {f : (Fin n → X) → ℝ} {d : ℝ}
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ 2) (hd : 0 ≤ d)
    (hv : ∀ j : Fin n, ∀ z w, (∀ k, k ≠ j → z k = w k) → |f z - f w| ≤ d)
    (t : ℝ) :
    (∫ z, Real.exp (t * f z) ∂(Measure.pi fun _ => μ)) ≤
      Real.exp (t * (∫ z, f z ∂(Measure.pi fun _ => μ)) + n * (d^2 * t^2 / 2)) := by
  induction n with
  | zero =>
    have he : f = fun _ => f Fin.elim0 :=
      funext fun _ => congrArg f (Subsingleton.elim _ _)
    rw [he]
    simp
  | succ n ih =>
    let ν := Measure.pi fun _ : Fin n => μ
    let g (x : X) (z : Fin n → X) := f (combine (x,z))
    let h (z : Fin n → X) := ∫ x, g x z ∂μ
    have hg : Measurable (fun p : X × (Fin n → X) => g p.1 p.2) :=
      hf.comp combine.measurable
    have hgz (z : Fin n → X) : Measurable (fun x => g x z) :=
      hg.comp (measurable_id.prodMk measurable_const)
    have hi (z : Fin n → X) : Integrable (fun x => g x z) μ :=
      bounded_int μ (hgz z) (fun _ => hb _)
    have hm : Measurable h :=
      (hg.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
    have hh (z : Fin n → X) : |h z| ≤ 2 := mean_bound μ (hi z) (fun _ => hb _)
    have hvh (j : Fin n) (z w : Fin n → X) (he : ∀ k, k ≠ j → z k = w k) :
        |h z - h w| ≤ d := by
      unfold h
      rw [← integral_sub (hi z) (hi w)]
      apply mean_bound μ ((hi z).sub (hi w))
      intro x
      apply hv j.succ
      intro k hkj
      cases k using Fin.cases with
      | zero => rw [combine_zero, combine_zero]
      | succ k =>
        rw [combine_succ,combine_succ]
        exact he k (fun heq => hkj (congrArg Fin.succ heq))
    have hvx (z : Fin n → X) (x y : X) : |g x z - g y z| ≤ d := by
      apply hv 0
      intro k hk
      cases k using Fin.cases with
      | zero => exact (hk rfl).elim
      | succ k => rw [combine_succ,combine_succ]
    rw [split_integral μ (bounded_exp_int _ hf hb _), split_integral μ (bounded_int _ hf hb)]
    calc
      _ ≤ ∫ z, Real.exp (t * h z) * Real.exp (d^2 * t^2 / 2) ∂ν := by
        refine integral_mono_of_nonneg ?_ ((bounded_exp_int ν hm hh t).mul_const _) ?_
        · exact Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => Real.exp_nonneg _
        · exact Filter.Eventually.of_forall fun z => one_coordinate μ (hgz z) hd (hvx z) t
      _ = (∫ z, Real.exp (t * h z) ∂ν) * Real.exp (d^2 * t^2 / 2) := integral_mul_const _ _
      _ ≤ Real.exp (t * (∫ z, h z ∂ν) + n * (d^2 * t^2 / 2)) * Real.exp (d^2 * t^2 / 2) :=
        mul_le_mul_of_nonneg_right (ih hm hh hvh) (Real.exp_nonneg _)
      _ = _ := by
        change _ = Real.exp (t * (∫ z, h z ∂ν) + ((n+1:ℕ):ℝ) * (d^2 * t^2 / 2))
        rw [← Real.exp_add]
        push_cast
        congr 1
        ring

/-- One-sided bounded-difference inequality at the scale of a normalized
empirical process. It applies to any probability law on a measurable space. -/
theorem bounded_difference {n : ℕ} (hn : 0 < n) {f : (Fin n → X) → ℝ}
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ 2)
    (hd : ∀ j : Fin n, ∀ z w, (∀ k, k ≠ j → z k = w k) → |f z - f w| ≤ 1/(n:ℝ))
    {a : ℝ} (ha : 0 ≤ a) :
    (Measure.pi fun _ : Fin n => μ).real
      {z | (∫ w, f w ∂(Measure.pi fun _ => μ)) + a ≤ f z} ≤ Real.exp (-(n:ℝ)*a^2/2) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let ν := Measure.pi fun _ : Fin n => μ
  have hmg := difference_mgf μ hf hb (by positivity) hd ((n:ℝ)*a)
  apply (measure_ge_le_exp_mul_mgf (X := f) (μ := ν) _ (mul_nonneg hn'.le ha)
    (bounded_exp_int ν hf hb _)).trans
  apply (mul_le_mul_of_nonneg_left hmg (Real.exp_nonneg _)).trans_eq
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

#print axioms GMM.VC.bounded_difference
end GMM.VC
end
end PartDeviation

section PartTailVC
noncomputable section
namespace GMM.VC
open MeasureTheory
variable {X I : Type*} [MeasurableSpace X] [Fintype I] {n : ℕ}

/-- Uniform high-probability discrepancy for intersections of two halfspaces. -/
theorem tail_pair (μ : Measure X) [IsProbabilityMeasure μ]
    (F : X → I → ℝ) (hf : ∀ i, Measurable fun x => F x i)
    (j : I) (hj : ∀ x, F x j = 1) (hn : 0 < n) {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ E : Set (Fin n → X), MeasurableSet E ∧
      1 - ξ ≤ (Measure.pi fun _ : Fin n => μ).real E ∧ ∀ z ∈ E, ∀ a b : I → ℝ,
        let S := {x | 0 ≤ dotProduct a (F x) ∧ 0 ≤ dotProduct b (F x)}
        |(empirical z).real S - μ.real S| ≤
          1024 * Real.sqrt (((Fintype.card I:ℝ)+Real.log (2/ξ))/n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let ν := Measure.pi fun _ : Fin n => μ
  obtain ⟨e,_,_,he,hmean,hm,hb,hd⟩ := mean_pair μ F hf j hj hn
  let L := Real.log (2/ξ)
  have hl : 0 ≤ L := Real.log_nonneg ((one_le_div hξ).mpr (by linarith))
  let a := 2 * Real.sqrt (L/n)
  have ha : 0 ≤ a := by positivity
  let U := {z | (∫ w, e w ∂ν) + a ≤ e z}
  have hmU : MeasurableSet U := measurableSet_le measurable_const hm
  have htail : ν.real U ≤ ξ := by
    apply (bounded_difference μ hn hm hb hd ha).trans
    have ht : -(n:ℝ) * a^2 / 2 ≤ -L := by
      unfold a
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      field_simp
      linarith
    apply (Real.exp_le_exp.mpr ht).trans
    rw [Real.exp_neg,Real.exp_log (by positivity : 0 < 2/ξ), inv_div]
    linarith
  refine ⟨Uᶜ,hmU.compl,?_,?_⟩
  · change 1 - ξ ≤ ν.real Uᶜ
    rw [measureReal_compl hmU,show ν.real Set.univ = 1 by simp]
    linarith
  · intro z hz b c
    have hu : e z < (∫ w, e w ∂ν) + a := lt_of_not_ge hz
    have h₁ : Real.sqrt ((Fintype.card I:ℝ)/n) ≤ Real.sqrt ((Fintype.card I+L)/n) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (le_add_of_nonneg_right hl) hn'.le)
    have h₂ : Real.sqrt (L/n) ≤ Real.sqrt ((Fintype.card I+L)/n) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hn'.le)
    apply (he z b c).trans
    apply hu.le.trans
    have hmean' : (∫ w, e w ∂ν) ≤ 512 * Real.sqrt ((Fintype.card I:ℝ)/n) := hmean
    change _ ≤ 1024 * Real.sqrt ((Fintype.card I+L)/n)
    unfold a
    linarith [Real.sqrt_nonneg ((Fintype.card I+L)/n)]
#print axioms GMM.VC.tail_pair
end GMM.VC
end
end PartTailVC

section PartUniformMoments
/-! Uniform estimation of all Gaussian-windowed directional moments from
one independent sample, with no distributional assumption beyond being
a probability measure. -/
noncomputable section
namespace GMM.VC
open Finset MeasureTheory

/-- On one measurable event of probability at least 1−ξ, all affine
maps, all directions of squared length at most 9d and all orders through
4k have error at most β/20, where β = w/B^(3000k). In particular this
covers the invertible maps and orders through 4k−2 used by the search. -/
theorem uniform_moments {d k n : ℕ} (μ : Measure (Point d)) [IsProbabilityMeasure μ]
    {B w ξ C : ℝ} (hd : 0 < d) (hk : 0 < k)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hw : 0 < w)
    (hB : 16*(d:ℝ)*k ≤ B) (hC : 10^10 ≤ C)
    (hn : C * ((d:ℝ)^2 + Real.log (1/ξ)) * B^(6120*k) / w^2 ≤ n) :
    ∃ E : Set (Fin n → Point d), MeasurableSet E ∧
      1 - ξ ≤ (Measure.pi fun _ : Fin n => μ).real E ∧
      ∀ z ∈ E, ∀ (T : Coordinates d) (v : Point d), (∑ i, (v i)^2) ≤ 9*(d:ℝ) →
      ∀ j ≤ 4*k,
      |(∑ i, windowed T B v j (z i)) / n - (∫ x, windowed T B v j x ∂μ)| ≤
        w / B^(3000*k) / 20 := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hB₀ : 16 ≤ B := by nlinarith
  have hB₁ : (d:ℝ) ≤ B := by nlinarith
  have hB₂ : (k:ℝ) ≤ B := by nlinarith
  obtain ⟨hn',hsize⟩ := window_sample hd hξ hξ' hw hB₀ hC hn
  obtain ⟨E,hm,hprob,h⟩ := tail_pair μ lift measurable_lift (none,none) lift_one hn' hξ hξ'
  refine ⟨E,hm,hprob,?_⟩
  intro z hz T v hv j hj
  let e := 1024 * Real.sqrt (((Fintype.card (Feature d):ℝ) + Real.log (2/ξ))/n)
  have hp : PairBound (empirical z) μ e := h z hz
  have _ := empirical_probability hn' z
  have ht := moment_transfer (empirical z) μ hp (by unfold e; positivity)
    hB₀ hB₁ hB₂ hk T v hv hj
  rw [integral_empirical hn' z _ (measurable_windowed _ _ _ _)] at ht
  exact ht.2.trans hsize

end GMM.VC
end
#print axioms GMM.VC.uniform_moments
end PartUniformMoments

section PartBatchEvent
/-! Pull the uniform window event back to a larger probability space.
No independence between the choice of coordinates and the batch is
required, and the choices of different nodes may be dependent. -/
noncomputable section
namespace GMM.VC
open MeasureTheory Finset

def Accurate {d n : ℕ} (k : ℕ) (μ : Measure (Point d)) (B w : ℝ)
    (z : Fin n → Point d) : Prop :=
  ∀ (T : Coordinates d) (v : Point d), (∑ i, (v i)^2) ≤ 9*(d:ℝ) →
  ∀ j ≤ 4*k, |(∑ i, windowed T B v j (z i))/n - (∫ x, windowed T B v j x ∂μ)| ≤
    w / B^(3000*k) / 20

theorem bad_batch {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d k n : ℕ} (μ : Measure (Point d)) [IsProbabilityMeasure μ]
    {B w ξ C : ℝ} (hd : 0 < d) (hk : 0 < k)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hw : 0 < w)
    (hB : 16*(d:ℝ)*k ≤ B) (hC : 10^10 ≤ C)
    (hn : C * ((d:ℝ)^2 + Real.log (1/ξ)) * B^(6120*k) / w^2 ≤ n)
    {z : Ω → Fin n → Point d}
    (hz : MeasurePreserving z P (Measure.pi fun _ : Fin n => μ)) :
    ∃ bad : Set Ω, MeasurableSet bad ∧ P.real bad ≤ ξ ∧
      ∀ ω ∉ bad, Accurate k μ B w (z ω) := by
  obtain ⟨E,hm,hp,ha⟩ := uniform_moments μ hd hk hξ hξ' hw hB hC hn
  refine ⟨z ⁻¹' Eᶜ,hm.compl.preimage hz.measurable,?_,?_⟩
  · let ν := Measure.pi fun _ : Fin n => μ
    have he : P.real (z ⁻¹' Eᶜ) = ν.real Eᶜ :=
      congrArg ENNReal.toReal (hz.measure_preimage hm.compl.nullMeasurableSet)
    rw [he,measureReal_compl hm,show ν.real Set.univ = 1 by simp]
    exact sub_le_comm.mp hp
  · intro ω hω
    exact ha _ (not_not.mp hω)

end GMM.VC
end
#print axioms GMM.VC.bad_batch
end PartBatchEvent

section PartVCDimension
noncomputable section
namespace GMM.VC
open Finset

/-- The VC dimension of a pair of halfspaces in r features is at most
128r. This version uses Mathlib's finite VC dimension on any sample. -/
theorem vc_pair {X ι I : Type*} [Fintype I] {C : ι → Set X} {F : X → I → ℝ}
    (h : PairClass C F) (hd : 0 < Fintype.card I) {n : ℕ} (z : Fin n → X) :
    (patterns C z).vcDim ≤ 128 * Fintype.card I := by
  classical
  apply Finset.sup_le
  intro s hs
  let f := s.orderEmbOfFin rfl
  let y := fun i => z (f i)
  have hfull : patterns C y = univ := by
    ext T
    simp only [mem_univ,iff_true]
    have hsub : T.image f ⊆ s := by
      intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact s.orderEmbOfFin_mem rfl i
    obtain ⟨U,hU,hU'⟩ := (mem_shatterer.mp hs) hsub
    obtain ⟨c,hc⟩ := mem_patterns.mp hU
    apply mem_patterns.mpr
    refine ⟨c,fun i => ?_⟩
    change i ∈ T ↔ z (f i) ∈ C c
    have hmem : f i ∈ T.image f ↔ i ∈ T := by
      constructor
      · intro hi
        obtain ⟨k,hk,he⟩ := mem_image.mp hi
        exact f.injective he ▸ hk
      · exact fun hi => mem_image.mpr ⟨i,hi,rfl⟩
    rw [← hc,← hmem]
    rw [← hU',mem_inter,and_iff_right (s.orderEmbOfFin_mem rfl i)]
  have hm : 2^s.card ≤ (patterns C y).card := by
    rw [hfull,card_univ,Fintype.card_finset,Fintype.card_fin]
  have hlog : (1:ℝ)/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hq : (s.card:ℝ) ≤ 4^(0:ℕ) * (3 * Real.log ((2^s.card:ℕ):ℝ)+1)+1 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,pow_zero]
    nlinarith [Nat.cast_nonneg (α := ℝ) s.card]
  have he := patterns_inverse h hd y hm hq
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.log_le_iff_le_exp (by positivity),Real.log_pow] at he
  have hcast : (s.card:ℝ) ≤ 128 * (Fintype.card I:ℝ) := by
    norm_num at he
    nlinarith [Nat.cast_nonneg (α := ℝ) s.card]
  exact_mod_cast hcast

end GMM.VC
end
#print axioms GMM.VC.vc_pair
end PartVCDimension

section PartVCOracle
/-! The randomized list run with the actual estimates from the shared
batch. The population moment identity specifies which windowed mixture
is represented in a particular coordinate system. -/
noncomputable section
namespace GMM.VC
open Finset MeasureTheory GMM.Lift GMM.Direction GMM.Bisection
open GMM.Transport (heat)

variable {d k n : ℕ} {B w : ℝ} {z : Fin n → Point d}
  {T : Coordinates d} {μ : Measure (Point d)}
  {m : Fin k → Point d} {V : Fin k → Mat (Fin d)} {u : Fin k → ℝ}

/-- Empirical moments used by every call in the selected coordinates. -/
def observed (T : Coordinates d) (B : ℝ) (z : Fin n → Point d) (v : Point d) (j : ℕ) : ℝ :=
  (∑ i, windowed T B v j (z i)) / n

/-- Population moment formula for the unnormalized windowed mixture. -/
def Projected (μ : Measure (Point d)) (T : Coordinates d) (B : ℝ)
    (m : Fin k → Point d) (V : Fin k → Mat (Fin d)) (u : Fin k → ℝ) : Prop :=
  ∀ (v : Point d), nrm v ≤ 3 * Real.sqrt d → ∀ j ≤ 4*k-2,
    (∫ x, windowed T B v j x ∂μ) = ∑ i, u i * heat (proj m V v i) j

theorem Accurate.direction (ha : GMM.VC.Accurate k μ B w z) (h : Projected μ T B m V u)
    (v : Point d) (hv : nrm v ≤ 3 * Real.sqrt d) :
    GMM.Direction.Accurate m V u B w (observed T B z v) v := by
  intro j hj
  have hsq : (∑ i, (v i)^2) ≤ 9*(d:ℝ) := by
    have hs := (Real.sqrt_le_iff.mp hv).2
    rw [mul_pow,Real.sq_sqrt (by positivity)] at hs
    norm_num at hs
    exact hs
  rw [← h v hv j hj,abs_sub_comm]
  exact ha T v hsq j (by omega)

/-- Statistical conditions on the windowed mixture required by the
crude reconstruction step. -/
structure WindowModel (μ : Measure (Point d)) (T : Coordinates d) (B : ℝ)
    (m : Fin k → Point d) (V : Fin k → Mat (Fin d)) (u : Fin k → ℝ) : Prop where
  projected : Projected μ T B m V u
  nonneg : ∀ a, 0 ≤ u a
  mass : ∑ a, u a ≤ 1
  damp : ∀ a, u a ≤ Real.exp (-(nrm (m a)^2 / (2*B^20)))
  sym : ∀ a, Sym (V a)
  psd : ∀ a, PSD (V a)
  cap : ∀ a x, bil (V a) x x ≤ nrm x ^ 2 * B^20

/-- A single direction event is valid for every accurate batch. -/
theorem empirical_randomized_list (ρ : Measure (Point d)) [ρ.IsAddHaarMeasure]
    (h : WindowModel μ T B m V u) (hB : 100 ≤ B) (hk : 1 ≤ k)
    (hd : 1 ≤ d) (hdB : (d:ℝ) ≤ B) (hkB : 2000000*(k:ℝ) ≤ B)
    (hw : 0 < w) (hw' : w ≤ 1) (n : ℕ) :
    ∃ S : Set (Point d), MeasurableSet S ∧ 1 - (B^12)⁻¹ ≤ (uniformCube ρ).real S ∧
      ∀ g ∈ S, ∀ z : Fin n → Point d, GMM.VC.Accurate k μ B w z →
        (crude k B w g (observed T B z)).card ≤ 10*k*d^2 ∧
        Represents m V u B w (crude k B w g (observed T B z)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨S,hm,hp,hg⟩ := randomized_list ρ hB hk (by simpa using hdB) hkB hw hw'
    h.nonneg h.mass h.damp h.sym h.psd h.cap
  refine ⟨S,hm,hp,?_⟩
  intro g hgs z hz
  obtain ⟨_,hn,hr⟩ := hg g hgs
  simp only [Fintype.card_fin] at hn hr
  exact hr _ (fun v hv => hz.direction h.projected v (hn v hv))

variable {O : (ℕ → ℝ) → Box (Axes k) → Bool}

/-- Version using finitely many Boolean feasibility decisions and
bisection, with the same empirical input. -/
theorem empirical_oracle_list (ρ : Measure (Point d)) [ρ.IsAddHaarMeasure]
    (hO : ∀ M, Valid (problem k d B w M) (O M))
    (h : WindowModel μ T B m V u) (hB : 100 ≤ B) (hk : 1 ≤ k)
    (hd : 1 ≤ d) (hdB : (d:ℝ) ≤ B) (hkB : 2000000*(k:ℝ) ≤ B)
    (hw : 0 < w) (hw' : w ≤ 1) (n : ℕ) :
    ∃ S : Set (Point d), MeasurableSet S ∧ 1 - (B^12)⁻¹ ≤ (uniformCube ρ).real S ∧
      ∀ g ∈ S, ∀ z : Fin n → Point d, GMM.VC.Accurate k μ B w z →
        (bisectList k B w g (observed T B z) O).card ≤ 10*k*d^2 ∧
        Represents m V u B w (bisectList k B w g (observed T B z) O) := by
  have : NeZero d := ⟨by omega⟩
  have ho : ∀ M, Valid (problem k (Fintype.card (Fin d)) B w M) (O M) := by simpa using hO
  obtain ⟨S,hm,hp,hg⟩ := oracle_randomized_list ρ ho hB hk (by simpa using hdB) hkB hw hw'
    h.nonneg h.mass h.damp h.sym h.psd h.cap
  refine ⟨S,hm,hp,?_⟩
  intro g hgs z hz
  obtain ⟨_,hn,hr⟩ := hg g hgs
  simp only [Fintype.card_fin] at hn hr
  exact hr _ (fun v hv => hz.direction h.projected v (hn v hv))

end GMM.VC
end
#print axioms GMM.VC.empirical_randomized_list
#print axioms GMM.VC.empirical_oracle_list
end PartVCOracle

