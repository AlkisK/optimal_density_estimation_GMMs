module
public import GMM
public import GMMExtras
public import GMMGaussian
public import GMMReferences
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

section PartContProj
namespace GMM.Optimize

/-- Every nearest-point selection on a convex set is continuous by
nonexpansiveness of the metric projection. -/
theorem continuous_best {r : ℕ} {C : Set (H r)} (hc : Convex ℝ C) {P : H r → H r}
    (hp : ∀ u, P u ∈ C) (hm : ∀ u, ∀ v ∈ C, ‖u - P u‖ ≤ ‖u - v‖) :
    Continuous P := by
  apply Metric.continuous_iff.mpr
  intro u ε hε
  refine ⟨ε,hε,?_⟩
  intro v hv
  rw [dist_eq_norm] at hv ⊢
  exact (project_nonexpansive hc (hp v) (hm v) (hp u) (hm u)).trans_lt hv

/-- On a nonempty closed convex feasible set, one may choose a single
continuous projection for all inputs. -/
theorem continuous_projector_exists {r : ℕ} {C : Set (H r)}
    (hc : Convex ℝ C) (hclosed : IsClosed C) (hne : C.Nonempty) :
    ∃ P : H r → H r, Continuous P ∧ (∀ u, P u ∈ C) ∧
      ∀ u, ∀ v ∈ C, ‖u - P u‖ ≤ ‖u - v‖ := by
  choose P hp hm using project_exists hc hclosed hne
  exact ⟨P,continuous_best hc hp hm,hp,hm⟩

end GMM.Optimize
#print axioms GMM.Optimize.continuous_best
#print axioms GMM.Optimize.continuous_projector_exists
end PartContProj

section PartCoeffSpace
noncomputable section
namespace GMM.Learner
open MeasureTheory GMM.Gaussian GMM.Fit GMM.Pipeline GMM.Dimension
variable {k d : ℕ} {X : Type*} [MeasurableSpace X]

/-- The sigma algebra observes all entries of the affine whitening map. -/
def coefficients (p : Component d) : (Fin d → V d) × V d :=
  ((fun i j => p.matrix i j), p.bias)

instance parameterSpace : MeasurableSpace (Component d) :=
  MeasurableSpace.comap coefficients inferInstance

theorem coefficients_measurable : Measurable (coefficients (d := d)) :=
  fun s hs => ⟨s, hs, rfl⟩

theorem measurable_refs {l : X → Fin k → Component d} :
    Measurable l ↔
      (∀ j i r, Measurable (fun t => (l t j).matrix i r)) ∧
      ∀ j, Measurable (fun t => (l t j).bias) := by
  constructor
  · intro hl
    have h (j : Fin k) := coefficients_measurable.comp ((measurable_pi_apply j).comp hl)
    exact ⟨fun j i r => (measurable_pi_apply r).comp ((measurable_pi_apply i).comp (h j).fst),
      fun j => (h j).snd⟩
  · rintro ⟨hA,hb⟩
    apply Measurable.of_eval
    intro j
    have h : Measurable (fun t => coefficients (l t j)) :=
      (Measurable.of_eval fun i => Measurable.of_eval fun r => hA j i r).prodMk (hb j)
    rintro _ ⟨s,hs,rfl⟩
    exact h hs

theorem project_continuous (d : ℕ) (hk : 1 ≤ k) (η : ℝ) :
    Continuous (project d hk η) := by
  exact Optimize.continuous_best (Optimize.feasible_convex (Blocks.region_convex (enum d k)))
    (fun u => (Classical.choose_spec (nearest_exists d hk u)).1)
    (fun u => (Classical.choose_spec (nearest_exists d hk u)).2)

#print axioms GMM.Learner.measurable_refs
#print axioms GMM.Learner.project_continuous
end GMM.Learner
end
end PartCoeffSpace

section PartKernelSample
noncomputable section
namespace GMM.Learner
open MeasureTheory ProbabilityTheory GMM.Fit GMM.Pipeline GMM.Taylor
open scoped unitInterval
variable {X : Type*} [MeasurableSpace X] {d k : ℕ}

/-- One uniform seed suffices for a jointly measurable batch from a
family of probability laws on a standard Borel space. The auxiliary map
from one uniform to n independent uniforms is independent of the family. -/
theorem kernel_batch {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (κ : Kernel X Y) [IsMarkovKernel κ] (n : ℕ) :
    ∃ a : X → unitInterval → Fin n → Y, Measurable (Function.uncurry a) ∧
      ∀ x, MeasurePreserving (a x) volume (Measure.pi fun _ => κ x) := by
  obtain ⟨draw,hm,hl⟩ := κ.exists_measurable_map_eq_unitInterval
  let μ := (volume : Measure unitInterval)
  let ν := Measure.pi (fun _ : Fin n => μ)
  obtain ⟨splitSeed,hsm,hsl⟩ := ν.exists_measurable_map_eq
  have hsplit : MeasurePreserving splitSeed μ ν := ⟨hsm,hsl⟩
  let a (x : X) (t : unitInterval) (i : Fin n) := draw x (splitSeed t i)
  refine ⟨a,?_,?_⟩
  · apply Measurable.of_eval
    intro i
    have hs : Measurable (fun p : X × unitInterval => (p.1, splitSeed p.2 i)) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp (hsm.comp measurable_snd))
    exact hm.comp hs
  · intro x
    have hdx : Measurable (draw x) :=
      hm.comp (show Measurable (fun t : unitInterval => (x,t)) from
        measurable_const.prodMk measurable_id)
    have hbatch : MeasurePreserving (fun u : Fin n → unitInterval => fun i => draw x (u i))
        ν (Measure.pi fun _ : Fin n => κ x) := by
      refine ⟨Measurable.of_eval (fun i => hdx.comp (measurable_pi_apply i)),?_⟩
      have hmap : Measure.map (draw x) μ = κ x := hl x
      have : IsProbabilityMeasure (Measure.map (draw x) μ) := by rw [hmap]; infer_instance
      exact (Measure.pi_map_pi (μ := fun _ : Fin n => μ) (f := fun _ => draw x)
        (fun _ => hdx.aemeasurable)).trans (congrArg Measure.pi (funext fun _ => hmap))
    exact hbatch.comp hsplit

/-- The parameter x need not carry a probability law. The batch is
correct at each parameter, including null values of any upstream law. -/
theorem kernel_sample (f : X → V d → ℝ) (hme : Measurable (Function.uncurry f))
    (h : ∀ x, Density volume (f x)) (n : ℕ) :
    ∃ a : X → unitInterval → Fin n → V d, Measurable (Function.uncurry a) ∧
      ∀ x, MeasurePreserving (a x) volume (Measure.pi fun _ => under volume (f x)) := by
  let φ := fun x y => ENNReal.ofReal (f x y)
  let κ := (Kernel.const X (volume : Measure (V d))).withDensity φ
  have hm : Measurable (Function.uncurry φ) := hme.ennreal_ofReal
  have he (x : X) : κ x = under volume (f x) := by
    unfold κ
    rw [Kernel.withDensity_apply _ hm,Kernel.const_apply]
    rfl
  have : IsMarkovKernel κ := ⟨fun x => by rw [he]; exact under_probability (h x)⟩
  obtain ⟨a,ha,hp⟩ := kernel_batch κ n
  refine ⟨a,ha,fun x => ?_⟩
  rw [← he x]
  exact hp x

#print axioms kernel_sample

end GMM.Learner
end
end PartKernelSample

section PartSelectMeas
noncomputable section
namespace GMM.Fit.BasisData
open Matrix Finset MeasureTheory
variable {X : Type*} [MeasurableSpace X] {n m r : ℕ}
  {z : X → Fin n → V r} {z' : X → Fin m → V r}

private theorem dot_meas {a b : X → V r} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => a x ⬝ᵥ b x) := by
  unfold dotProduct
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_pi_apply i).comp ha).mul ((measurable_pi_apply i).comp hb)

private theorem signs_meas {u : X → V r} (hz : Measurable z) (hu : Measurable u) (i : Fin n) :
    Measurable (fun x => sgn (u x ⬝ᵥ z x i)) := by
  have h := dot_meas hu ((measurable_pi_apply i).comp hz)
  exact Measurable.ite (measurableSet_lt h measurable_const) measurable_const measurable_const

theorem measurable_empirical {u : X → V r} (hz : Measurable z) (hu : Measurable u) :
    Measurable (fun x => empirical (z x) (u x)) := by
  apply Measurable.of_eval
  intro j
  unfold empirical
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro i _
  exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hz)).mul (signs_meas hz hu i)

theorem measurable_labels {u : X → V r} (hz : Measurable z) (hu : Measurable u) :
    Measurable (fun x => labels (z x) (u x)) := by
  unfold labels
  exact (Finset.measurable_fun_sum _ fun i _ => signs_meas hz hu i).div_const _

private theorem det_meas {M : X → Mat r} (h : ∀ i j, Measurable fun x => M x i j) :
    Measurable (fun x => (M x).det) := by
  induction r with
  | zero => simp [Matrix.det_isEmpty]
  | succ r ih =>
    simp_rw [Matrix.det_succ_row_zero]
    apply Finset.measurable_fun_sum
    intro j _
    apply Measurable.mul (measurable_const.mul (h 0 j))
    exact ih (M := fun x => (M x).submatrix Fin.succ j.succAbove) fun i k => h _ _

variable {S : X → BasisData r}

theorem measurable_dual (hs : Measurable (fun x i j => (S x).B i j)) (i : Fin r) :
    Measurable (fun x => (S x).dual i) := by
  have hB (i j : Fin r) : Measurable fun x => (S x).B i j := hs.eval.eval
  apply Measurable.of_eval
  intro j
  simp only [dual,Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,
    Ring.inverse_eq_inv,Matrix.adjugate_apply]
  apply Measurable.mul (det_meas hB).inv
  apply det_meas
  intro a b
  by_cases he : a = j
  · subst a
    simp
  · simp only [Matrix.updateRow_ne he]
    exact hB a b

theorem measurable_pivot (hz : Measurable z) (hz' : Measurable z')
    (hs : Measurable (fun x i j => (S x).B i j)) (hy : Measurable fun x => (S x).y)
    (i : Fin r) :
    Measurable (fun x j k => ((S x).pivot (empirical (z x)) (labels (z' x)) i).B j k) ∧
    Measurable (fun x => ((S x).pivot (empirical (z x)) (labels (z' x)) i).y) := by
  have hd := measurable_dual hs i
  constructor
  · apply Measurable.of_eval
    intro j
    apply Measurable.of_eval
    intro k
    by_cases hk : k = i
    · subst k
      simp only [pivot,Matrix.updateCol_self]
      exact (measurable_empirical hz hd).eval
    · simp only [pivot,Matrix.updateCol_ne hk]
      exact hs.eval.eval
  · apply Measurable.of_eval
    intro k
    by_cases hk : k = i
    · subst k
      simp only [pivot,Function.update_self]
      exact measurable_labels hz' hd
    · simp only [pivot,Function.update_of_ne hk]
      exact hy.eval

private theorem cells_meas (hz : Measurable z) (hs : Measurable (fun x i j => (S x).B i j))
    (T : Finset (Fin r)) :
    MeasurableSet {x | (S x).violations (empirical (z x)) = T} := by
  have h (i : Fin r) : MeasurableSet {x | i ∈ (S x).violations (empirical (z x))} := by
    simp only [violations,Finset.mem_filter,Finset.mem_univ,true_and]
    have hd := measurable_dual hs i
    exact measurableSet_lt measurable_const (dot_meas hd (measurable_empirical hz hd))
  have he : {x | (S x).violations (empirical (z x)) = T} =
      ⋂ i, {x | i ∈ (S x).violations (empirical (z x)) ↔ i ∈ T} := by
    ext x
    simp [Finset.ext_iff]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ∈ T
  · simpa only [hi,iff_true] using h i
  · simp only [hi,iff_false]
    exact (h i).compl

private theorem on_cells {β : Type*} [MeasurableSpace β] {f : X → β}
    (c : X → Finset (Fin r)) (hc : ∀ T, MeasurableSet {x | c x = T})
    (hs : ∀ T, ∃ g : X → β, Measurable g ∧ ∀ x, c x = T → f x = g x) :
    Measurable f := by
  intro s hsm
  choose g hg he using hs
  have heq : f ⁻¹' s = ⋃ T, {x | c x = T} ∩ g T ⁻¹' s := by
    ext x
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨c x,rfl,show g (c x) x ∈ s by rw [← he _ _ rfl]; exact h⟩
    · intro h
      obtain ⟨T,hx,hg⟩ := Set.mem_iUnion.mp h
      change f x ∈ s
      rw [he T x hx]
      exact hg
  rw [heq]
  exact MeasurableSet.iUnion fun T => (hc T).inter ((hg T) hsm)

private def entries (A : BasisData r) : (Fin r → V r) × V r :=
  (fun i j => A.B i j,A.y)

private theorem measurable_run (hz : Measurable z) (hz' : Measurable z')
    (fuel : ℕ) (hs : Measurable (fun x i j => (S x).B i j))
    (hy : Measurable fun x => (S x).y) :
    Measurable (fun x => entries (run (empirical (z x)) (labels (z' x)) fuel (S x))) := by
  induction fuel generalizing S with
  | zero => exact hs.prodMk hy
  | succ fuel ih =>
    apply on_cells (fun x => (S x).violations (empirical (z x))) (cells_meas hz hs)
    intro T
    by_cases ht : T.Nonempty
    · let i := T.min' ht
      let R : X → BasisData r := fun x => (S x).pivot (empirical (z x)) (labels (z' x)) i
      obtain ⟨h₁,h₂⟩ := measurable_pivot hz hz' hs hy i
      refine ⟨_,ih (S := R) h₁ h₂,?_⟩
      intro x hx
      simp only [run,hx,dite_eq_left ht]
      rfl
    · refine ⟨fun x => entries (S x),hs.prodMk hy,?_⟩
      intro x hx
      simp only [run,hx,dite_eq_right ht]

/-- Selection is measurable even on singular intermediate matrices. The
entries are bundled as a function of two indices to use the product σ-algebra. -/
theorem measurable_select (hz : Measurable z) (hz' : Measurable z') (η : ℝ) (fuel : ℕ) :
    Measurable (fun x i j => (select (z x) (labels (z' x)) η fuel).B i j) ∧
    Measurable (fun x => (select (z x) (labels (z' x)) η fuel).y) := by
  have h := measurable_run (S := fun _ => start r η) hz hz' fuel measurable_const measurable_const
  exact ⟨h.fst,h.snd⟩

#print axioms GMM.Fit.BasisData.measurable_select
end GMM.Fit.BasisData
end
end PartSelectMeas

section PartIterateMeas
noncomputable section
namespace GMM.Pipeline
open GMM.Fit GMM.Optimize Finset
variable {r : ℕ} {X : Type*} [MeasurableSpace X]
  {S : X → BasisData r} {u : X → H r}

/-- The indices tied for the maximum form a finite measurable-valued
predicate. The original classical choice is a fixed function of that
predicate, so it is measurable even on ties. -/
theorem measurable_active (hr : 0 < r)
    (h : ∀ i, Measurable (fun x => residual (S x) (u x) i)) :
    Measurable (fun x => active hr (S x) (u x)) := by
  classical
  let ties (x : X) (i : Fin r) : Prop :=
    ∀ j, |residual (S x) (u x) j| ≤ |residual (S x) (u x) i|
  let pick (p : Fin r → Prop) : Fin r :=
    if he : ∃ i, p i then Classical.choose he else ⟨0,hr⟩
  have ht : Measurable ties := by
    apply Measurable.of_eval
    intro i
    apply measurableSet_setOfPred.mp
    rw [show {x | ties x i} = ⋂ j, {x | |residual (S x) (u x) j| ≤
        |residual (S x) (u x) i|} by ext x; simp [ties]]
    have habs (k : Fin r) : Measurable (fun x => |residual (S x) (u x) k|) :=
      continuous_abs.measurable.comp (h k)
    exact MeasurableSet.iInter fun j => measurableSet_le (habs j) (habs i)
  have he : (fun x => active hr (S x) (u x)) = pick ∘ ties := by
    funext x
    change active hr (S x) (u x) = pick (ties x)
    unfold pick
    rw [dite_eq_left (show ∃ i, ties x i from active_exists hr (S x) (u x))]
    rfl
  rw [he]
  exact (measurable_of_countable pick).comp ht

theorem measurable_gradient (hr : 0 < r)
    (hB : ∀ i j, Measurable (fun x => (S x).B i j))
    (hy : Measurable (fun x => (S x).y)) (hu : Measurable u) :
    Measurable (fun x => gradient hr (S x) (u x)) := by
  have hrw (i : Fin r) : Measurable (fun x => row (S x) i) := by
    have hc : Measurable (fun x => (S x).column i) :=
      Measurable.of_eval fun j => hB j i
    exact (PiLp.continuous_toLp 2 (fun _ : Fin r => ℝ)).measurable.comp hc
  have hres (i : Fin r) : Measurable (fun x => residual (S x) (u x) i) := by
    simp only [residual_dot,dotProduct]
    refine Measurable.sub (Finset.measurable_fun_sum _ fun j _ => ?_) hy.eval
    exact ((PiLp.continuous_apply 2 (fun _ : Fin r => ℝ) j).measurable.comp hu).mul (hB j i)
  have ha := measurable_active hr hres
  have he : (fun x => gradient hr (S x) (u x)) = fun x =>
      ∑ i : Fin r, if active hr (S x) (u x) = i then
        Fit.sgn (residual (S x) (u x) i) • row (S x) i else 0 := by
    funext x
    simp [gradient]
  rw [he]
  apply Finset.measurable_fun_sum
  intro i _
  refine Measurable.ite (measurableSet_eq_fun ha measurable_const) ?_ measurable_const
  have hs : Measurable (fun x => Fit.sgn (residual (S x) (u x) i)) :=
    Measurable.ite (measurableSet_lt (hres i) measurable_const) measurable_const measurable_const
  exact hs.smul (hrw i)

/-- A fixed number of the original projected subgradient steps is
measurable as a function of the data, for any measurable projection. -/
theorem measurable_iterate (hr : 0 < r) {P : H r → H r}
    (hB : ∀ i j, Measurable (fun x => (S x).B i j))
    (hy : Measurable (fun x => (S x).y)) (hP : Measurable P)
    (η R : ℝ) (t : ℕ) :
    Measurable (fun x => iterate hr (S x) P η R t) := by
  induction t with
  | zero => simp only [iterate]; exact measurable_const
  | succ t ih =>
    simp only [iterate]
    have hη : Measurable (fun _ : X => η / (2*R^2)) := measurable_const
    exact hP.comp (ih.sub (hη.smul (measurable_gradient hr hB hy ih)))

/-- Averaging the iterates and passing to ordinary coordinates preserves
measurability for every deterministic iteration count. -/
theorem measurable_mean_iterate (hr : 0 < r) {P : H r → H r}
    (hB : ∀ i j, Measurable (fun x => (S x).B i j))
    (hy : Measurable (fun x => (S x).y)) (hP : Measurable P)
    (η R : ℝ) (t : ℕ) :
    Measurable (fun x => (∑ u ∈ Finset.range t,
      (t:ℝ)⁻¹ • iterate hr (S x) P η R u).ofLp) := by
  have hc : Measurable (fun _ : X => (t:ℝ)⁻¹) := measurable_const
  have hm : Measurable (fun x => ∑ u ∈ Finset.range t,
      (t:ℝ)⁻¹ • iterate hr (S x) P η R u) :=
    Finset.measurable_fun_sum _ fun u _ =>
      hc.smul (measurable_iterate hr hB hy hP η R u)
  apply Measurable.of_eval
  intro i
  exact (PiLp.continuous_apply 2 (fun _ : Fin r => ℝ) i).measurable.comp hm

#print axioms GMM.Pipeline.measurable_iterate
#print axioms GMM.Pipeline.measurable_mean_iterate
end GMM.Pipeline
end
end PartIterateMeas

section PartFeatureMeas
noncomputable section
namespace GMM.Learner
open MeasureTheory Finset GMM.Fit GMM.Blocks GMM.Pipeline GMM.Gaussian
open GMM.Gaussian.Component
open GMM.Taylor (basis ratio sampling)
variable {d k : ℕ} {X : Type*} [MeasurableSpace X]

/-- Evaluating a Gaussian at a data-dependent point, allowing the whitening
map to depend measurably on the same data. -/
theorem component_measurable {p : X → Component d} {x : X → V d}
    (hA : ∀ i r, Measurable (fun t => (p t).matrix i r))
    (hb : Measurable (fun t => (p t).bias)) (hx : Measurable x) :
    Measurable (fun t => (p t).whitening (x t)) ∧
    Measurable (fun t => (p t).density (x t)) := by
  have hW : Measurable (fun t => (p t).whitening (x t)) := by
    apply Measurable.of_eval
    intro i
    change Measurable (fun t => (p t).bias i + ∑ r, (p t).matrix i r * x t r)
    exact hb.eval.add (Finset.measurable_sum _ fun r _ => (hA i r).mul hx.eval)
  have hd : Measurable (fun t => |(p t).matrix.det|) := by
    have hm : Measurable (fun t i r => (p t).matrix i r) :=
      Measurable.of_eval fun i => Measurable.of_eval (hA i)
    have hc : Continuous (fun a : Fin d → Fin d → ℝ => Matrix.of a) :=
      continuous_matrixOf.mpr continuous_id
    exact hc.matrix_det.abs.measurable.comp hm
  have hs : Measurable (Gaussian.standard : V d → ℝ) := pdf_measurable _ _
  exact ⟨hW,hd.mul (hs.comp hW)⟩

/-- Joint measurability of the estimator's full vector of PSD features and
its normalizing density. The reference parameters and input point may vary
together and no independence assumption is needed. -/
theorem feature_measurable {l : X → Fin k → Component d} {x : X → V d}
    (hA : ∀ j i r, Measurable (fun t => (l t j).matrix i r))
    (hb : ∀ j, Measurable (fun t => (l t j).bias)) (hx : Measurable x) :
    Measurable (fun t => featureMap (l t) (x t)) ∧
    Measurable (fun t => env (l t) (x t)) := by
  have h (j : Fin k) := component_measurable (p := fun t => l t j) (hA j) (hb j) hx
  have hv (j : Fin k) (i : Fin (size d k)) :
      Measurable (fun t => basis (fun j => (l t j).whitening) (10000*k) j (x t) i) :=
    (Hermite.tensor_continuous (Hermite.index d (2*(10000*k)-1) i)).measurable.comp (h j).1
  have he : Measurable (fun t => env (l t) (x t)) := by
    unfold env envelopePDF sampling envelope
    exact (Finset.measurable_sum _ fun j _ => (h j).2.mul
      (Finset.measurable_sum _ fun i _ => (hv j i).pow_const 2)).div_const _
  refine ⟨Measurable.of_eval fun i => ?_,he⟩
  unfold featureMap coordinatesOf compress scaled feature ratio
  let u := enum d k i
  exact measurable_const.mul (((((h u.1).2.div he).mul
    (hv u.1 u.2.1.1)).mul (hv u.1 u.2.1.2)).div_const _)

#print axioms GMM.Learner.feature_measurable
end GMM.Learner
end
end PartFeatureMeas

section PartJointEstimator
noncomputable section
namespace GMM.Learner
open MeasureTheory GMM.Gaussian GMM.Gaussian.Component GMM.Fit GMM.Pipeline GMM.Dimension
open GMM.Optimize (H)
open scoped unitInterval
variable {d n k r m : ℕ} {X : Type*} [MeasurableSpace X]

theorem estimate_measurable (hr : 0 < r) {P : H r → H r} (hP : Measurable P)
    (η R : ℝ) (a N : ℕ) {z : X → Fin n → V r} {z' : X → Fin m → V r}
    (hz : Measurable z) (hz' : Measurable z') :
    Measurable (fun x => estimate hr P η R a N (z x) (z' x)) := by
  have h := BasisData.measurable_select hz hz' η (a*r)
  exact measurable_mean_iterate hr
    (S := fun x => BasisData.select (z x) (labels (z' x)) η (a*r))
    (fun i j => h.1.eval.eval) h.2 hP η R N

theorem joint_features {l : X → Fin k → Component d} {x : X → V d}
    (hl : Measurable l) (hx : Measurable x) :
    Measurable (fun t => featureMap (l t) (x t)) ∧
    Measurable (fun t => env (l t) (x t)) :=
  feature_measurable (l := l) (measurable_refs.mp hl).1 (measurable_refs.mp hl).2 hx

/-- All the reference parameters, the two observation arrays and the
evaluation point may depend on the same underlying random variable. -/
theorem fit_measurable (hk : 1 ≤ k) (η : ℝ)
    {l : X → Fin k → Component d} {a b : X → Fin n → V d} {x : X → V d}
    (hl : Measurable l) (ha : Measurable a) (hb : Measurable b) (hx : Measurable x) :
    Measurable (fun t => fit (l t) hk η (a t) (b t) (x t)) := by
  have batchm (u : X → Fin n → V d) (hu : Measurable u) :
      Measurable (fun t => featureMap (l t) ∘ u t) :=
    Measurable.of_eval fun i => (joint_features hl ((measurable_pi_apply i).comp hu)).1
  have hm := estimate_measurable (coords_pos hk) (project_continuous d hk η).measurable
    η (radius d k) (FitCost.scans (radius d k) η) (FitCost.steps (radius d k) η)
    (batchm a ha) (batchm b hb)
  obtain ⟨hf,he⟩ := joint_features hl hx
  apply he.mul
  unfold score dotProduct
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hm).mul ((measurable_pi_apply i).comp hf)

/-- A single sampler works uniformly for all reference parameters, without
access to the target Gaussian mixture. This uses measurable randomization
of kernels. It gives no operation count for drawing an envelope sample. -/
theorem has_sampler (d n : ℕ) (hk : 1 ≤ k) :
    ∃ a : (Fin k → Component d) → unitInterval → Fin n → V d,
      Measurable (Function.uncurry a) ∧
      ∀ l, MeasurePreserving (a l) volume (Measure.pi fun _ => Taylor.under volume (env l)) :=
  kernel_sample env (joint_features measurable_fst measurable_snd).2
    (fun l => (envelope_valid l _ hk).1) n

def sampler (d n : ℕ) (hk : 1 ≤ k) := Classical.choose (has_sampler d n hk)

theorem sampler_measurable (d n : ℕ) (hk : 1 ≤ k) :
    Measurable (Function.uncurry (sampler d n hk)) :=
  (Classical.choose_spec (has_sampler d n hk)).1

theorem sampler_law (n : ℕ) (hk : 1 ≤ k) (l : Fin k → Component d) :
    MeasurePreserving (sampler d n hk l) volume (Measure.pi fun _ => Taylor.under volume (env l)) :=
  (Classical.choose_spec (has_sampler d n hk)).2 l

/-- The fitting step takes a reference vector, a uniform seed, and a
batch of target observations. -/
def evaluate (hk : 1 ≤ k) (η : ℝ) (l : Fin k → Component d)
    (data : unitInterval × (Fin n → V d)) :=
  fit l hk η (sampler d n hk l data.1) data.2

theorem evaluate_measurable (hk : 1 ≤ k) (η : ℝ) {l : X → Fin k → Component d}
    {u : X → unitInterval × (Fin n → V d)} {x : X → V d}
    (hl : Measurable l) (hu : Measurable u) (hx : Measurable x) :
    Measurable (fun t => evaluate hk η (l t) (u t) (x t)) :=
  fit_measurable hk η hl ((sampler_measurable d n hk).comp (hl.prodMk hu.fst)) hu.snd hx

#print axioms GMM.Learner.fit_measurable
#print axioms GMM.Learner.sampler_law
#print axioms GMM.Learner.evaluate_measurable
end GMM.Learner
end
end PartJointEstimator

section PartMeasOrder
noncomputable section
namespace GMM.Learner
open MeasureTheory GMM.Gaussian

abbrev TagFn (X : Type*) (d : ℕ) := (X → Component d) × ℝ

def evalTags {X : Type*} {d : ℕ} (ps : List (TagFn X d)) (x : X) :
    List (Adaptive.Tagged (Component d)) :=
  ps.map (fun p => (p.1 x,p.2))


/-- The real tags are fixed while the components vary. Thus sorting can
be performed on the functions once, preserving the original tie order. -/
theorem ordered_eval {X : Type*} [MeasurableSpace X] {d : ℕ}
    (ps : List (TagFn X d)) (hm : ∀ p ∈ ps, Measurable p.1) :
    ∃ qs : List (TagFn X d), (∀ p ∈ qs, Measurable p.1) ∧
      ∀ x, Adaptive.ordered (evalTags ps x) = evalTags qs x := by
  refine ⟨Adaptive.ordered ps,?_,?_⟩
  · intro p hp
    exact hm p (List.mem_mergeSort.mp hp)
  · intro x
    unfold Adaptive.ordered evalTags
    symm
    exact List.map_mergeSort (fun _ _ _ _ => rfl)

#print axioms ordered_eval

end GMM.Learner
end
end PartMeasOrder

section PartMeasDist
namespace GMM.Learner
open MeasureTheory GMM.Gaussian GMM.Fit

variable {d : ℕ} {X : Type*} [MeasurableSpace X]

/-- Joint density evaluation under the coefficient sigma algebra. -/
theorem measurable_density_at {p : X → Component d} {y : X → V d}
    (hp : Measurable p) (hy : Measurable y) :
    Measurable (fun x => (p x).density (y x)) := by
  have hc := coefficients_measurable.comp hp
  exact (component_measurable (p := p)
    (fun i r => (measurable_pi_apply r).comp ((measurable_pi_apply i).comp hc.fst))
    hc.snd hy).2

/-- Hellinger distance is measurable in both Gaussian parameters. -/
theorem dist_measurable {p q : X → Component d} (hp : Measurable p) (hq : Measurable q) :
    Measurable (fun x => dist (p x) (q x)) := by
  have f (r : X → Component d) (hr : Measurable r) :
      Measurable (fun z : X × V d => (r z.1).density z.2) :=
    measurable_density_at (hr.comp measurable_fst) measurable_snd
  have h := ((f p hp).sqrt.sub (f q hq).sqrt).pow_const (2 : ℕ)
  simp_rw [Component.dist_eq]
  exact (h.stronglyMeasurable.integral_prod_right (ν := volume)).measurable.sqrt

end GMM.Learner
#print axioms GMM.Learner.dist_measurable
end PartMeasDist

section PartMeasGreedy
noncomputable section
namespace GMM.Learner
open MeasureTheory GMM.Gaussian

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {d : ℕ}

private theorem keep_measurable (p : TagFn X d) (hp : Measurable p.1)
    (qs : List (TagFn X d)) (hq : ∀ q ∈ qs, Measurable q.1) :
    MeasurableSet {x | ∀ q ∈ evalTags qs x, 2*p.2 < dist (p.1 x) q.1} := by
  induction qs with
  | nil => simp [evalTags]
  | cons q qs ih =>
    have he : {x | ∀ a ∈ evalTags (q :: qs) x, 2*p.2 < dist (p.1 x) a.1} =
        {x | 2*p.2 < dist (p.1 x) (q.1 x)} ∩
        {x | ∀ a ∈ evalTags qs x, 2*p.2 < dist (p.1 x) a.1} := by
      ext x
      simp [evalTags]
    rw [he]
    exact (measurableSet_lt measurable_const
      (dist_measurable hp (hq q List.mem_cons_self))).inter
      (ih (fun a ha => hq a (List.mem_cons_of_mem _ ha)))

/-- Greedy pruning preserves measurability of any observation that is
measurable on each fixed list of parameter functions. The observation
may itself depend on the sample. -/
theorem measurable_after_greedy (ps : List (TagFn X d)) (hm : ∀ p ∈ ps, Measurable p.1)
    (F : X → List (Adaptive.Tagged (Component d)) → Y)
    (hF : ∀ qs : List (TagFn X d), (∀ q ∈ qs, Measurable q.1) →
      Measurable (fun x => F x (evalTags qs x))) :
    Measurable (fun x => F x (Adaptive.greedy (evalTags ps x))) := by
  classical
  induction ps generalizing F with
  | nil => simpa only [evalTags,List.map_nil,Adaptive.greedy] using hF [] (by simp)
  | cons p ps ih =>
    have hp := hm p List.mem_cons_self
    let step := fun x (ys : List (Adaptive.Tagged (Component d))) =>
      F x (if ∀ q ∈ ys, 2*p.2 < dist (p.1 x) q.1 then (p.1 x,p.2) :: ys else ys)
    have hs (qs : List (TagFn X d)) (hq : ∀ q ∈ qs, Measurable q.1) :
        Measurable (fun x => step x (evalTags qs x)) := by
      have hpq : ∀ a ∈ p :: qs, Measurable a.1 := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact hp
        exact hq a ha
      simp only [step,apply_ite]
      exact Measurable.ite (keep_measurable p hp qs hq) (hF (p :: qs) hpq) (hF qs hq)
    simpa only [evalTags,List.map_cons,Adaptive.greedy,step] using
      ih (fun q hq => hm q (List.mem_cons_of_mem p hq)) step hs

private theorem measurable_filled (qs : List (TagFn X d)) (hq : ∀ q ∈ qs, Measurable q.1)
    (k : ℕ) :
    Measurable (fun x => (fill ((evalTags qs x).map Prod.fst) : Fin k → Component d)) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i.val < qs.length
  · simpa [fill,evalTags,hi] using hq qs[i.val] (List.getElem_mem hi)
  · simp [fill,evalTags,hi]

/-- The fixed-size reference tuple is measurable, even for an empty input
or a list that triggers the overflow branch. -/
theorem measurable_greedy (ps : List (TagFn X d)) (hm : ∀ p ∈ ps, Measurable p.1) (k : ℕ) :
    Measurable (fun x => let ys := Adaptive.greedy (evalTags ps x)
                         (fill (if ys.length ≤ k then ys.map Prod.fst else []) :
                           Fin k → Component d)) := by
  refine measurable_after_greedy ps hm
    (fun _ ys => (fill (if ys.length ≤ k then ys.map Prod.fst else []) :
      Fin k → Component d)) ?_
  intro qs hq
  by_cases h : qs.length ≤ k
  · simpa [evalTags,h] using measurable_filled qs hq k
  simp [evalTags,h]

#print axioms GMM.Learner.measurable_greedy

end GMM.Learner
end
end PartMeasGreedy

section PartMeasLists
noncomputable section
namespace GMM.Learner
open GMM.Gaussian GMM.Adaptive GMM.Schedule MeasureTheory

variable {X : Type*} [MeasurableSpace X] {d : ℕ}

private def defaultRef (d : ℕ) : Component d := ⟨1,0,by simp⟩

private def shape (τ : ℝ) (lists : X → ℕ → List (Component d)) (x : X)
    (j : Fin (scales τ)) := (lists x j).length

private def taggedShape (τ : ℝ) (b : ℕ → ℝ) (lists : X → ℕ → List (Component d))
    (L : Fin (scales τ) → ℕ) : List (TagFn X d) :=
  (List.range (scales τ)).flatMap (fun j =>
    (List.range (if hj : j < scales τ then L ⟨j,hj⟩ else 0)).map fun i =>
      (fun x => ((lists x j)[i]?).getD (defaultRef d), (b j ^ 5)⁻¹))

private theorem shape_cell {τ : ℝ} {lists : X → ℕ → List (Component d)}
    (hl : ∀ j < scales τ, Measurable (fun x => (lists x j).length))
    (L : Fin (scales τ) → ℕ) : MeasurableSet {x | shape τ lists x = L} := by
  have eq : {x | shape τ lists x = L} =
      ⋂ j : Fin (scales τ), {x | (lists x j).length = L j} := by
    ext x
    simp [funext_iff,shape]
  rw [eq]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun (hl i i.isLt) measurable_const

private theorem tags_meas {τ : ℝ} {lists : X → ℕ → List (Component d)}
    (b : ℕ → ℝ) (hv : ∀ j < scales τ, ∀ i : ℕ,
      Measurable (fun x => ((lists x j)[i]?).getD (defaultRef d)))
    (L : Fin (scales τ) → ℕ) :
    ∀ p ∈ taggedShape τ b lists L, Measurable p.1 := by
  intro p hp
  obtain ⟨j,hj,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  exact hv j (List.mem_range.mp hj) i

omit [MeasurableSpace X] in
private theorem tags_pool (τ : ℝ) (b : ℕ → ℝ) (lists : X → ℕ → List (Component d))
    {x : X} {L : Fin (scales τ) → ℕ} (he : shape τ lists x = L) :
    pool τ b (lists x) = evalTags (taggedShape τ b lists L) x := by
  subst L
  unfold pool evalTags taggedShape
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro j hj
  have hj' := List.mem_range.mp hj
  simp only [dite_eq_left hj', shape]
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    have h : i < (lists x j).length := by simpa using hi
    simp [List.getElem?_eq_getElem h]

/-- Countably many possible vectors of list lengths suffice. On one such
cell the pool has fixed positions, fixed tags and measurable references.
This includes the empty and overflow cases of the pruning rule. -/
theorem measurable_chosen (k B : ℕ) (τ : ℝ) (lists : X → ℕ → List (Component d))
    (hl : ∀ j < scales τ, Measurable (fun x => (lists x j).length))
    (hv : ∀ j < scales τ, ∀ i : ℕ,
      Measurable (fun x => ((lists x j)[i]?).getD (⟨1,0,by simp⟩ : Component d))) :
    Measurable (fun x => (chosen B τ (lists x) : Fin k → Component d)) := by
  classical
  let b := precision B (10000*k)
  have H (L : Fin (scales τ) → ℕ) : ∃ g : X → Fin k → Component d,
      Measurable g ∧ ∀ x, shape τ lists x = L → chosen B τ (lists x) = g x := by
    obtain ⟨qs,hq,he⟩ := ordered_eval (taggedShape τ b lists L) (tags_meas b hv L)
    refine ⟨_,measurable_greedy qs hq k,?_⟩
    intro x hx
    unfold chosen Adaptive.run
    rw [tags_pool τ b lists hx,he]
  choose g hg he using H
  intro s hs
  have heq : (fun x => (chosen B τ (lists x) : Fin k → Component d)) ⁻¹' s =
      ⋃ L, {x | shape τ lists x = L} ∩ g L ⁻¹' s := by
    ext x
    constructor
    · intro hx
      refine Set.mem_iUnion.mpr ⟨shape τ lists x,rfl,?_⟩
      change g (shape τ lists x) x ∈ s
      rw [← he _ _ rfl]
      exact hx
    · intro hx
      obtain ⟨L,hl,hg⟩ := Set.mem_iUnion.mp hx
      change chosen B τ (lists x) ∈ s
      rw [he L x hl]
      exact hg
  rw [heq]
  exact MeasurableSet.iUnion fun L => (shape_cell hl L).inter ((hg L) hs)

#print axioms GMM.Learner.measurable_chosen
end GMM.Learner
end
end PartMeasLists

section PartOutputLaw
noncomputable section
namespace GMM.Learner
open MeasureTheory Finset GMM.Fit GMM.Blocks GMM.Pipeline GMM.Dimension
open GMM.Gaussian GMM.Gaussian.Component GMM.Adaptive
open GMM.Taylor (basis ratio under)
open GMM.Composition (mix)
variable {d k B n : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]

def fitRatio (l : Fin k → Component d) (hk : 1 ≤ k) (η : ℝ) (a b : Fin n → V d) :=
  let R := radius d k
  let Z := featureMap l
  score Z (estimate (coords_pos (d := d) hk) (project d hk η) η R
    (FitCost.scans R η) (FitCost.steps R η) (Z ∘ a) (Z ∘ b))

theorem ratio_normalized (l : Fin k → Component d) (hk : 1 ≤ k) {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1) (a b : Fin n → V d) (hn : 0 < n) :
    Density (under volume (env l)) (fitRatio l hk η a b) := by
  let ρ := fun j => ratio (env l) (l j).density
  let W := fun j => (l j).whitening
  let T : Trial (V d) (Component d) Unit k n n (coordinates d k) :=
    { base := under volume (env l)
      p := ρ
      H := fun _ => []
      Z := featureMap l
      K := region (enum d k)
      z := fun _ => featureMap l ∘ a
      z' := fun _ => featureMap l ∘ b
      output := fun _ => 0
      R := radius d k }
  obtain ⟨_,hme,hpos⟩ := envelope_valid l (10000*k) hk
  have hρ (j) : Measurable (ρ j) := Taylor.ratio_measurable hme (l j).measurable
  have hw (j) : Hermite.Whitens T.base (ρ j) (W j) :=
    Taylor.ratio_whitens hme hpos (l j).measurable (l j).whitens
  have hnn (j) (x) : 0 ≤ ρ j x :=
    div_nonneg ((l j).isDensity.nonnegative x) (hpos x).le
  have sys : System T (enum d k) ρ (basis W (10000*k)) (radius d k) :=
    Hermite.system T (enum d k) ρ (Hermite.index d (2*(10000*k)-1)) W
      (Hermite.index_injective _ _) hw hρ hnn rfl rfl rfl (Taylor.normalized_sampling hpos)
  obtain ⟨hR,_,hr⟩ := radii d hk
  have hp := project_spec d hk η
  have hz (i : Fin n) :
      ‖(WithLp.toLp 2 ((featureMap l ∘ a) i) : Optimize.H (coordinates d k))‖ ≤ radius d k :=
    sys.bound (by linarith) (a i)
  have hfit := estimate_correct (coords_pos (d := d) hk) (region_convex (enum d k))
    (region_unit (enum d k)) hp hη (hη'.trans hR) hr (FitCost.scans_sufficient hR hη)
    (FitCost.steps_sufficient _ _) hn hz (featureMap l ∘ b)
  exact sys.density hfit.1

/-- Normalization is deterministic. No sampling or concentration condition
is needed on either input array. -/
theorem fit_density (l : Fin k → Component d) (hk : 1 ≤ k) {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1) (a b : Fin n → V d) (hn : 0 < n) :
    Density volume (fit l hk η a b) := by
  obtain ⟨_,hme,hpos⟩ := envelope_valid l (10000*k) hk
  exact Taylor.from_ratio hme hpos (ratio_normalized l hk hη hη' a b hn)

def returned (hk : 1 ≤ k) (B : ℕ) (τ η : ℝ) (lists : Ω → ℕ → List (Component d))
    (a b : Ω → Ξ → Fin n → V d) (p : Ω × Ξ) :=
  fit (chosen B τ (lists p.1)) hk η (a p.1 p.2) (b p.1 p.2)

omit [MeasurableSpace Ξ] [MeasurableSpace Ω] in
theorem event_eq (g : Fin k → Component d) (w : Fin k → ℝ) (hk : 1 ≤ k)
    (B : ℕ) (τ : ℝ) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (lists : Ω → ℕ → List (Component d)) (a b : Ω → Ξ → Fin n → V d) (hn : 0 < n) (ε : ℝ) :
    success (fun ω => trial g B τ (lists ω) (a ω) (b ω)) w (coords_pos hk)
      (fun _ => project d hk η) η (radius d k) ε =
    {p | tv volume (mix w (fun i => (g i).density)) (returned hk B τ η lists a b p) ≤ ε} := by
  ext p
  let l : Fin k → Component d := chosen B τ (lists p.1)
  let q := fitRatio l hk η (a p.1 p.2) (b p.1 p.2)
  obtain ⟨_,hme,hpos⟩ := envelope_valid l (10000*k) hk
  change Density (under volume (env l)) q ∧
      tv (under volume (env l)) (mix w (fun i => ratio (env l) (g i).density)) q ≤ ε ↔ _
  rw [and_iff_right (ratio_normalized l hk hη hη' _ _ hn),
    Taylor.mix_ratio (env l) w (fun i => (g i).density),Taylor.tv_under (b := env l) hme hpos]
  rfl

theorem measurable_loss (g : Fin k → Component d) (w : Fin k → ℝ)
    (q : Ω → V d → ℝ) (hq : Measurable (Function.uncurry q)) :
    Measurable (fun t => tv volume (mix w (fun i => (g i).density)) (q t)) := by
  have hm : Measurable (mix w (fun i => (g i).density)) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (g i).measurable
  have hf : Measurable (fun z : Ω × V d => |mix w (fun i => (g i).density) z.2 - q z.1 z.2|) :=
    continuous_abs.measurable.comp ((hm.comp measurable_snd).sub hq)
  exact (hf.stronglyMeasurable.integral_prod_right (ν := volume)).measurable.div_const _

#print axioms GMM.Learner.fit_density
#print axioms GMM.Learner.measurable_loss
end GMM.Learner
end
end PartOutputLaw

section PartPairBatch
noncomputable section
namespace GMM.Pilot
open MeasureTheory Finset
variable {A B X : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]
  {μ : Measure A} {ν : Measure B} {ρ : Measure X}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

/-- Pairing two independent batches coordinatewise produces a batch
of independent pairs. Each draw is then transformed by the same sampler. -/
theorem paired {f : A × B → X} (hf : MeasurePreserving f (μ.prod ν) ρ) (N : ℕ) :
    MeasurePreserving (fun x i => f (x.1 i,x.2 i))
      ((batch N μ).prod (batch N ν)) (batch N ρ) := by
  classical
  let F := fun x : (Fin N → A) × (Fin N → B) => fun i => f (x.1 i,x.2 i)
  have hm : Measurable F := Measurable.of_eval fun i =>
    hf.measurable.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  refine ⟨hm,?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  let S := F ⁻¹' Set.pi Set.univ s
  have hS : MeasurableSet S := hm (MeasurableSet.univ_pi hs)
  let g := fun i => (f ⁻¹' s i).indicator (1 : A × B → ℝ)
  have hg (i) : Integrable (g i) (μ.prod ν) :=
    (integrable_const (1:ℝ)).indicator (hf.measurable (hs i))
  have hg' (i) : (∫ a, ∫ b, g i (a,b) ∂ν ∂μ) = (ρ (s i)).toReal := by
    rw [← integral_prod _ (hg i)]
    unfold g
    rw [integral_indicator_one (hf.measurable (hs i)), Measure.real_def,
      hf.measure_preimage (hs i).nullMeasurableSet]
  have he (x : (Fin N → A) × (Fin N → B)) :
      S.indicator (1 : (Fin N → A) × (Fin N → B) → ℝ) x = ∏ i, g i (x.1 i,x.2 i) := by
    simp [Set.indicator_apply,S,F,g,Fintype.prod_ite_zero]

  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  change ((batch N μ).prod (batch N ν)) S = ∏ i, ρ (s i)
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),
    ← ENNReal.ofReal_toReal (ENNReal.prod_ne_top (s := univ)
      (f := fun i => ρ (s i)) (fun _ _ => measure_ne_top _ _)),ENNReal.toReal_prod]
  congr 1
  have hi : Integrable (S.indicator (1 : (Fin N → A) × (Fin N → B) → ℝ))
      ((batch N μ).prod (batch N ν)) := (integrable_const (1:ℝ)).indicator hS
  rw [← Measure.real_def,← integral_indicator_one hS,integral_prod _ hi]
  have inner (a : Fin N → A) :
      (∫ b, S.indicator (1 : (Fin N → A) × (Fin N → B) → ℝ) (a,b) ∂batch N ν) =
        ∏ i, ∫ b, g i (a i,b) ∂ν := by
    simp only [he,batch]
    exact integral_fintype_prod_eq_prod (E := fun _ : Fin N => B) (μ := fun _ => ν)
      (fun i b => g i (a i,b))
  simp only [inner]
  unfold batch
  exact (integral_fintype_prod_eq_prod (E := fun _ : Fin N => A) (μ := fun _ => μ)
    (fun i a => ∫ b, g i (a,b) ∂ν)).trans (prod_congr rfl (fun i _ => hg' i))

#print axioms GMM.Pilot.paired
end GMM.Pilot
end
end PartPairBatch

section PartPilotLaw
noncomputable section
namespace GMM.Gaussian.Component
open MeasureTheory ProbabilityTheory GMM.Fit GMM.Optimize GMM.Pilot Matrix Finset
variable {d k : ℕ}

theorem factor_exists (g : Component d) :
    ∃ (m : V d) (L : Mat d) (hl : L.det ≠ 0), g = ofFactor m L hl := by
  rcases g with ⟨A,b,ha⟩
  have h : IsUnit A.det := isUnit_iff_ne_zero.mpr ha
  have hl : A⁻¹.det ≠ 0 := by
    rw [det_nonsing_inv,Ring.inverse_eq_inv]
    exact inv_ne_zero ha
  refine ⟨-(A⁻¹ *ᵥ b),A⁻¹,hl,?_⟩
  unfold ofFactor
  simp only [Matrix.nonsing_inv_nonsing_inv A h, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv A h,one_mulVec,neg_neg]

theorem location_law (m : V d) (L : Mat d) (hl : L.det ≠ 0) :
    Measure.map (fun z : H d => location m L z.ofLp) (stdGaussian (H d)) =
      law (ofFactor m L hl).density := by
  have h₁ := (PiLp.volume_preserving_toLp (Fin d)).measurable
  have h₂ : Measurable (location m L) := coords_measurable L m
  have h₃ := (PiLp.volume_preserving_ofLp (Fin d)).measurable
  rw [law_ofFactor,standard_law,Hermite.standard,← map_pi_eq_stdGaussian,
    Measure.map_map (show Measurable (fun z : H d => location m L z.ofLp) from h₂.comp h₃) h₁]
  rfl

theorem draw_law (p : Measure (Fin k)) [IsProbabilityMeasure p]
    (g : Fin k → Component d) (w : Fin k → ℝ) (hw : ∀ i, p.real {i} = w i)
    (m : Fin k → V d) (L : Fin k → Mat d) (hL : ∀ i, (L i).det ≠ 0)
    (hg : ∀ i, g i = ofFactor (m i) (L i) (hL i)) :
    MeasurePreserving (fun t : Fin k × H d => location (m t.1) (L t.1) t.2.ofLp)
      (p.prod (stdGaussian (H d))) (mixtureLaw g w) := by
  let f (i : Fin k) (z : H d) := location (m i) (L i) z.ofLp
  have hm (i) : Measurable (f i) :=
    (coords_measurable (L i) (m i)).comp (PiLp.volume_preserving_ofLp (Fin d)).measurable
  have hF : Measurable (fun t : Fin k × H d => f t.1 t.2) :=
    measurable_from_prod_countable_right hm
  have hn (i : Fin k) : 0 ≤ w i := by rw [← hw]; exact measureReal_nonneg
  have hl (i) : Measure.map (f i) (stdGaussian (H d)) = law (g i).density := by
    rw [hg i]
    exact location_law _ _ _
  refine ⟨hF,?_⟩
  change Measure.map (fun t : Fin k × H d => f t.1 t.2) _ = _
  ext S hs
  rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs), lintegral_fintype,
    mixtureLaw,Taylor.under, withDensity_apply _ hs]
  unfold Composition.mix
  have hsum (x : V d) := ENNReal.ofReal_sum_of_nonneg (s := univ)
    (fun i _ => mul_nonneg (hn i) ((g i).isDensity.nonnegative x))
  simp_rw [hsum]
  rw [lintegral_finsetSum _ (fun i _ =>
    (show Measurable (fun x => w i * (g i).density x) from measurable_const.mul
      (g i).measurable).ennreal_ofReal)]
  refine sum_congr rfl ?_
  intro i _
  have he : (stdGaussian (H d)) ((f i) ⁻¹' S) = (law (g i).density) S := by
    rw [← hl,Measure.map_apply (hm i) hs]
  simp_rw [ENNReal.ofReal_mul (hn i)]
  rw [lintegral_const_mul _ (g i).measurable.ennreal_ofReal, ← withDensity_apply _ hs,
    ← hw,Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [mul_comm]
  exact congrArg (fun t => p {i} * t) he

theorem pilot_law_ofFactor (p : Measure (Fin k)) [IsProbabilityMeasure p]
    (g : Fin k → Component d) (w : Fin k → ℝ) (hw : ∀ i, p.real {i} = w i)
    (m : Fin k → V d) (L : Fin k → Mat d) (hL : ∀ i, (L i).det ≠ 0)
    (hg : ∀ i, g i = ofFactor (m i) (L i) (hL i)) (N : ℕ) :
    MeasurePreserving (fun t => observation t.1 t.2 m L)
      ((batch N p).prod (batch N (stdGaussian (H d)))) (batch N (mixtureLaw g w)) := by
  have hn (i : Fin k) : 0 ≤ w i := by rw [← hw]; exact measureReal_nonneg
  have hs : ∑ i, w i = 1 := by
    simp_rw [← hw]
    rw [sum_measureReal_singleton,coe_univ,probReal_univ]
  have : IsProbabilityMeasure (mixtureLaw g w) := mixtureLaw_probability g w hn hs
  exact paired (draw_law p g w hw m L hL hg) N

theorem pilot_law (p : Measure (Fin k)) [IsProbabilityMeasure p]
    (g : Fin k → Component d) (w : Fin k → ℝ) (hw : ∀ i, p.real {i} = w i) :
    ∃ (m : Fin k → V d) (L : Fin k → Mat d) (hL : ∀ i, (L i).det ≠ 0),
      (∀ i, g i = ofFactor (m i) (L i) (hL i)) ∧ ∀ N : ℕ,
      MeasurePreserving (fun t => observation t.1 t.2 m L)
        ((batch N p).prod (batch N (stdGaussian (H d)))) (batch N (mixtureLaw g w)) := by
  choose m L hL hg using fun i => factor_exists (g i)
  exact ⟨m,L,hL,hg,pilot_law_ofFactor p g w hw m L hL hg⟩

#print axioms draw_law
#print axioms pilot_law_ofFactor
#print axioms pilot_law

end GMM.Gaussian.Component
end
end PartPilotLaw

section PartConditionalNode
/-! Fresh samples at adaptive nodes. The two histories may differ. In
particular the history passed to reconstruction can include the pilot,
the shared batch and the choices at every preceding node. -/
noncomputable section
namespace GMM.TreeEvent
open MeasureTheory ProbabilityTheory GMM.Direction GMM.Bisection
open scoped ENNReal
open GMM.Gaussian GMM.Gaussian.Component
variable {Ω W : Type*} [MeasurableSpace Ω] [PseudoMetricSpace W]
  {d k n : ℕ} {B w : ℝ} {μ : Measure Ω}

/-- The history and fresh randomness have a product law. A measurable
failure set on the product covers the actual stage failure, and each
point satisfying the fixed-history success condition avoids this set. -/
def Stage {A S : Type*} [MeasurableSpace S] (μ : Measure Ω) (ν : Measure S)
    (bad : Set Ω) (ok : A → S → Prop) : Prop :=
  ∃ (H : Type) (_ : MeasurableSpace H) (π : Measure H) (choose : H → A)
      (draw : Ω → H × S) (F : Set (H × S)),
    IsProbabilityMeasure π ∧ MeasurePreserving draw μ (π.prod ν) ∧ MeasurableSet F ∧
    bad ⊆ draw ⁻¹' F ∧ ∀ h x, ok (choose h) x → (h,x) ∉ F

theorem Stage.bound [IsProbabilityMeasure μ] {A S : Type*} [MeasurableSpace S]
    {ν : Measure S} [IsProbabilityMeasure ν] {bad : Set Ω} {ok : A → S → Prop}
    (h : Stage μ ν bad ok) {δ : ℝ} (hd : 0 ≤ δ)
    (hfix : ∀ a, ∃ E : Set S, ν.real E ≤ δ ∧ ∀ x ∉ E, ok a x) :
    μ.real bad ≤ δ := by
  obtain ⟨H,hH,π,choose,draw,F,hπ,hdraw,hF,hsub,hgood⟩ := h
  have hsec (u : H) : ν (Prod.mk u ⁻¹' F) ≤ ENNReal.ofReal δ := by
    obtain ⟨E,hE,he⟩ := hfix (choose u)
    have hh : Prod.mk u ⁻¹' F ⊆ E := by
      intro x hx
      by_contra hn
      exact hgood u x (he x hn) hx
    have h' := ENNReal.ofReal_le_ofReal hE
    rw [Measure.real,ENNReal.ofReal_toReal (measure_ne_top ν _)] at h'
    exact (measure_mono hh).trans h'
  have hle : π.prod ν F ≤ ENNReal.ofReal δ := by
    rw [Measure.prod_apply hF]
    exact (lintegral_mono hsec).trans_eq (by rw [lintegral_const,measure_univ,mul_one])
  apply (measureReal_mono hsub).trans
  rw [Measure.real,hdraw.measure_preimage hF.nullMeasurableSet]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hd)

abbrev PilotDraw (k d : ℕ) (B w : ℝ) :=
  (Fin (TreeCost.pilots B w) → Fin k) × (Fin (TreeCost.pilots B w) → Optimize.H d)

def PilotOK (p : Measure (Fin k)) (m : Fin k → VC.Point d) (L : Fin k → Fit.Mat d)
    (B w : ℝ) (R : {R : Set (VC.Point d) // IsClosed R}) (t : PilotDraw k d B w) : Prop :=
  (∀ i, w ≤ p.real {i} → Pilot.central (m i) (L i) B ⊆ R.val →
    ∀ n : ℕ, ∀ x : Fin n → VC.Point d,
      Set.range x = R.val ∩ Set.range (Pilot.observation t.1 t.2 m L) → Pilot.Good (m i) (L i) x) ∧
  Pilot.InBodies t.1 t.2 m L R.val B w

def PilotStage (μ : Measure Ω) (g : Fin k → Component d) (weights : Fin k → ℝ) (B w : ℝ) (bad : Set Ω) : Prop :=
  ∃ (p : Measure (Fin k)) (m : Fin k → VC.Point d) (L : Fin k → Fit.Mat d),
    IsProbabilityMeasure p ∧ (∀ i, p.real {i} = weights i) ∧
    ∃ hL : ∀ i, (L i).det ≠ 0, (∀ i, g i = ofFactor (m i) (L i) (hL i)) ∧
    Stage μ ((Pilot.batch (TreeCost.pilots B w) p).prod
      (Pilot.batch (TreeCost.pilots B w) (stdGaussian (Optimize.H d)))) bad (PilotOK p m L B w)

/-- Each latent pilot stage yields a batch of observations with the fixed
target law. Observed samples are projections of the same product draw
that is used in the pilot event bound. -/
theorem PilotStage.observations {g : Fin k → Component d} {weights : Fin k → ℝ}
    {bad : Set Ω} (h : PilotStage μ g weights B w bad) :
    ∃ z : Ω → Fin (TreeCost.pilots B w) → VC.Point d,
      MeasurePreserving z μ (Pilot.batch (TreeCost.pilots B w) (mixtureLaw g weights)) := by
  obtain ⟨p,m,L,hp,hw,hL,hg,H,_,π,_,draw,_,hπ,hd,_,_,_⟩ := h
  let N := TreeCost.pilots B w
  have hh := pilot_law_ofFactor p g weights hw m L hL hg N
  exact ⟨_,hh.comp (measurePreserving_snd.comp hd)⟩

theorem PilotStage.bound [IsProbabilityMeasure μ] {g : Fin k → Component d}
    {weights : Fin k → ℝ} {bad : Set Ω} (h : PilotStage μ g weights B w bad)
    (hB : 20001 ≤ B) (hw : 0 < w) (hu : w ≤ 1)
    (hd : 1 ≤ d) (hdb : (d:ℝ) ≤ B) (hk : (k:ℝ) ≤ B) : μ.real bad ≤ 15*w^3/B^14 := by
  obtain ⟨p,m,L,hp,_,hL,_,hstage⟩ := h
  apply hstage.bound (by positivity)
  intro R
  obtain ⟨E,_,he,ho⟩ := Pilot.pilot_concentration p m L hL R.property hB hw hu hd hdb hk
  exact ⟨E,he,ho⟩

/-- The model passed to reconstruction at a fixed history. -/
structure WindowState (law : Measure (VC.Point d)) (k : ℕ) (B : ℝ) where
  T : VC.Coordinates d
  m : Fin k → VC.Point d
  V : Fin k → Lift.Mat (Fin d)
  u : Fin k → ℝ
  model : VC.WindowModel law T B m V u

def ListOK (law : Measure (VC.Point d)) (k n : ℕ) (B w : ℝ)
    (O : (ℕ → ℝ) → Box (Axes k) → Bool) (a : WindowState law k B)
    (g : Fin (VC.repetitions w) → VC.Point d) : Prop :=
  ∃ good : Finset (Fin (VC.repetitions w)), VC.repetitions w < 2*good.card ∧
    ∀ i ∈ good, ∀ z : Fin n → VC.Point d, VC.Accurate k law B w z →
      (bisectList k B w (g i) (VC.observed a.T B z) O).card ≤ 10*k*d^2 ∧
      Represents a.m a.V a.u B w (bisectList k B w (g i) (VC.observed a.T B z) O)

def ListStage (μ : Measure Ω) (law : Measure (VC.Point d)) (k n : ℕ) (B w : ℝ)
    (bad : Set Ω) : Prop :=
  ∃ (ρ : Measure (VC.Point d)) (O : (ℕ → ℝ) → Box (Axes k) → Bool), ρ.IsAddHaarMeasure ∧
    (∀ M, Bisection.Valid (problem k d B w M) (O M)) ∧
    Stage μ (Measure.pi fun _ : Fin (VC.repetitions w) => uniformCube ρ) bad
      (ListOK law k n B w O)

theorem ListStage.bound [IsProbabilityMeasure μ] {law : Measure (VC.Point d)} {bad : Set Ω}
    (h : ListStage μ law k n B w bad)
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hb : 20001 ≤ B) (hdb : (d:ℝ) ≤ B)
    (hkb : 2000000*(k:ℝ) ≤ B) (ht : 0 < w) (ht' : w ≤ 1) : μ.real bad ≤ w^3/B^15 := by
  obtain ⟨ρ,O,hρ,hO,hstage⟩ := h
  have : NeZero d := ⟨by omega⟩
  have _ := probability_cube ρ
  have hb0 : 0 < B := by linarith
  apply hstage.bound (by positivity)
  intro a
  obtain ⟨E,_,he,ho⟩ := VC.boosted_oracle_list (n := n) ρ hO a.model
    (by linarith) hk hd hdb hkb ht ht'
  exact ⟨E,he,ho⟩

/-- Local obligations stated in terms of fresh product draws. Each pilot
has a closed region determined by its history. Each list has a windowed
model determined by its possibly longer history. The final implication
expresses the deterministic correctness of the search on successful runs. -/
def FreshNodeTrials (μ : Measure Ω) (law : Measure (VC.Point d))
    (u : Ω → Call W (Component d) k) (g : Fin k → Component d) (w : Fin k → ℝ) (b t : ℝ) (n : ℕ) : Prop :=
  ∃ (z : Ω → Fin n → VC.Point d) (P L : ℕ → Set Ω),
    MeasurePreserving z μ (Measure.pi fun _ => law) ∧
    (∀ i < TreeCost.nodes b t d k,
      PilotStage μ g w b t (P i) ∧ ListStage μ law k n b t (L i)) ∧
    (∀ ω, VC.Accurate k law b t (z ω) →
      (∀ i < TreeCost.nodes b t d k, ω ∉ P i ∧ ω ∉ L i) →
      TreeEvent.Valid (u ω) g w d b t)

theorem FreshNodeTrials.nodeTrials [IsProbabilityMeasure μ] {law : Measure (VC.Point d)}
    {u : Ω → Call W (Component d) k} {g : Fin k → Component d} {w : Fin k → ℝ} {b t : ℝ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hb : 20001 ≤ b) (hdb : (d:ℝ) ≤ b)
    (hkb : 2000000*(k:ℝ) ≤ b) (ht : 0 < t) (ht' : t ≤ 1)
    (h : FreshNodeTrials μ law u g w b t n) : NodeTrials μ law u g w b t n := by
  obtain ⟨z,P,L,hz,hst,hgood⟩ := h
  refine ⟨z,fun i => P i ∪ L i,hz,?_,?_⟩
  · intro i hi
    obtain ⟨hp,hl⟩ := hst i hi
    have hk' : (k:ℝ) ≤ b := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (measureReal_union_le _ _).trans (add_le_add
      (hp.bound hb ht ht' hd hdb hk') (hl.bound hd hk hb hdb hkb ht ht'))
  · intro ω ha hg
    exact hgood ω ha fun i hi => ⟨fun h => hg i hi (Or.inl h),fun h => hg i hi (Or.inr h)⟩

end GMM.TreeEvent
end
#print axioms GMM.TreeEvent.FreshNodeTrials.nodeTrials

#print axioms GMM.TreeEvent.PilotStage.observations
end PartConditionalNode

section PartFreshTree
noncomputable section
namespace GMM.Learner
open MeasureTheory Finset GMM.Fit GMM.Pipeline GMM.Dimension
open GMM.Gaussian GMM.Gaussian.Component GMM.Adaptive GMM.Schedule
open GMM.Taylor (under)
open GMM.Composition (mix)
variable {k d n B s D : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Fixed Gaussian target with common batches and fresh local draws.
This reduces the probabilistic inputs to product sample laws and the
deterministic local-to-tree implication, with the measurability and work
hypotheses stated separately. -/
theorem fresh_tree {W : Type*} [PseudoMetricSpace W]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (g : Fin k → Component d) (w : Fin k → ℝ)
    (U : Ω → ℕ → TreeEvent.Call W (Component d) k)
    (lists : Ω → ℕ → List (Component d))
    (a b : Ω → Ξ → Fin n → V d)
    (pilots : Ω → ℕ → ℕ) (op : Ω → ℕ → ℝ) (pairs fitWork : Ω → ℝ)
    {ε η τ : ℝ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hb : 2000000*d*k ≤ B) (hD : D+2+1 ≤ B)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hη : η = ε/(12*coordinates d k)) (hτ : τ = η/(2*k))
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hb₀ : (10:ℝ)^12 ≤ B)
    (hn : n = FitCost.samples (10^11) (radius d k) η (coordinates d k))
    (hlist : ∀ ω, ∀ j < scales τ, lists ω j =
      TreeEvent.output (U ω j) d (precision B (10000*k) j) (threshold τ j))
    (hnodes : ∀ j < scales τ,
      TreeEvent.FreshNodeTrials μ (mixtureLaw g w) (fun ω => U ω j) g w (precision B (10000*k) j)
        (threshold τ j) (batch B τ k j))
    (hcalls : ∀ ω, ∀ j < scales τ,
      let t := precision B (10000*k) j
      let u := threshold τ j
      let N := (TreeCost.nodes t u d k : ℝ)
      (pilots ω j:ℝ) ≤ N * TreeCost.pilots t u ∧
      op ω j ≤ N * TreeCost.nodeWork B t u k (batch B τ k j) s D)
    (hpr : ∀ ω, pairs ω ≤ (B:ℝ)^((s+400000)*k) *
      ((pool τ (precision B (10000*k)) (lists ω)).length : ℝ)^2)
    (ht₂ : ∀ ω, fitWork ω ≤ FitCost.work ((B:ℝ)^k) (10^11) (radius d k) η (coordinates d k) s)
    (ha : ∀ ω, MeasurePreserving (a ω) ν (Measure.pi fun _ =>
      under volume (env (chosen (k := k) B τ (lists ω)))))
    (hb' : ∀ ω, MeasurePreserving (b ω) ν (Measure.pi fun _ => mixtureLaw g w))
    (hjoint : Measurable (Function.uncurry (returned hk B τ η lists a b))) :
    (∀ p, Density volume (returned hk B τ η lists a b p)) ∧
    (9/10 ≤ (μ.prod ν).real {p |
      let q := fit (chosen B τ (lists p.1)) hk η (a p.1 p.2) (b p.1 p.2)
      Density volume q ∧ tv volume (mix w (fun i => (g i).density)) q ≤ ε}) ∧
    ∀ ω, (run k τ (precision B (10000*k)) (lists ω)).length ≤ k ∧
      (∑ j ∈ range (scales τ), ((batch B τ k j : ℝ) + pilots ω j)) + 2 * (n:ℝ) ≤
        (B:ℝ)^(k*(s+400000+(D+2)+7003+80007)) * (1/ε)^2 ∧
      ((∑ j ∈ range (scales τ), op ω j) + pairs ω) + fitWork ω ≤
        (B:ℝ)^(k*(s+400000+(D+2)+7003+120010)) * (1/ε)^2 * Real.log (2/ε) := by
  have hdk : 1 ≤ d*k := Nat.mul_pos hd hk
  rw [Nat.mul_assoc] at hb
  have hB : (20001:ℝ) ≤ B := by linarith
  have hdB : (d:ℝ) ≤ B := by
    have := Nat.le_mul_of_pos_right d hk
    exact_mod_cast (show d ≤ B by omega)
  have hkB : 2000000*(k:ℝ) ≤ B := by
    have := Nat.le_mul_of_pos_left k hd
    exact_mod_cast (show 2000000*k ≤ B by omega)
  have hcp : (1:ℝ) ≤ coordinates d k := by exact_mod_cast coords_pos (d := d) hk
  have ht : 0 < τ := by rw [hτ,hη]; positivity
  have hL : 0 < 10000*(k:ℝ) := by positivity
  have hηp : 0 < η := by rw [hη]; positivity
  have hηu : η ≤ 1 := by rw [hη,div_le_iff₀ (by linarith)]; linarith
  have hr := (radii d hk).1
  have hn₀ : 0 < n := by
    have h : 0 < (n:ℝ) := by
      rw [hn]
      exact lt_of_lt_of_le (by positivity) (FitCost.samples_sufficient _ _ _ _)
    exact_mod_cast h
  have hmeas : MeasurableSet (success (fun ω => trial g B τ (lists ω) (a ω) (b ω))
      w (coords_pos hk) (fun _ => project d hk η) η (radius d k) ε) := by
    rw [event_eq g w hk B τ hηp hηu lists a b hn₀ ε]
    exact measurableSet_le (measurable_loss g w _ hjoint) measurable_const
  refine ⟨fun p => fit_density _ hk hηp hηu _ _ hn₀,?_⟩
  refine gaussian_tree (s := s) (D := D) μ ν g w U lists a b pilots op pairs fitWork
    hd hk (by rw [Nat.mul_assoc]; omega) hD he he' hη hτ hw hsum hb₀ hn hlist ?_
    hcalls hpr ht₂ ha hb' hmeas
  intro j hj
  have hl : (B:ℝ) ≤ precision B (10000*k) j :=
    (target_ge (by linarith : (0:ℝ) < B) hL j).trans
      (target_dyadic (by linarith : (1:ℝ) ≤ B) hL j).1
  have hpos : 0 < threshold τ j := by unfold threshold; positivity
  have htop : threshold τ j ≤ 1 := (mem_scales ht).mp hj
  have := mixtureLaw_probability g w hw hsum
  exact TreeEvent.FreshNodeTrials.nodeTrials hd hk (hB.trans hl) (hdB.trans hl)
    (hkB.trans hl) hpos htop (hnodes j hj)

#print axioms GMM.Learner.fresh_tree
end GMM.Learner
end
end PartFreshTree

section PartMeasurableTree
noncomputable section
namespace GMM.Learner
open MeasureTheory Finset GMM.Fit GMM.Pipeline GMM.Dimension
open GMM.Gaussian GMM.Gaussian.Component GMM.Adaptive GMM.Schedule
open GMM.Composition (mix)
open scoped unitInterval
variable {k d n B s D : ℕ} {Ω W : Type*} [MeasurableSpace Ω] [PseudoMetricSpace W]

def treeLists (B : ℕ) (τ : ℝ) (U : Ω → ℕ → TreeEvent.Call W (Component d) k)
    (ω : Ω) (j : ℕ) : List (Component d) :=
  TreeEvent.output (U ω j) d (precision B (10000*k) j) (threshold τ j)

def pilotBudget (d k B : ℕ) (τ : ℝ) (j : ℕ) :=
  let t := precision B (10000*k) j
  let u := threshold τ j
  TreeCost.nodes t u d k * TreeCost.pilots t u

def fitLaw (n : ℕ) (g : Fin k → Component d) (w : Fin k → ℝ) :=
  (volume : Measure unitInterval).prod
    (Measure.pi fun _ : Fin n => mixtureLaw g w)

def fromLists (hk : 1 ≤ k) (B : ℕ) (τ η : ℝ) (lists : Ω → ℕ → List (Component d))
    (p : Ω × unitInterval × (Fin n → V d)) :=
  evaluate hk η (chosen B τ (lists p.1)) p.2

/-- The fitting observations are the actual independent target batch
and a single independent uniform seed. Only the first stage must supply
randomized search data. Measurability of its per-scale output lengths
and entries suffices. The work estimates are explicit premises. -/
theorem measurable_tree (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Fin k → Component d) (w : Fin k → ℝ)
    (U : Ω → ℕ → TreeEvent.Call W (Component d) k)
    (op : Ω → ℕ → ℝ) (pairs fitWork : Ω → ℝ)
    {ε η τ : ℝ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hb : 2000000*d*k ≤ B) (hD : D+2+1 ≤ B)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hη : η = ε/(12*coordinates d k)) (hτ : τ = η/(2*k))
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hb₀ : (10:ℝ)^12 ≤ B)
    (hn : n = FitCost.samples (10^11) (radius d k) η (coordinates d k))
    (hl : ∀ j < scales τ, Measurable (fun ω => (treeLists B τ U ω j).length))
    (hv : ∀ j < scales τ, ∀ i : ℕ, Measurable (fun ω =>
      ((treeLists B τ U ω j)[i]?).getD (⟨1,0,by simp⟩ : Component d)))
    (hnodes : ∀ j < scales τ,
      TreeEvent.FreshNodeTrials μ (mixtureLaw g w) (fun ω => U ω j) g w (precision B (10000*k) j)
        (threshold τ j) (batch B τ k j))
    (hcalls : ∀ ω, ∀ j < scales τ,
      let t := precision B (10000*k) j
      let u := threshold τ j
      op ω j ≤ (TreeCost.nodes t u d k : ℝ) * TreeCost.nodeWork B t u k (batch B τ k j) s D)
    (hpr : ∀ ω, pairs ω ≤ (B:ℝ)^((s+400000)*k) *
      ((pool τ (precision B (10000*k)) (treeLists B τ U ω)).length : ℝ)^2)
    (ht₂ : ∀ ω, fitWork ω ≤ FitCost.work ((B:ℝ)^k) (10^11) (radius d k) η (coordinates d k) s) :
    let lists := treeLists B τ U
    let q := fromLists (n := n) hk B τ η lists
    Measurable (Function.uncurry q) ∧
    (∀ p, Density volume (q p)) ∧
    (9/10 ≤ (μ.prod (fitLaw n g w)).real {p |
      tv volume (mix w (fun i => (g i).density)) (q p) ≤ ε}) ∧
    ∀ ω, (run k τ (precision B (10000*k)) (lists ω)).length ≤ k ∧
      (∑ j ∈ range (scales τ), ((batch B τ k j : ℝ) + pilotBudget d k B τ j)) + 2 * (n:ℝ) ≤
        (B:ℝ)^(k*(s+400000+(D+2)+7003+80007)) * (1/ε)^2 ∧
      ((∑ j ∈ range (scales τ), op ω j) + pairs ω) + fitWork ω ≤
        (B:ℝ)^(k*(s+400000+(D+2)+7003+120010)) * (1/ε)^2 * Real.log (2/ε) := by
  let lists := treeLists B τ U
  let l := fun ω => (chosen B τ (lists ω) : Fin k → Component d)
  let Ξ := unitInterval × (Fin n → V d)
  let a := fun ω (p : Ξ) => sampler d n hk (l ω) p.1
  let b := fun (_ : Ω) (p : Ξ) => p.2
  have hm : Measurable l := measurable_chosen k B τ lists hl hv
  have hq : Measurable (Function.uncurry (fromLists (n := n) hk B τ η lists)) :=
    evaluate_measurable hk η (hm.comp measurable_fst.fst) measurable_fst.snd measurable_snd
  have hμ := mixtureLaw_probability g w hw hsum
  have hν : IsProbabilityMeasure (fitLaw n g w) := by unfold fitLaw; infer_instance
  have ha (ω : Ω) : MeasurePreserving (a ω) (fitLaw n g w) (Measure.pi fun _ =>
      Taylor.under volume (env (l ω))) :=
    (sampler_law n hk (l ω)).comp measurePreserving_fst
  have hb' (ω : Ω) : MeasurePreserving (b ω) (fitLaw n g w)
      (Measure.pi fun _ => mixtureLaw g w) := measurePreserving_snd
  have hcost (ω : Ω) (j : ℕ) (hj : j < scales τ) :
      let t := precision B (10000*k) j
      let u := threshold τ j
      let N := (TreeCost.nodes t u d k : ℝ)
      (pilotBudget d k B τ j : ℝ) ≤ N * TreeCost.pilots t u ∧
      op ω j ≤ N * TreeCost.nodeWork B t u k (batch B τ k j) s D :=
    ⟨by simp [pilotBudget],hcalls ω j hj⟩
  obtain ⟨hnorm,hp,hc⟩ := fresh_tree (s := s) (D := D) μ (fitLaw n g w) g w U lists a b
    (fun _ => pilotBudget d k B τ) op pairs fitWork hd hk hb hD he he' hη hτ hw hsum hb₀ hn
    (fun _ _ _ => rfl) hnodes hcost hpr ht₂ ha hb' hq
  refine ⟨hq,hnorm,hp.trans (measureReal_mono ?_),hc⟩
  exact fun _ h => h.2

#print axioms GMM.Learner.measurable_tree
end GMM.Learner
end
end PartMeasurableTree

