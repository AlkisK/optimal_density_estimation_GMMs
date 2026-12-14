module
public import GMM
public import GMMGuarantees

@[expose] public section

section PartDrawLaw
noncomputable section
namespace GMM.Full
open Matrix Finset GMM.Fit GMM.Adaptive GMM.Schedule GMM.Learner MeasureTheory
open GMM.Concrete (Experiments DirDraw dirLaw Target)
open scoped unitInterval
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d k b n : ℕ} {τ : ℝ}

def auxiliaryLaw (d k b : ℕ) (τ : ℝ) : Measure (AuxiliaryRandomness d k b τ) :=
  (Measure.pi fun j : Fin (scales τ) =>
    Measure.pi fun _ : Fin (TreeCost.depth (precision b (10000*k) j) (threshold τ j) d k) =>
      Measure.pi fun _ : Fin k => dirLaw d (threshold τ j)).prod (volume : Measure unitInterval)

instance auxiliary_probability (d k b : ℕ) (τ : ℝ) :
    IsProbabilityMeasure (auxiliaryLaw d k b τ) := by
  unfold auxiliaryLaw
  infer_instance

section Reshape
variable {ι : Type*} [Fintype ι] {J : ι → Type*} [∀ i, Fintype (J i)]
  {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]

private theorem flatten_sigma :
    MeasurePreserving (fun (x : (i : ι) → J i → Y) (i : Σ i, J i) => x i.1 i.2)
      (Measure.pi fun i => Measure.pi fun _ : J i => μ)
      (Measure.pi fun _ : (Σ i, J i) => μ) := by
  have h : Measurable (fun x : (i : ι) → J i → Y => fun i : Σ i, J i => x i.1 i.2) :=
    Measurable.of_eval fun i => (measurable_pi_apply i.1).eval
  refine ⟨h,?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply h (MeasurableSet.univ_pi hs)]
  have he : (fun x : (i : ι) → J i → Y => fun i : Σ i, J i => x i.1 i.2) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun i => Set.pi Set.univ (fun j => s ⟨i,j⟩)) := by
    ext x
    simp [Set.mem_pi]
    exact ⟨fun h i j => h ⟨i,j⟩,fun h i => h i.1 i.2⟩
  rw [he,Measure.pi_pi,Fintype.prod_sigma]
  exact prod_congr rfl fun _ _ => Measure.pi_pi _ _

private theorem flatten_pilots {A L R : Type*} [Fintype A] [Fintype L] [Fintype R] :
    MeasurePreserving (fun (x : L → A → R → Y) (i : (A × L) × R) => x i.1.2 i.1.1 i.2)
      (Measure.pi fun _ : L => Measure.pi fun _ : A => Measure.pi fun _ : R => μ)
      (Measure.pi fun _ : (A × L) × R => μ) := by
  have h : Measurable (fun x : L → A → R → Y => fun i : (A × L) × R => x i.1.2 i.1.1 i.2) :=
    Measurable.of_eval fun i => (measurable_pi_apply i.1.2).eval.eval
  refine ⟨h,?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply h (MeasurableSet.univ_pi hs)]
  have he : (fun x : L → A → R → Y => fun i : (A × L) × R => x i.1.2 i.1.1 i.2) ⁻¹'
      Set.pi Set.univ s = Set.pi Set.univ fun l =>
        Set.pi Set.univ fun a => Set.pi Set.univ fun r => s ((a,l),r) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,Prod.forall]
    exact forall_comm
  rw [he]
  simp only [Measure.pi_pi,Fintype.prod_prod_type]
  rw [prod_comm]

end Reshape

section Split
variable {ι : Type*} [Fintype ι] {A C : ι → Type*}
  [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (C i)]

private def piSpan (μ : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.pi μ).FiniteSpanningSetsIn
      (Set.univ.pi '' Set.univ.pi fun i => {s : Set (A i) | MeasurableSet s}) := by
  refine ⟨fun _ => Set.univ,fun n => ?_,fun _ => measure_lt_top _ _,?_⟩
  · refine ⟨fun _ => Set.univ,fun _ _ => MeasurableSet.univ,?_⟩
    ext x
    simp
  · ext x
    exact ⟨fun _ => Set.mem_univ _,fun _ => Set.mem_iUnion.mpr ⟨0,Set.mem_univ _⟩⟩

/-- Separate two independent arrays when the sample spaces themselves
vary with the coordinate. -/
private theorem split_arrays (μ : ∀ i, Measure (A i)) (ν : ∀ i, Measure (C i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun x : (i : ι) → A i × C i => (fun i => (x i).1,fun i => (x i).2))
      (Measure.pi fun i => (μ i).prod (ν i)) ((Measure.pi μ).prod (Measure.pi ν)) := by
  let F := fun x : (i : ι) → A i × C i => (fun i => (x i).1,fun i => (x i).2)
  have hm : Measurable F :=
    (Measurable.of_eval fun i => (measurable_pi_apply i).fst).prodMk
      (Measurable.of_eval fun i => (measurable_pi_apply i).snd)
  refine ⟨hm,?_⟩
  symm
  refine Measure.prod_eq_generateFrom generateFrom_pi generateFrom_pi
    isPiSystem_pi isPiSystem_pi (piSpan μ) (piSpan ν) ?_
  rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
  have hs' := MeasurableSet.univ_pi (fun i => show MeasurableSet (s i) from hs i (Set.mem_univ _))
  have ht' := MeasurableSet.univ_pi (fun i => show MeasurableSet (t i) from ht i (Set.mem_univ _))
  have he : F ⁻¹' (Set.pi Set.univ s ×ˢ Set.pi Set.univ t) =
      Set.pi Set.univ (fun i => s i ×ˢ t i) := by
    ext x
    simp [F,Set.mem_pi,forall_and]
  rw [Measure.map_apply hm (hs'.prod ht'),he]
  simp only [Measure.pi_pi,Measure.prod_prod,prod_mul_distrib]

end Split

section Combine
variable {A ι J U V : Type*} [MeasurableSpace A] [MeasurableSpace U] [MeasurableSpace V]
  [Fintype ι] [Fintype J] (μ : Measure A) [IsProbabilityMeasure μ]

private theorem join_draws :
    MeasurePreserving (fun x : (ι → A) × (J → A) => Sum.elim x.1 x.2)
      ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : J => μ))
      (Measure.pi fun _ : ι ⊕ J => μ) := by
  convert measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ J => μ) using 1
  funext x i
  cases i <;> rfl

private theorem shuffle (α : Measure A) (β : Measure U) (γ : Measure V)
    {W : Type*} [MeasurableSpace W] (δ : Measure W)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    [IsProbabilityMeasure γ] [IsProbabilityMeasure δ] :
    MeasurePreserving (fun x : (A × U) × V × W => ((x.1.1,x.2.2),x.1.2,x.2.1))
      ((α.prod β).prod (γ.prod δ)) ((α.prod δ).prod (β.prod γ)) := by
  have h₁ := measurePreserving_prodAssoc α β (γ.prod δ)
  have h₂ := (MeasurePreserving.id α).prod
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc β γ δ))
  have h₃ := (MeasurePreserving.id α).prod
    (Measure.measurePreserving_swap (μ := β.prod γ) (ν := δ))
  have h₄ := MeasurePreserving.symm _ (measurePreserving_prodAssoc α δ (β.prod γ))
  exact h₄.comp (h₃.comp (h₂.comp h₁))

end Combine

private abbrev ScaleNoise (d k : ℕ) (t w : ℝ) :=
  Fin (TreeCost.depth t w d k) → Fin k → DirDraw d w

private def scaleNoiseLaw (d k : ℕ) (t w : ℝ) : Measure (ScaleNoise d k t w) :=
  Measure.pi fun _ : Fin (TreeCost.depth t w d k) =>
    Measure.pi fun _ : Fin k => dirLaw d w

private instance noise_probability (d k : ℕ) (t w : ℝ) :
    IsProbabilityMeasure (scaleNoiseLaw d k t w) := by unfold scaleNoiseLaw; infer_instance

private def separateScale (j : Fin (scales τ)) (x : Input k d (batch b τ k j)
    (precision b (10000*k) j) (threshold τ j)) :
    (ScaleDraw d k b τ j → V d) × ScaleNoise d k (precision b (10000*k) j) (threshold τ j) :=
  (Sum.elim x.1 (fun i => (x.2 i.1.2).1 i.1.1 i.2),fun l => (x.2 l).2)

private theorem scale_law (t : Target d k) (b : ℕ) (τ : ℝ) (j : Fin (scales τ)) :
    MeasurePreserving (separateScale (b := b) (k := k) (d := d) j)
      (t.inputLaw (batch b τ k j) (precision b (10000*k) j) (threshold τ j))
      ((Measure.pi fun _ : ScaleDraw d k b τ j => t.law).prod
        (scaleNoiseLaw d k (precision b (10000*k) j) (threshold τ j))) := by
  let T := precision b (10000*k) j
  let w := threshold τ j
  let L := Fin (TreeCost.depth T w d k)
  let R := Fin (TreeCost.pilots T w)
  let C := Fin (batch b τ k j)
  let μ := Measure.pi fun _ : C => t.law
  let ν := Measure.pi fun _ : (Fin k × L) × R => t.law
  let ρ := scaleNoiseLaw d k T w
  have hs := split_arrays (fun _ : L => Measure.pi fun _ : Fin k => Measure.pi fun _ : R => t.law)
    (fun _ : L => Measure.pi fun _ : Fin k => dirLaw d w)
  have hp := ((flatten_pilots (A := Fin k) (L := L) (R := R) t.law).prod
    (MeasurePreserving.id ρ)).comp hs
  have h₁ := (MeasurePreserving.id μ).prod hp
  have h₂ := MeasurePreserving.symm _ (measurePreserving_prodAssoc μ ν ρ)
  have h₃ := (join_draws (ι := C) (J := (Fin k × L) × R) t.law).prod (MeasurePreserving.id ρ)
  exact h₃.comp (h₂.comp h₁)

#print axioms scale_law

/-- Joint law under the explicit flattening equivalence. All target
observations are iid, independently of all directions and the fitting seed. -/
theorem draw_law (t : Target d k) (b : ℕ) (τ : ℝ) (n : ℕ) :
    MeasurePreserving (drawEquiv d k b τ n)
      ((t.experiments b τ).prod (fitLaw n t.g t.weight))
      ((Measure.pi fun _ : AllocatedDraw d k b τ n => t.law).prod (auxiliaryLaw d k b τ)) := by
  let ι := Fin (scales τ)
  let J := fun j : ι => ScaleDraw d k b τ j
  let μ := fun j : ι => Measure.pi fun _ : J j => t.law
  let ν := fun j : ι => scaleNoiseLaw d k (precision b (10000*k) j) (threshold τ j)
  let α := Measure.pi fun _ : (Σ j, J j) => t.law
  let β := Measure.pi ν
  let γ := (volume : Measure unitInterval)
  let δ := Measure.pi fun _ : Fin n => t.law
  have hs := measurePreserving_pi _ _ (f := fun j => separateScale (b := b) (d := d) (k := k) j)
    (fun j => scale_law t b τ j)
  have h₁ := (split_arrays μ ν).comp hs
  have h₂ := ((flatten_sigma (J := J) t.law).prod (MeasurePreserving.id β)).comp h₁
  have h₃ := (shuffle α β γ δ).comp (h₂.prod (MeasurePreserving.id (γ.prod δ)))
  have h₄ := ((join_draws (ι := Σ j, J j) (J := Fin n) t.law).prod
    (MeasurePreserving.id (β.prod γ))).comp h₃
  convert h₄ using 1
  funext x
  apply Prod.ext
  · funext i
    rcases i with ⟨j,i|⟨⟨a,l⟩,i⟩⟩|i <;> rfl
  · rfl
  all_goals rfl

#print axioms draw_law

end GMM.Full
end
end PartDrawLaw

section PartIIDTheorem
noncomputable section
namespace GMM.Full
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree MeasureTheory
open GMM.Concrete (Param Target Chart)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d k n : ℕ} {B w : ℝ}

open GMM.Concrete (base cutoff fitCount ofParameters)
open GMM.Pipeline GMM.Learner GMM.Gaussian.Component
open GMM.Composition (mix)

private theorem transport_statistical {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) {ρ : Measure X} {σ : Measure Y} (hl : MeasurePreserving e ρ σ)
    (g : Fin k → Component d) (a : Fin k → ℝ) (ε : ℝ) (f : X → V d → ℝ)
    (hm : Measurable (Function.uncurry f)) (hp : ∀ x, Density volume (f x))
    (hs : 9/10 ≤ ρ.real {x | tv volume (mix a (fun i => (g i).density)) (f x) ≤ ε}) :
    let q := fun y => f (e.symm y)
    Measurable (Function.uncurry q) ∧
    (∀ y, Density volume (q y)) ∧
    9/10 ≤ σ.real {y | tv volume (mix a (fun i => (g i).density)) (q y) ≤ ε} := by
  intro q
  have hq : Measurable (Function.uncurry q) :=
    hm.comp ((e.symm.measurable.comp measurable_fst).prodMk measurable_snd)
  refine ⟨hq,fun y => hp (e.symm y),?_⟩
  let E := {y | tv volume (mix a (fun i => (g i).density)) (q y) ≤ ε}
  have hevent : MeasurableSet E :=
    measurableSet_le (measurable_loss g a q hq) measurable_const
  have hdraw : ρ.real (e ⁻¹' E) = σ.real E :=
    congrArg ENNReal.toReal (hl.measure_preimage hevent.nullMeasurableSet)
  have heq : e ⁻¹' E =
      {x | tv volume (mix a (fun i => (g i).density)) (f x) ≤ ε} := by
    ext x
    simp only [Set.mem_preimage, E, Set.mem_ofPred_eq,q,e.symm_apply_apply]
  rw [heq] at hdraw
  exact hs.trans_eq hdraw

/-- Explicit domain of the estimator, with all observations in one
finite array and all internal randomness in a separate factor. -/
abbrev SampleInput (d k : ℕ) (ε : ℝ) :=
  (DrawIndex d k ε → V d) × AuxiliaryRandomness d k (base d k) (cutoff d k ε)

def iidLearner (hd : 0 < d) (hk : 0 < k) (ε : ℝ) (x : SampleInput d k ε) :=
  learner hd hk ε ((drawEquiv d k (base d k) (cutoff d k ε) (fitCount d k ε)).symm x)

/-- The estimator is identical for all target parameters. The first factor
of the input law is a finite product of the original mixture law. The
second factor is independent of all observations and target parameters. -/
theorem iid_gaussian_mixtures (hd : 0 < d) (hk : 0 < k) {ε : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1)
    (m : Fin k → V d) (Q : Fin k → Fit.Mat d) (hq : ∀ i, (Q i).PosDef)
    (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1) :
    let g := fun i => ofCovariance (m i) (Q i) (hq i)
    let μ := Measure.pi fun _ : DrawIndex d k ε => mixtureLaw g a
    let ν := auxiliaryLaw d k (base d k) (cutoff d k ε)
    let q := iidLearner hd hk ε
    Measurable (Function.uncurry q) ∧
    (∀ x, Density volume (q x)) ∧
    (9/10 ≤ (μ.prod ν).real {x | tv volume (mix a (fun i => (g i).density)) (q x) ≤ ε}) ∧
    (Fintype.card (DrawIndex d k ε) : ℝ) ≤
      (10^12*(d:ℝ)*k)^(487010*k) * (1/ε)^2 := by
  intro g μ ν q
  let t := ofParameters m Q hq a ha hsum
  let b := base d k
  let τ := cutoff d k ε
  let n := fitCount d k ε
  let e := drawEquiv d k b τ n
  obtain ⟨hm,hp,hs,_⟩ := gaussian_mixtures hd hk he he' m Q hq a ha hsum
  have h := transport_statistical e (draw_law t b τ n) g a ε (learner hd hk ε) hm hp hs
  refine ⟨h.1,h.2.1,h.2.2,?_⟩
  · have hbase : (base d k:ℝ) = 10^12*(d:ℝ)*k := by
      simp only [base,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
    apply (sample_count hd hk he he').trans_eq
    rw [hbase,Nat.mul_comm k 487010]

end GMM.Full
end
#print axioms GMM.Full.iid_gaussian_mixtures
end PartIIDTheorem

