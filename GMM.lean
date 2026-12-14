module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# Gaussian mixture density estimation

The strongest statement is GMM.Pipeline.tree_reduction near the end.
This is a conditional reduction. Its analytic, sampling, and operation
hypotheses are recorded in TreeEvent.Events, Pipeline.PSDInputs, and
the theorem signature. See COVERAGE.md for outstanding obligations.
-/

/-! ## Cost -/
section PartCost








/-!
Resource composition for the log(2/ε) version. Here U can be (C d k)^k.
The stage costs and the parameter count are hypotheses. The conclusion
absorbs the two rescalings into explicit powers of U independent of ε.
-/

namespace GMM.Cost

theorem log_lower {ε : ℝ} (hp : 0 < ε) (hle : ε ≤ 1) :
    1/2 ≤ Real.log (2/ε) := by
  have hi := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at hi
  have h : (2:ℝ) ≤ 2/ε := by rw [le_div_iff₀ hp]; linarith
  apply le_trans _ (Real.log_le_log (by norm_num) h)
  linarith

theorem log_inflate {ε c : ℝ} (hp : 0 < ε) (hle : ε ≤ 1) (hc : 1 ≤ c) :
    Real.log (2 / (ε / c)) ≤ 2 * c * Real.log (2/ε) := by
  have hc' : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have h := Real.log_le_sub_one_of_pos hc'
  have hh := mul_le_mul_of_nonneg_left (log_lower hp hle) (sub_nonneg.mpr hc)
  rw [show 2 / (ε / c) = c * (2 / ε) by field_simp, Real.log_mul hc'.ne' (by positivity)]
  linarith [log_lower hp hle]

theorem one_stage {ε c U : ℝ} {h q : ℕ}
    (hp : 0 < ε) (hle : ε ≤ 1) (hu : 2 ≤ U) (hc : 1 ≤ c) (hbound : c ≤ U^q) :
    U^h * (1 / (ε / c))^2 ≤ U^(h + 2*q) * (1 / ε)^2 ∧
    U^h * (1 / (ε / c))^2 * Real.log (2 / (ε / c)) ≤
      2 * U^(h + 3*q) * (1 / ε)^2 * Real.log (2 / ε) := by
  have hpU : 0 < U := by linarith
  have hc' : 0 < c := by linarith
  have hlog : 0 ≤ Real.log (2/ε) := by linarith [log_lower hp hle]
  have hh : U^h * (1 / (ε / c))^2 ≤ U^(h + 2*q) * (1 / ε)^2 := by
    rw [show 1 / (ε / c) = c * (1 / ε) by field_simp,
      mul_pow, pow_add, Nat.mul_comm 2 q, pow_mul, ← mul_assoc]
    gcongr
  refine ⟨hh, ?_⟩
  calc
    _ ≤ U^(h+2*q) * (1/ε)^2 * (2 * U^q * Real.log (2/ε)) := by
      apply le_trans (mul_le_mul_of_nonneg_left (log_inflate hp hle hc) (by positivity))
      exact mul_le_mul hh (by gcongr) (by positivity) (by positivity)
    _ = _ := by
      rw [show h + 3*q = (h + 2*q) + q by omega, pow_add U (h + 2*q) q]
      ring

theorem two_stage {ε U k r₀ η τ n₁ n₂ t₁ t₂ : ℝ} {p h : ℕ}
    (he : 0 < ε) (he' : ε ≤ 1) (hu : 24 ≤ U)
    (hk : 1 ≤ k) (hk' : k ≤ U) (hr : 1 ≤ r₀) (hr' : r₀ ≤ U^p)
    (hη : η = ε / (12*r₀)) (hτ : τ = η / (2*k))
    (s₁ : n₁ ≤ U^h * (1/τ)^2) (s₂ : n₂ ≤ U^h * (1/η)^2)
    (op₁ : t₁ ≤ U^h * (1/τ)^2 * Real.log (2/τ))
    (op₂ : t₂ ≤ U^h * (1/η)^2 * Real.log (2/η)) :
    n₁ + n₂ ≤ U^(h + 2*(p+2) + 1) * (1/ε)^2 ∧
    t₁ + t₂ ≤ U^(h + 3*(p+2) + 1) * (1/ε)^2 * Real.log (2/ε) := by
  have hU : 2 ≤ U := by linarith
  have hU' : 0 < U := by linarith
  have hrp : 0 < r₀ := by linarith
  have hkp : 0 < k := by linarith
  have hlo : 1 ≤ 12*r₀ := by linarith
  have hmid : 12*r₀ ≤ 24*k*r₀ := by
    exact mul_le_mul_of_nonneg_right (by linarith) hrp.le
  have hmax : 24*k*r₀ ≤ U^(p+2) := by
    calc
      _ ≤ U * U * U^p := mul_le_mul (mul_le_mul hu hk' hkp.le hU'.le)
        hr' hrp.le (by positivity)
      _ = _ := by rw [pow_add]; ring
  have hte : τ = ε / (24*k*r₀) := by rw [hτ, hη]; field_simp; ring
  obtain ⟨b₁,c₁⟩ := one_stage (h := h) he he' hU (hlo.trans hmid) hmax
  obtain ⟨b₂,c₂⟩ := one_stage (h := h) he he' hU hlo (hmid.trans hmax)
  rw [← hte] at b₁ c₁
  rw [← hη] at b₂ c₂
  have hlog : 0 ≤ Real.log (2/ε) := by linarith [log_lower he he']
  constructor
  · apply (add_le_add (s₁.trans b₁) (s₂.trans b₂)).trans
    rw [pow_succ U (h + 2*(p+2))]
    linarith [mul_le_mul_of_nonneg_right hU
      (show 0 ≤ U^(h + 2*(p+2)) * (1/ε)^2 by positivity)]
  · apply (add_le_add (op₁.trans c₁) (op₂.trans c₂)).trans
    rw [pow_succ U (h + 3*(p+2))]
    linarith [mul_le_mul_of_nonneg_right (show 4 ≤ U by linarith)
      (show 0 ≤ U^(h + 3*(p+2)) * (1/ε)^2 * Real.log (2/ε) by positivity)]
end GMM.Cost

#print axioms GMM.Cost.two_stage
end PartCost


/-! ## Dimension -/
section PartDimension








/-! Explicit bound on the dimension of the PSD optimization. -/
namespace GMM.Dimension

def degree (k : ℕ) := 20000 * k - 1
def features (d k : ℕ) := (d + degree k).choose (degree k)
def coordinates (d k : ℕ) := k * features d k * (features d k + 1) / 2

theorem coords_pos {d k : ℕ} (hk : 1 ≤ k) : 1 ≤ coordinates d k := by
  have hm : 0 < features d k :=
    Nat.choose_pos (show degree k ≤ d + degree k by omega)
  unfold coordinates
  have : 1 * 1 * 2 ≤ k * features d k * (features d k + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul hk hm) (by omega)
  omega

theorem coords_le {d k B : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hb : 20001*d*k ≤ B) :
    coordinates d k ≤ (B^k)^40001 := by
  have hbase : d + degree k ≤ B := by
    unfold degree
    have hd' : d ≤ d*k := by simpa using (Nat.mul_le_mul_left d hk)
    have hk' : k ≤ d*k := by simpa using (Nat.mul_le_mul_right k hd)
    rw [Nat.mul_assoc] at hb
    omega
  have hkB : k ≤ B := by unfold degree at hbase; omega
  have hB : 1 ≤ B := hk.trans hkB
  have hfeat : features d k ≤ B^(20000*k) := by
    apply le_trans (Nat.choose_le_pow _ _)
    exact (Nat.pow_le_pow_left hbase _).trans
      (Nat.pow_le_pow_right hB (by unfold degree; omega))
  have hm : 0 < features d k :=
    Nat.choose_pos (show degree k ≤ d + degree k by omega)
  have hc : coordinates d k ≤ k * features d k * features d k := by
    unfold coordinates
    have h := Nat.mul_le_mul_left (k * features d k)
      (show features d k + 1 ≤ features d k * 2 by omega)
    rw [← Nat.mul_assoc (k * features d k) (features d k) 2] at h
    omega
  have hkn : k ≤ B^k := by
    exact hkB.trans (by simpa using Nat.pow_le_pow_right hB hk)
  apply hc.trans
  calc
    _ ≤ B^k * B^(20000*k) * B^(20000*k) :=
      Nat.mul_le_mul (Nat.mul_le_mul hkn hfeat) hfeat
    _ = _ := by rw [← pow_add, ← pow_add, ← pow_mul]; congr 1; omega

end GMM.Dimension
#print axioms GMM.Dimension.coords_le
end PartDimension


/-! ## Success -/
section PartSuccess





/-!
A product probability space models the stage-one randomness and the independent
fresh randomness of fitting. No independence of the success events is required.
The second stage may depend on the first output.
-/

namespace GMM.Success
open MeasureTheory Set
open scoped ENNReal

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The fit only needs to be reliable on sections where reference construction
succeeded. We work with the fixed-witness probability bounds of the manuscript. -/
theorem two_stage (S : Set Ω) (bad : Set (Ω × Ω')) (hs : MeasurableSet S)
    (hb : MeasurableSet bad) (hfirst : μ.real S ≤ 3/100)
    (hfresh : ∀ ω ∉ S, ν.real {t | (ω,t) ∈ bad} ≤ 5/100) :
    (μ.prod ν).real bad ≤ 8/100 := by
  let a := ENNReal.ofReal (5 / 100 : ℝ)
  have hsec : ∀ ω, ν (Prod.mk ω ⁻¹' bad) ≤ S.indicator (fun _ => (1:ℝ≥0∞)) ω + a := by
    intro ω
    by_cases hw : ω ∈ S
    · rw [Set.indicator_of_mem hw]
      exact le_trans prob_le_one (le_add_of_nonneg_right bot_le)
    · rw [Set.indicator_of_notMem hw, zero_add]
      have h : (ν (Prod.mk ω ⁻¹' bad)).toReal ≤ (5:ℝ)/100 := hfresh ω hw
      have h' := ENNReal.ofReal_le_ofReal h
      rw [ENNReal.ofReal_toReal (measure_ne_top ν _)] at h'
      exact h'
  have hbad : μ.prod ν bad ≤ μ S + a := by
    rw [Measure.prod_apply hb]
    refine (lintegral_mono hsec).trans ?_
    rw [lintegral_add_left (measurable_const.indicator hs), lintegral_indicator hs,
      setLIntegral_const, lintegral_const, measure_univ, mul_one, one_mul]
  have hfin : μ S + a ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩
  have hh := ENNReal.toReal_mono hfin hbad
  rw [ENNReal.toReal_add (measure_ne_top μ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 5/100)] at hh
  change (μ S).toReal ≤ 3/100 at hfirst
  change (μ.prod ν bad).toReal ≤ 8/100
  linarith

/-- A uniform event for the fresh sample suffices. The failure set of the
algorithm is allowed to be smaller than the failure set of that event. -/
theorem accuracy {ε : ℝ} (loss : Ω → Ω' → ℝ) (S : Set Ω) (F : Ω → Set Ω')
    (hs : MeasurableSet S)
    (hb : MeasurableSet {p : Ω × Ω' | ε < loss p.1 p.2})
    (hfirst : μ.real S ≤ 3/100)
    (hfresh : ∀ ω ∉ S, ν.real (F ω) ≤ 5/100)
    (hdet : ∀ ω ∉ S, ∀ t ∉ F ω, loss ω t ≤ ε) :
    9/10 ≤ (μ.prod ν).real {p : Ω × Ω' | loss p.1 p.2 ≤ ε} := by
  let bad : Set (Ω × Ω') := {p | ε < loss p.1 p.2}
  have hc : {p : Ω × Ω' | loss p.1 p.2 ≤ ε} = badᶜ := by
    ext p
    change loss p.1 p.2 ≤ ε ↔ ¬ ε < loss p.1 p.2
    exact not_lt.symm
  rw [hc, probReal_compl_eq_one_sub hb]
  have hbad : (μ.prod ν).real bad ≤ 8/100 := by
    refine two_stage μ ν S bad hs hb hfirst ?_
    intro ω hω
    apply le_trans _ (hfresh ω hω)
    refine measureReal_mono ?_
    intro t ht
    by_contra hn
    exact (not_lt.mpr (hdet ω hω t hn)) ht
  linarith
end GMM.Success

#print axioms GMM.Success.accuracy
end PartSuccess


/-! ## Normalize -/
section PartNormalize








/-! Passing from a squared L² truncation estimate to a normalized density.
The reference density can be absorbed into μ or its square root into both
f and g. The argument allows the approximating polynomial to change sign.
-/
namespace GMM.Normalize
open MeasureTheory
noncomputable section

theorem pointwise {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    |a^2 - b^2| ≤ (1 + 1/t) * (a-b)^2 + t*a^2 := by
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ ht
    field_simp
    nlinarith [sq_nonneg (t*a + (a-b)), sq_nonneg (t*a - (a-b))]
  · apply le_of_mul_le_mul_left _ ht
    field_simp
    nlinarith [sq_nonneg (t*a - (a-b)), mul_nonneg ht.le (sq_nonneg (a-b))]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem l1_square {t : ℝ} (ht : 0 < t) {f g : X → ℝ}
    (hf : Integrable (fun x => f x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ)
    (he : Integrable (fun x => (f x - g x)^2) μ)
    (hm : (∫ x, f x ^ 2 ∂μ) = 1) (hb : (∫ x, (f x - g x)^2 ∂μ) ≤ t^2) :
    (∫ x, |f x ^ 2 - g x ^ 2| ∂μ) ≤ 2*t + t^2 := by
  have h := integral_mono (hf.sub hg).abs
    ((he.const_mul (1+1/t)).add (hf.const_mul t)) (fun x => pointwise ht (f x) (g x))
  change (∫ x, |f x ^ 2 - g x ^ 2| ∂μ) ≤
    ∫ x, (1+1/t) * (f x - g x)^2 + t*f x^2 ∂μ at h
  rw [integral_add (he.const_mul _) (hf.const_mul _), integral_const_mul,
      integral_const_mul, hm] at h
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 1 + 1/t by positivity)) le_rfl).trans ?_)
  exact le_of_eq (by field_simp; ring)

theorem normalized_square {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/4) {f g : X → ℝ}
    (hf : Integrable (fun x => f x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ)
    (he : Integrable (fun x => (f x - g x)^2) μ)
    (hm : (∫ x, f x ^ 2 ∂μ) = 1) (hb : (∫ x, (f x - g x)^2 ∂μ) ≤ t^2) :
    let M := ∫ x, g x ^ 2 ∂μ
    0 < M ∧ (∀ x, 0 ≤ M⁻¹ * g x^2) ∧ (∫ x, M⁻¹ * g x^2 ∂μ) = 1 ∧
    (∫ x, |f x^2 - M⁻¹ * g x^2| ∂μ) / 2 ≤ 3*t := by
  let M := ∫ x, g x ^ 2 ∂μ
  have hl := l1_square ht hf hg he hm hb
  have hm' : |1-M| ≤ 2*t+t^2 := by
    have ha : |∫ x, f x ^ 2 - g x ^ 2 ∂μ| ≤ ∫ x, |f x ^ 2 - g x ^ 2| ∂μ :=
      abs_integral_le_integral_abs
    rw [integral_sub hf hg, hm] at ha
    exact ha.trans hl
  have hM : 0 < M := by
    nlinarith [(le_abs_self _).trans hm', mul_le_mul_of_nonneg_left ht' ht.le]
  have htM : M⁻¹ * M = 1 := inv_mul_cancel₀ hM.ne'
  refine ⟨hM, fun _ => mul_nonneg (inv_nonneg.mpr hM.le) (sq_nonneg _),
    by rw [integral_const_mul]; exact htM, ?_⟩
  have hcost : (∫ x, |g x ^ 2 - M⁻¹ * g x^2| ∂μ) ≤ 2*t+t^2 := by
    have hfun : (fun x => |g x ^ 2 - M⁻¹ * g x^2|) =
        (fun x => |1-M⁻¹| * g x^2) := by
      funext x
      rw [show g x^2 - M⁻¹ * g x^2 = (1-M⁻¹) * g x^2 by ring,
        abs_mul, (show |g x ^ 2| = g x ^ 2 from abs_of_nonneg (sq_nonneg (g x)))]
    rw [hfun, integral_const_mul]
    change |1-M⁻¹| * M ≤ _
    calc
      _ = |(1-M⁻¹)*M| := by rw [abs_mul, abs_of_pos hM]
      _ = |1-M| := by rw [sub_mul, one_mul, htM, abs_sub_comm]
      _ ≤ _ := hm'
  have htri : (∫ x, |f x^2 - M⁻¹ * g x^2| ∂μ) ≤
      (∫ x, |f x^2 - g x^2| ∂μ) + (∫ x, |g x^2 - M⁻¹ * g x^2| ∂μ) := by
    have h₁ : Integrable (fun x => |f x^2 - g x^2|) μ := (hf.sub hg).abs
    have h₂ : Integrable (fun x => |g x^2 - M⁻¹ * g x^2|) μ :=
      (hg.sub (hg.const_mul M⁻¹)).abs
    have h₃ : Integrable (fun x => |f x^2 - M⁻¹ * g x^2|) μ :=
      (hf.sub (hg.const_mul M⁻¹)).abs
    rw [← integral_add h₁ h₂]
    refine integral_mono h₃ (h₁.add h₂) (fun x => ?_)
    change |f x^2 - M⁻¹ * g x^2| ≤ |f x^2 - g x^2| + |g x^2 - M⁻¹ * g x^2|
    have ht' := abs_add_le (f x^2 - g x^2) (g x^2 - M⁻¹ * g x^2)
    rw [show f x^2 - g x^2 + (g x^2 - M⁻¹ * g x^2) =
      f x^2 - M⁻¹ * g x^2 by ring] at ht'
    exact ht'
  change (∫ x, |f x^2 - M⁻¹ * g x^2| ∂μ) / 2 ≤ 3*t
  nlinarith [mul_le_mul_of_nonneg_left ht' ht.le]

end
end GMM.Normalize
#print axioms GMM.Normalize.normalized_square
end PartNormalize


/-! ## Geometry -/
section PartGeometry








/-!
# Local Gaussian geometry after diagonalization

Here x is an eigenvalue of the whitened covariance and t is the corresponding
coordinate of the whitened mean. The quantity `axisCost t x` is this coordinate's
contribution to minus the log affinity. All constants are dimension independent.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace GMM.Geometry

def penalty (x : ℝ) : ℝ := Real.log ((1 + x) / (2 * Real.sqrt x))

def axisCost (t x : ℝ) : ℝ := t ^ 2 / (4 * (1 + x)) + penalty x / 2

/-- Global bounds from 1 - 1/y ≤ log y ≤ y - 1 with y = (1+x)²/(4x). -/
theorem penalty_bounds {x : ℝ} (hx : 0 < x) :
    (x - 1) ^ 2 / (1 + x) ^ 2 ≤ 2 * penalty x ∧
    2 * penalty x ≤ (x - 1) ^ 2 / (4 * x) := by
  have hp : 0 < 1 + x := by positivity
  have he : 2 * penalty x = Real.log ((1 + x) ^ 2 / (4 * x)) := by
    have hsq : ((1 + x) / (2 * Real.sqrt x)) ^ 2 = (1 + x) ^ 2 / (4 * x) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hx.le]
      norm_num
    rw [← hsq, Real.log_pow]
    norm_num [penalty]
  rw [he]
  have hy : 0 < (1 + x) ^ 2 / (4 * x) := by positivity
  constructor
  · calc
      _ = 1 - ((1 + x) ^ 2 / (4 * x))⁻¹ := by
        rw [inv_div]
        field_simp
        ring
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos hy
  · calc
      _ ≤ (1 + x) ^ 2 / (4 * x) - 1 := Real.log_le_sub_one_of_pos hy
      _ = _ := by field_simp; ring

theorem penalty_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ penalty x := by
  have h : 0 ≤ (x - 1) ^ 2 / (1 + x) ^ 2 := by positivity
  linarith [(penalty_bounds hx).1]

theorem term_nonneg (t : ℝ) {x : ℝ} (hx : 0 < x) : 0 ≤ axisCost t x := by
  have hp := penalty_nonneg hx
  unfold axisCost
  positivity

/-- Each eigenvalue outside the local interval costs at least 1/36. -/
theorem outside_interval (t : ℝ) {x : ℝ} (hx : 0 < x)
    (hout : x < 1 / 2 ∨ 2 < x) : 1 / 36 ≤ axisCost t x := by
  have hd : 0 < (1 + x) ^ 2 := by positivity
  have hratio : (1 : ℝ) / 9 ≤ (x - 1) ^ 2 / (1 + x) ^ 2 := by
    rw [le_div_iff₀ hd]
    rcases hout with h | h
    · nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * x by linarith)
                           (show 0 ≤ 2 - x by linarith)]
    · nlinarith [mul_nonneg (show 0 ≤ 2 * x - 1 by linarith)
                           (show 0 ≤ x - 2 by linarith)]
  have hm : 0 ≤ t ^ 2 / (4 * (1 + x)) := by positivity
  unfold axisCost
  linarith [(penalty_bounds hx).1]

/-- Quadratic control on the local interval. -/
theorem local_term (t : ℝ) {x : ℝ} (hlo : 1 / 2 ≤ x) (hhi : x ≤ 2) :
    t ^ 2 + (x - 1) ^ 2 ≤ 36 * axisCost t x ∧
    4 * axisCost t x ≤ t ^ 2 + (x - 1) ^ 2 := by
  have hx : 0 < x := by linarith
  have hp := penalty_nonneg hx
  obtain ⟨h₁,h₂⟩ := penalty_bounds hx
  rw [div_le_iff₀ (by positivity : 0 < (1 + x) ^ 2)] at h₁
  rw [le_div_iff₀ (by positivity : 0 < 4 * x)] at h₂
  have hs : (1 + x) ^ 2 ≤ 9 := by
    nlinarith [mul_nonneg (show 0 ≤ 2 - x by linarith)
                         (show 0 ≤ 4 + x by linarith)]
  have h₃ := mul_le_mul_of_nonneg_left hs hp
  have h₄ := mul_le_mul_of_nonneg_right hlo hp
  have h₅ : t ^ 2 / 12 ≤ t ^ 2 / (4 * (1 + x)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have h₆ : t ^ 2 / (4 * (1 + x)) ≤ t ^ 2 / 4 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
  unfold axisCost
  constructor <;> nlinarith only [h₁, h₂, h₃, h₄, h₅, h₆, sq_nonneg t, sq_nonneg (x - 1)]

/-- The affinity is 1 - u²/2 for the manuscript's Hellinger convention. -/
theorem neg_log_lower {u : ℝ} (ha : 0 < 1 - u ^ 2 / 2) :
    u ^ 2 / 2 ≤ -Real.log (1 - u ^ 2 / 2) := by
  linarith [Real.log_le_sub_one_of_pos ha]

theorem neg_log_upper {u : ℝ} (hu : 0 ≤ u) (hs : u ≤ 1 / 2) :
    -Real.log (1 - u ^ 2 / 2) ≤ u ^ 2 := by
  have hu₂ : u ^ 2 ≤ 1 := by nlinarith
  have ha : 0 < 1 - u ^ 2 / 2 := by linarith
  have hb : (1 - u ^ 2 / 2)⁻¹ ≤ 1 + u ^ 2 := by
    rw [← one_div, div_le_iff₀ ha]
    nlinarith [mul_le_mul_of_nonneg_right hu₂ (sq_nonneg u)]
  linarith [Real.one_sub_inv_le_log_of_pos ha]

variable {ι : Type*} [Fintype ι]

/-- A quantitative version of the spectral argument, conditional on the
standard closed form and identification of the two squared norms. -/
theorem local_geometry (m eig : ι → ℝ) (hpos : ∀ i, 0 < eig i)
    {u a f : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (hf : 0 ≤ f)
    (hm : a ^ 2 = ∑ i, (m i) ^ 2) (hc : f ^ 2 = ∑ i, (eig i - 1) ^ 2)
    (haff : 0 < 1 - u ^ 2 / 2)
    (hlog : -Real.log (1 - u ^ 2 / 2) = ∑ i, axisCost (m i) (eig i))
    (hsmall : u ≤ 1 / 8 ∨ a + f ≤ 1 / 2) :
    (∀ i, 1 / 2 ≤ eig i ∧ eig i ≤ 2) ∧ u ≤ a + f ∧ a + f ≤ 9 * u := by
  have hzone : ∀ i, 1 / 2 ≤ eig i ∧ eig i ≤ 2 := by
    intro i
    rcases hsmall with h | h
    · have ht : axisCost (m i) (eig i) ≤ ∑ j, axisCost (m j) (eig j) :=
        Finset.single_le_sum (f := fun j => axisCost (m j) (eig j))
          (fun j _ => term_nonneg _ (hpos j)) (mem_univ i)
      have hl := neg_log_upper hu (by linarith)
      have hs : u ^ 2 ≤ 1 / 64 := by nlinarith
      by_contra hout
      have he : eig i < 1 / 2 ∨ 2 < eig i := by
        by_cases h₁ : 1 / 2 ≤ eig i
        · exact Or.inr (lt_of_not_ge (fun h₂ => hout ⟨h₁,h₂⟩))
        · exact Or.inl (lt_of_not_ge h₁)
      linarith [outside_interval (m i) (hpos i) he]
    · have hi : (eig i - 1) ^ 2 ≤ f ^ 2 := by
        rw [hc]
        exact Finset.single_le_sum (f := fun j => (eig j - 1) ^ 2)
          (fun j _ => sq_nonneg _) (mem_univ i)
      have he : f ^ 2 ≤ 1 / 4 := by nlinarith
      constructor <;> nlinarith [sq_nonneg (eig i - 1 / 2), sq_nonneg (eig i - 3 / 2)]
  have hb (i : ι) := local_term (m i) (hzone i).1 (hzone i).2
  have hl : a ^ 2 + f ^ 2 ≤ 36 * -Real.log (1 - u ^ 2 / 2) := by
    rw [hm, hc, hlog, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hb i).1
  have hh : 4 * -Real.log (1 - u ^ 2 / 2) ≤ a ^ 2 + f ^ 2 := by
    rw [hm, hc, hlog, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hb i).2
  have hforward : u ≤ a + f := by
    nlinarith [neg_log_lower haff, mul_nonneg ha hf, sq_nonneg u]
  have hs : u ≤ 1 / 2 := by rcases hsmall with h | h <;> linarith
  refine ⟨hzone,hforward,?_⟩
  nlinarith [neg_log_upper hu hs, sq_nonneg (a - f), sq_nonneg u]

/-- Closed-form Hellinger quantity, using eigenvalues and rotated means. -/
def spectralH (m eig : ι → ℝ) :=
  Real.sqrt (2 * (1 - Real.exp (-(∑ i, axisCost (m i) (eig i)))))

def meanError (m : ι → ℝ) := Real.sqrt (∑ i, (m i) ^ 2)
def covarianceError (eig : ι → ℝ) := Real.sqrt (∑ i, (eig i - 1) ^ 2)

theorem spectral_geometry (m eig : ι → ℝ) (hpos : ∀ i, 0 < eig i)
    (hsmall : spectralH m eig ≤ 1 / 8 ∨ meanError m + covarianceError eig ≤ 1 / 2) :
    (∀ i, 1 / 2 ≤ eig i ∧ eig i ≤ 2) ∧
    spectralH m eig ≤ meanError m + covarianceError eig ∧
    meanError m + covarianceError eig ≤ 9 * spectralH m eig := by
  let c := ∑ i, axisCost (m i) (eig i)
  have h₀ : 0 ≤ c := Finset.sum_nonneg fun i _ => term_nonneg _ (hpos i)
  have he : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h₀)
  have haff : 1 - (spectralH m eig) ^ 2 / 2 = Real.exp (-c) := by
    change 1 - (Real.sqrt (2 * (1 - Real.exp (-c)))) ^ 2 / 2 = _
    rw [Real.sq_sqrt (by linarith : 0 ≤ 2 * (1 - Real.exp (-c)))]
    ring
  refine local_geometry m eig hpos (u := spectralH m eig) (a := meanError m) (f := covarianceError eig)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    ?_ ?_ ?_ ?_ hsmall
  · exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · rw [haff]
    exact Real.exp_pos _
  · rw [haff, Real.log_exp, neg_neg]


/-- All components of the correction in the PSD approximation are contracted
by the same resolvent. -/
theorem resolvent_contracts (v eig : ι → ℝ) (hpos : ∀ i, 0 < eig i) :
    meanError (fun i => v i / (1 + eig i)) ≤ meanError v := by
  unfold meanError
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => ?_
  rw [div_pow]
  exact div_le_self (sq_nonneg _) (by nlinarith [hpos i, sq_nonneg (eig i)])

/-- The eigenvalues of B=(Q−I)(Q+I)⁻¹ and coordinates of b₀=(Q+I)⁻¹m. -/
theorem correction_small (m eig : ι → ℝ) (hpos : ∀ i, 0 < eig i)
    (hsmall : spectralH m eig ≤ 1 / 8) :
    meanError (fun i => (eig i - 1) / (1 + eig i)) +
    meanError (fun i => m i / (1 + eig i)) ≤ 9 * spectralH m eig := by
  rw [add_comm]
  refine le_trans (add_le_add (resolvent_contracts m eig hpos)
    (resolvent_contracts (fun i => eig i - 1) eig hpos)) ?_
  exact (spectral_geometry m eig hpos (Or.inl hsmall)).2.2

end GMM.Geometry
#print axioms GMM.Geometry.spectral_geometry
end
end PartGeometry


/-! ## Window -/
section PartWindow









/-!
# Gaussian windows in covariance eigen-coordinates

Here r denotes R², q denotes a strictly positive eigenvalue (a variance),
and x denotes one scalar coordinate. The vector calculation uses any
finite index type, including the empty type. The identities are pointwise
for explicit Lebesgue density formulas. The mass estimates below follow
from elementary exponential inequalities, without integrating a density.
-/

noncomputable section
namespace GMM.Window

open Finset

set_option maxHeartbeats 800000

def shrink (r q : ℝ) := r / (r + q)
def newMean (r m q : ℝ) := shrink r q * m
def newVar (r q : ℝ) := q * shrink r q
def factor (r m q : ℝ) :=
  Real.sqrt (shrink r q) * Real.exp (-(m^2 / (2 * (r + q))))
def gaussian (m q x : ℝ) :=
  Real.exp (-((x-m)^2/(2*q))) / (Real.sqrt (2*Real.pi) * Real.sqrt q)
def window (r x : ℝ) := Real.exp (-(x^2/(2*r)))

section Scalar

variable {r q : ℝ}

theorem shrink_pos (hr : 0 < r) (hq : 0 < q) : 0 < shrink r q := by
  unfold shrink
  positivity

theorem shrink_le_one (hr : 0 < r) (hq : 0 < q) : shrink r q ≤ 1 := by
  unfold shrink
  rw [div_le_iff₀ (by positivity : 0 < r + q)]
  linarith

theorem variance_bounds (hr : 0 < r) (hq : 0 < q) :
    0 < newVar r q ∧ newVar r q ≤ r ∧ newVar r q ≤ q := by
  unfold newVar
  refine ⟨mul_pos hq (shrink_pos hr hq), ?_,
    mul_le_of_le_one_right hq.le (shrink_le_one hr hq)⟩
  rw [shrink, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < r + q)]
  nlinarith [sq_nonneg r]

theorem newMean_sq_le (hr : 0 < r) (hq : 0 < q) (m : ℝ) :
    (newMean r m q)^2 ≤ shrink r q * m^2 := by
  rw [newMean, mul_pow, sq (shrink r q)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (shrink_pos hr hq).le (shrink_le_one hr hq)) (sq_nonneg _)

theorem second_moment_le (hr : 0 < r) (hq : 0 < q) (m : ℝ) :
    (newMean r m q)^2 + newVar r q ≤ m^2 + q := by
  have hm := (newMean_sq_le hr hq m).trans
    (mul_le_of_le_one_left (sq_nonneg _) (shrink_le_one hr hq))
  exact add_le_add hm (variance_bounds hr hq).2.2

theorem complete_square (hr : 0 < r) (hq : 0 < q) (m x : ℝ) :
    (x-m)^2/(2*q) + x^2/(2*r) =
    m^2/(2*(r+q)) + (x-newMean r m q)^2/(2*newVar r q) := by
  have hp : 0 < r + q := by positivity
  unfold newMean newVar shrink
  field_simp; ring

/-- Cancellation of the two normalizing constants matters for the weights. -/
theorem density_one (hr : 0 < r) (hq : 0 < q) (m x : ℝ) :
    gaussian m q x * window r x =
      factor r m q * gaussian (newMean r m q) (newVar r q) x := by
  have hp := Real.sqrt_pos.2 (shrink_pos hr hq)
  have hq' := Real.sqrt_pos.2 hq
  have hπ : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have h_exp :
      Real.exp (-((x-m)^2/(2*q))) * Real.exp (-(x^2/(2*r))) =
      Real.exp (-(m^2/(2*(r+q)))) *
        Real.exp (-((x-newMean r m q)^2/(2*newVar r q))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    linarith [complete_square hr hq m x]
  unfold gaussian window factor
  rw [show Real.sqrt (newVar r q) = Real.sqrt q * Real.sqrt (shrink r q)
    from Real.sqrt_mul hq.le _]
  rw [div_mul_eq_mul_div, h_exp]
  field_simp

theorem factor_pos (hr : 0 < r) (hq : 0 < q) (m : ℝ) :
    0 < factor r m q :=
  mul_pos (Real.sqrt_pos.2 (shrink_pos hr hq)) (Real.exp_pos _)

/-- The damping is measured at the new, contracted mean. -/
theorem factor_upper (hr : 0 < r) (hq : 0 < q) (m : ℝ) :
    factor r m q ≤ Real.exp (-((newMean r m q)^2 / (2*r))) := by
  have hA : Real.sqrt (shrink r q) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (shrink_le_one hr hq)
  refine (mul_le_of_le_one_left (Real.exp_pos _).le hA).trans ?_
  rw [Real.exp_le_exp, neg_le_neg_iff]
  calc
    _ ≤ (shrink r q * m^2) / (2*r) :=
      div_le_div_of_nonneg_right (newMean_sq_le hr hq m) (by positivity)
    _ = m^2 / (2 * (r + q)) := by unfold shrink; field_simp

theorem factor_le_one (hr : 0 < r) (hq : 0 < q) (m : ℝ) : factor r m q ≤ 1 := by
  refine (factor_upper hr hq m).trans ?_
  rw [Real.exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

/-- The determinant penalty is at most q/(2r) on the logarithmic scale. -/
theorem determinant_lower (hr : 0 < r) (hq : 0 < q) :
    Real.exp (-(q/(2*r))) ≤ Real.sqrt (shrink r q) := by
  have h : Real.exp (-(q/r)) ≤ shrink r q := by
    rw [Real.exp_neg]
    calc
      _ ≤ (q/r + 1)⁻¹ :=
        (inv_le_inv₀ (Real.exp_pos _) (by positivity)).2 (Real.add_one_le_exp _)
      _ = shrink r q := by unfold shrink; field_simp; ring
  have hsq : Real.exp (-(q/(2*r))) ^ 2 ≤ shrink r q := by
    rw [sq, ← Real.exp_add, show -(q/(2*r)) + -(q/(2*r)) = -(q/r) by ring]
    exact h
  simpa only [Real.sqrt_sq (Real.exp_pos _).le] using Real.sqrt_le_sqrt hsq

theorem factor_lower (hr : 0 < r) (hq : 0 < q) (m : ℝ) :
    Real.exp (-((m^2 + q)/(2*r))) ≤ factor r m q := by
  have he : Real.exp (-(m^2/(2*r))) ≤ Real.exp (-(m^2/(2*(r+q)))) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  rw [show -((m^2 + q)/(2*r)) = -(q/(2*r)) + -(m^2/(2*r)) by ring, Real.exp_add]
  exact mul_le_mul (determinant_lower hr hq) he (Real.exp_pos _).le (Real.sqrt_nonneg _)

end Scalar

section Product

variable {I : Type*} [Fintype I]

def normal (m q x : I → ℝ) := ∏ i, gaussian (m i) (q i) (x i)
def weight (r w₀ : ℝ) (m q : I → ℝ) := w₀ * ∏ i, factor r (m i) (q i)
def tiltMean (r : ℝ) (m q : I → ℝ) := fun i => newMean r (m i) (q i)
def tiltVar (r : ℝ) (q : I → ℝ) := fun i => newVar r (q i)
def normSq (x : I → ℝ) := ∑ i, (x i)^2
def moment (m q : I → ℝ) := ∑ i, ((m i)^2 + q i)

private theorem exp_product (r : ℝ) (z : I → ℝ) :
    (∏ i, Real.exp (-(z i / (2*r)))) = Real.exp (-((∑ i, z i) / (2*r))) := by
  rw [← Real.exp_sum, sum_neg_distrib, ← sum_div]

variable {r : ℝ} {q : I → ℝ}

theorem density_identity (hr : 0 < r) (hq : ∀ i, 0 < q i) (w₀ : ℝ) (m x : I → ℝ) :
    w₀ * normal m q x * Real.exp (-(normSq x / (2*r))) =
    weight r w₀ m q * normal (tiltMean r m q) (tiltVar r q) x := by
  unfold normal normSq weight tiltMean tiltVar
  rw [← exp_product r (fun i => (x i)^2), mul_assoc, ← prod_mul_distrib,
    mul_assoc, ← prod_mul_distrib]
  refine congrArg (fun t => w₀ * t) (prod_congr rfl ?_)
  exact fun i _ => density_one hr (hq i) (m i) (x i)

theorem moment_bound (hr : 0 < r) (hq : ∀ i, 0 < q i) (m : I → ℝ) :
    moment (tiltMean r m q) (tiltVar r q) ≤ moment m q :=
  sum_le_sum (fun i _ => second_moment_le hr (hq i) (m i))

theorem weight_bound (hr : 0 < r) (hq : ∀ i, 0 < q i) (m : I → ℝ)
    {w₀ : ℝ} (hwt : 0 ≤ w₀) :
    0 ≤ weight r w₀ m q ∧ weight r w₀ m q ≤ w₀ := by
  unfold weight
  have hf (i : I) := (factor_pos hr (hq i) (m i)).le
  refine ⟨mul_nonneg hwt (prod_nonneg (fun i _ => hf i)), ?_⟩
  refine mul_le_of_le_one_right hwt ?_
  calc
    _ ≤ ∏ _i : I, (1 : ℝ) := prod_le_prod₀ (fun i _ => hf i)
      (fun i _ => factor_le_one hr (hq i) (m i))
    _ = _ := by simp

theorem weight_damping (hr : 0 < r) (hq : ∀ i, 0 < q i) (m : I → ℝ)
    {w₀ : ℝ} (hwt : w₀ ≤ 1) :
    weight r w₀ m q ≤ Real.exp (-(normSq (tiltMean r m q) / (2*r))) := by
  unfold weight normSq
  refine (mul_le_of_le_one_left (prod_nonneg (fun i _ =>
    (factor_pos hr (hq i) (m i)).le)) hwt).trans ?_
  rw [← exp_product r (fun i => (tiltMean r m q i)^2)]
  exact prod_le_prod₀ (fun i _ => (factor_pos hr (hq i) (m i)).le)
    (fun i _ => factor_upper hr (hq i) (m i))

theorem weight_lower (hr : 0 < r) (hq : ∀ i, 0 < q i) (m : I → ℝ)
    {w₀ : ℝ} (hwt : 0 ≤ w₀) :
    w₀ * (1 - moment m q / (2*r)) ≤ weight r w₀ m q := by
  unfold weight
  apply mul_le_mul_of_nonneg_left _ hwt
  calc
    _ ≤ Real.exp (-(moment m q / (2*r))) := by
      linarith [Real.add_one_le_exp (-(moment m q / (2*r)))]
    _ = ∏ i, Real.exp (-(((m i)^2 + q i)/(2*r))) :=
      (exp_product r (fun i => (m i)^2 + q i)).symm
    _ ≤ _ := prod_le_prod₀ (fun i _ => (Real.exp_pos _).le)
      (fun i _ => factor_lower hr (hq i) (m i))

theorem heavy_window (hr : 0 < r) (hq : ∀ i, 0 < q i) {m : I → ℝ}
    {d w w₀ : ℝ} (hd : 0 ≤ d) (hscale : 8*d ≤ r) (hw : 0 ≤ w)
    (hheavy : w ≤ w₀) (hm : moment m q ≤ 8*d) :
    w/2 ≤ weight r w₀ m q ∧ moment (tiltMean r m q) (tiltVar r q) ≤ 16*d := by
  have hfrac : moment m q / (2*r) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity : 0 < 2*r)]
    linarith
  constructor
  · refine le_trans ?_ (weight_lower hr hq m (hw.trans hheavy))
    nlinarith [mul_le_mul_of_nonneg_left hfrac (hw.trans hheavy)]
  · exact (moment_bound hr hq m).trans (by linarith)

theorem total_mass {A : Type*} [Fintype A] (hr : 0 < r)
    (m : A → I → ℝ) (Q : A → I → ℝ) (hq : ∀ a i, 0 < Q a i)
    (wt : A → ℝ) (hw : ∀ a, 0 ≤ wt a) (hs : ∑ a, wt a ≤ 1) :
    (∑ a, weight r (wt a) (m a) (Q a)) ≤ 1 :=
  (sum_le_sum (fun a _ => (weight_bound hr (hq a) (m a) (hw a)).2)).trans hs

end Product

section Removal

def undo (r v z : ℝ) := z / (1 - v/r)

theorem undo_exact {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (m : ℝ) :
    undo r (newVar r q) (newMean r m q) = m ∧
    undo r (newVar r q) (newVar r q) = q := by
  have h : 1 - newVar r q / r = shrink r q := by
    unfold newVar shrink
    field_simp; ring
  have ha := (shrink_pos hr hq).ne'
  unfold undo
  rw [h]
  unfold newMean newVar
  constructor <;> field_simp

/-- The estimate v passes the half-identity check. The true windowed
variance t is sufficiently close to pass a one-third check. -/
theorem check_true {r v t : ℝ} (hr : 0 < r)
    (hv : 1/2 ≤ 1 - v/r) (he : |v-t| ≤ r/6) : 1/3 ≤ 1 - t/r := by
  have hdiff : (t-v)/r ≤ 1/6 := by
    rw [div_le_iff₀ hr]
    linarith [(abs_le.mp he).1]
  rw [sub_div] at hdiff
  linarith

private theorem inverse_product_bound {r v t : ℝ}
    (hv : 1/2 ≤ 1 - v/r) (ht : 1/3 ≤ 1 - t/r) (z : ℝ) :
    |z / ((1 - v/r)*(1 - t/r))| ≤ 6*|z| := by
  have h : 1/6 ≤ (1 - v/r)*(1 - t/r) := by
    nlinarith [mul_le_mul hv ht (by norm_num) (by linarith)]
  have hp : 0 < (1 - v/r)*(1 - t/r) := by linarith
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg z)]

private theorem sub_frac {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    x/a - y/b = (x*b - y*a)/(a*b) := by field_simp

private theorem split_frac {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    x/a - y/b = (x-y)/b + (x*(b-a))/(a*b) := by field_simp; ring

theorem undo_var_error {r v t : ℝ} (_hr : 0 < r) (hv : 1/2 ≤ 1 - v/r)
    (ht : 1/3 ≤ 1 - t/r) :
    |undo r v v - undo r t t| ≤ 6 * |v-t| := by
  have ha : 0 < 1 - v/r := by linarith
  have hb : 0 < 1 - t/r := by linarith
  have hi : undo r v v - undo r t t = (v-t)/((1-v/r)*(1-t/r)) := by
    unfold undo
    rw [sub_frac ha hb v t]
    congr 1
    ring
  rw [hi]
  exact inverse_product_bound hv ht _

/-- Scalar perturbation in a shared eigenbasis, allowing erroneous
estimates of both the windowed variance and the windowed mean. -/
theorem undo_mean_error {r v t : ℝ} (hr : 0 < r) (hv : 1/2 ≤ 1 - v/r)
    (ht : 1/3 ≤ 1 - t/r) (x y : ℝ) :
    |undo r v x - undo r t y| ≤ 3 * |x-y| + 6 * |x| * |v-t| / r := by
  have ha : 0 < 1 - v/r := by linarith
  have hb : 0 < 1 - t/r := by linarith
  have hi : undo r v x - undo r t y =
      (x-y)/(1-t/r) + (x*(v-t)/r)/((1-v/r)*(1-t/r)) := by
    unfold undo
    rw [split_frac ha hb x y, show x*((1-t/r) - (1-v/r)) = x*(v-t)/r by ring]
  rw [hi]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]
    nlinarith [mul_le_mul_of_nonneg_left ht (abs_nonneg (x-y))]
  · refine (inverse_product_bound hv ht _).trans_eq ?_
    rw [abs_div, abs_mul, abs_of_pos hr]
    ring

end Removal

#print axioms density_identity
#print axioms weight_damping
#print axioms heavy_window
#print axioms total_mass
#print axioms undo_exact
#print axioms undo_var_error
#print axioms undo_mean_error


/-! ## Resolvent identities without simultaneous diagonalization

The covariance formula can also be estimated for a noncommuting pair.
Here V and T are the estimated and true windowed covariances divided by
R². The bounds on left and right multiplication are explicit, so one can
use Frobenius norm for perturbations and operator norm for the multipliers.
-/

section Resolvent

variable {A : Type*} [NormedRing A] {X Y V T : A}

theorem resolvent (hX : X * (1 - V) = 1) (hY : (1 - T) * Y = 1) :
    X - Y = X * ((V - T) * Y) := by
  calc
    X - Y = X * ((1-T)*Y) - (X*(1-V))*Y := by rw [hY, hX, mul_one, one_mul]
    _ = X * (((1-T) - (1-V))*Y) := by
      rw [sub_mul (1-T) (1-V) Y, mul_sub X ((1-T)*Y) ((1-V)*Y), mul_assoc X (1-V)]
    _ = _ := by rw [sub_sub_sub_cancel_left]

theorem inverse_stability (hX : X * (1 - V) = 1) (hY : (1 - T) * Y = 1)
    (hL : ∀ Z : A, ‖X * Z‖ ≤ 2 * ‖Z‖) (hR : ∀ Z : A, ‖Z * Y‖ ≤ 3 * ‖Z‖) :
    ‖X - Y‖ ≤ 6 * ‖V - T‖ := by
  rw [resolvent hX hY]
  linarith [hL ((V-T)*Y), hR (V-T)]

theorem covariance_stability (hX : X * (1 - V) = 1) (hX' : (1 - V) * X = 1)
    (hY : (1 - T) * Y = 1) (hL : ∀ Z : A, ‖X * Z‖ ≤ 2 * ‖Z‖)
    (hR : ∀ Z : A, ‖Z * Y‖ ≤ 3 * ‖Z‖) :
    ‖V * X - T * Y‖ ≤ 6 * ‖V - T‖ := by
  have idX : V * X = X - 1 := by
    rw [sub_mul, one_mul] at hX'
    calc
      _ = X - (X - V * X) := (sub_sub_cancel X (V * X)).symm
      _ = _ := by rw [hX']
  have idY : T * Y = Y - 1 := by
    have h := hY
    rw [sub_mul, one_mul] at h
    calc
      _ = Y - (Y - T * Y) := (sub_sub_cancel Y (T * Y)).symm
      _ = _ := by rw [h]
  rw [idX, idY, sub_sub_sub_cancel_right]
  exact inverse_stability hX hY hL hR

theorem mean_stability {E : Type*} [NormedAddCommGroup E] [Module A E]
    (hX : X * (1 - V) = 1) (hY : (1 - T) * Y = 1)
    (hL : ∀ Z : A, ‖X * Z‖ ≤ 2 * ‖Z‖) (hR : ∀ Z : A, ‖Z * Y‖ ≤ 3 * ‖Z‖)
    (hmul : ∀ Z : A, ∀ z : E, ‖Z • z‖ ≤ ‖Z‖ * ‖z‖)
    (hy : ∀ z : E, ‖Y • z‖ ≤ 3 * ‖z‖) (x y : E) :
    ‖X • x - Y • y‖ ≤ 6 * ‖V - T‖ * ‖x‖ + 3 * ‖x - y‖ := by
  have hi : X • x - Y • y = (X - Y) • x + Y • (x - y) := by
    rw [sub_smul, smul_sub, sub_add_sub_cancel]
  rw [hi]
  exact (norm_add_le _ _).trans (add_le_add
    ((hmul _ _).trans (mul_le_mul_of_nonneg_right (inverse_stability hX hY hL hR)
      (norm_nonneg _))) (hy _))

end Resolvent

#print axioms covariance_stability
#print axioms mean_stability

end GMM.Window
end
end PartWindow


/-! ## WindowScale -/
section PartWindowScale


noncomputable section

namespace GMM.Window

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {A : Type*} [NormedRing A] {X Y V T : A}

/-- The estimate passes the mean norm filter. V and T are the two
windowed covariances divided by R² = B²⁰, so the covariance terms in the
input and output distances carry the compensating factor B²⁰. -/
theorem removal_tolerance {E : Type*} [NormedAddCommGroup E] [Module A E]
    (hX : X * (1 - V) = 1) (hX' : (1 - V) * X = 1) (hY : (1 - T) * Y = 1)
    (hL : ∀ Z : A, ‖X * Z‖ ≤ 2 * ‖Z‖) (hR : ∀ Z : A, ‖Z * Y‖ ≤ 3 * ‖Z‖)
    (hmul : ∀ Z : A, ∀ z : E, ‖Z • z‖ ≤ ‖Z‖ * ‖z‖)
    (hy : ∀ z : E, ‖Y • z‖ ≤ 3 * ‖z‖)
    {B : ℝ} (hb : 16 ≤ B) {x y : E} (hx : ‖x‖ ≤ B^40)
    (hD : ‖x - y‖ + B^20 * ‖V - T‖ ≤ 1 / B^370) :
    ‖X • x - Y • y‖ + B^20 * ‖V * X - T * Y‖ ≤ 1 / B^300 := by
  have h0 : 0 < B := by linarith
  have h1 : 1 ≤ B := by linarith
  have h50 : 12 ≤ B^50 :=
    (show (12 : ℝ) ≤ B^1 by rw [pow_one]; linarith).trans
      (pow_le_pow_right₀ h1 (by decide))
  have hcov := covariance_stability hX hX' hY hL hR
  have hmean := mean_stability hX hY hL hR hmul hy x y
  calc
    _ ≤ 6 * ‖V - T‖ * B^40 + 3 * ‖x - y‖ + B^20 * (6 * ‖V - T‖) :=
      add_le_add (hmean.trans (add_le_add (mul_le_mul_of_nonneg_left hx
        (by positivity)) le_rfl)) (mul_le_mul_of_nonneg_left hcov (by positivity))
    _ ≤ (1 / B^370) * (6 * B^20 + 6) := by
      have h := mul_le_mul_of_nonneg_right hD (show 0 ≤ 6 * B^20 + 6 by positivity)
      linarith [norm_nonneg (x-y), show 0 ≤ ‖x-y‖ * B^20 by positivity]
    _ ≤ (1 / B^370) * (12 * B^20) := mul_le_mul_of_nonneg_left
      (by linarith [one_le_pow₀ h1 (n := 20)]) (by positivity)
    _ = 12 / B^350 := by field_simp
    _ ≤ B^50 / B^350 := div_le_div_of_nonneg_right h50 (by positivity)
    _ = 1 / B^300 := by field_simp

private theorem lower_perturb {F : Type*} [NormedAddCommGroup F] {u v z : F}
    (h : ‖z‖ ≤ 2 * ‖u‖) (he : ‖u - v‖ ≤ 1 / 6 * ‖z‖) : ‖z‖ ≤ 3 * ‖v‖ := by
  have hu : ‖u‖ ≤ ‖u - v‖ + ‖v‖ := by simpa using norm_add_le (u - v) v
  linarith

/-- Express the estimate's half-identity check as lower bounds on
vectors, columns and rows. The corresponding bounds on the true inverse
follow from perturbation, even when the two covariances do not commute. -/
theorem removal_of_check {E : Type*} [NormedAddCommGroup E] [Module A E]
    (hX : X * (1 - V) = 1) (hX' : (1 - V) * X = 1)
    (hY : (1 - T) * Y = 1) (hY' : Y * (1 - T) = 1)
    (hcol : ∀ Z : A, ‖Z‖ ≤ 2 * ‖(1 - V) * Z‖)
    (hrow : ∀ Z : A, ‖Z‖ ≤ 2 * ‖Z * (1 - V)‖)
    (hvec : ∀ z : E, ‖z‖ ≤ 2 * ‖(1 - V) • z‖)
    (hmul : ∀ Z : A, ∀ z : E, ‖Z • z‖ ≤ ‖Z‖ * ‖z‖)
    {B : ℝ} (hb : 16 ≤ B) {x y : E} (hx : ‖x‖ ≤ B^40)
    (hD : ‖x - y‖ + B^20 * ‖V - T‖ ≤ 1 / B^370) :
    ‖X • x - Y • y‖ + B^20 * ‖V * X - T * Y‖ ≤ 1 / B^300 := by
  have h1 : 1 ≤ B := by linarith
  have h370 : 6 ≤ B^370 :=
    (show (6 : ℝ) ≤ B^1 by rw [pow_one]; linarith).trans
      (pow_le_pow_right₀ h1 (by decide))
  have he : ‖T - V‖ ≤ 1 / 6 := by
    rw [norm_sub_rev]
    calc
      _ ≤ B^20 * ‖V - T‖ := le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h1)
      _ ≤ 1 / B^370 := by linarith [norm_nonneg (x-y)]
      _ ≤ 1 / 6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h370
  have hL (Z : A) : ‖X * Z‖ ≤ 2 * ‖Z‖ := by
    simpa only [← mul_assoc, hX', one_mul] using hcol (X * Z)
  have hR' (Z : A) : ‖Z‖ ≤ 3 * ‖Z * (1 - T)‖ := by
    apply lower_perturb (hrow Z)
    rw [← mul_sub, sub_sub_sub_cancel_left, mul_comm (1 / 6 : ℝ)]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  have hR (Z : A) : ‖Z * Y‖ ≤ 3 * ‖Z‖ := by
    simpa only [mul_assoc, hY', mul_one] using hR' (Z * Y)
  have hy' (z : E) : ‖z‖ ≤ 3 * ‖(1 - T) • z‖ := by
    apply lower_perturb (hvec z)
    rw [← sub_smul, sub_sub_sub_cancel_left]
    exact (hmul _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  have hy (z : E) : ‖Y • z‖ ≤ 3 * ‖z‖ := by
    simpa only [← mul_smul, hY, one_smul] using hy' (Y • z)
  exact removal_tolerance hX hX' hY hL hR hmul hy hb hx hD

/-- Here S is the original covariance divided by R², m the original
mean, and W the Gaussian contraction (1+S)⁻¹. This form compares the
result of the inverse map directly with the original parameters. -/
theorem recovery {E : Type*} [NormedAddCommGroup E] [Module A E] {W S : A}
    (hW : (1 + S) * W = 1) (hW' : W * (1 + S) = 1)
    (hX : X * (1 - V) = 1) (hX' : (1 - V) * X = 1)
    (hcol : ∀ Z : A, ‖Z‖ ≤ 2 * ‖(1 - V) * Z‖)
    (hrow : ∀ Z : A, ‖Z‖ ≤ 2 * ‖Z * (1 - V)‖)
    (hvec : ∀ z : E, ‖z‖ ≤ 2 * ‖(1 - V) • z‖)
    (hmul : ∀ Z : A, ∀ z : E, ‖Z • z‖ ≤ ‖Z‖ * ‖z‖)
    {B : ℝ} (hb : 16 ≤ B) {x m : E} (hx : ‖x‖ ≤ B^40)
    (hD : ‖x - W • m‖ + B^20 * ‖V - S * W‖ ≤ 1 / B^370) :
    ‖X • x - m‖ + B^20 * ‖V * X - S‖ ≤ 1 / B^300 := by
  have h : 1 - S * W = W := by
    have he := hW
    rw [add_mul, one_mul] at he
    exact sub_eq_iff_eq_add.mpr he.symm
  have hY : (1 - S * W) * (1 + S) = 1 := by rw [h, hW']
  have hY' : (1 + S) * (1 - S * W) = 1 := by rw [h, hW]
  have hr := removal_of_check hX hX' hY hY' hcol hrow hvec hmul hb hx hD
  rw [← mul_smul, hW, one_smul, mul_assoc S W, hW', mul_one] at hr
  exact hr

#print axioms recovery
#print axioms removal_tolerance
#print axioms removal_of_check

end GMM.Window
end
end PartWindowScale


/-! ## Interpolation -/
section PartInterpolation










/-!
A common-time case of cut interpolation. The proof constructs the interpolant by
recursively dropping one constraint, allowing nodes to repeat. Repetitions impose
higher order vanishing. Operations are performed on the polynomial *before*
applying the heat operator, via a commutation identity.
-/

noncomputable section
namespace GMM.Interpolation
open Polynomial Finset
local notation "P" => Polynomial ℝ
local notation "D" => (Polynomial.derivative (R := ℝ) : P → P)

private lemma iter_sub (j : ℕ) (p q : P) : D^[j] (p - q) = D^[j] p - D^[j] q := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply', ih, map_sub]

private lemma iter_xmul (j : ℕ) (p : P) :
    D^[j+1] (X * p) = X * D^[j+1] p + C ((j:ℝ)+1) * D^[j] p := by
  induction j with
  | zero => simp [Polynomial.derivative_mul, add_comm]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_add, derivative_mul, derivative_X,
        derivative_C_mul, Function.iterate_succ_apply' _ (j+1) p,
        ← Function.iterate_succ_apply' D j p]
    simp only [Nat.cast_succ, map_add, map_one]
    ring

/-- Taylor heat flow with a fixed truncation depth. At depth at least the degree
the omitted derivatives all vanish. -/
def heat (t : ℝ) (n : ℕ) (p : P) : P :=
  ∑ j ∈ range (n+1), C ((t/2)^j / (j.factorial:ℝ)) * D^[2*j] p

theorem heat_sub (t : ℝ) (n : ℕ) (p q : P) :
    heat t n (p-q) = heat t n p - heat t n q := by
  simp only [heat, iter_sub, mul_sub, sum_sub_distrib]

theorem heat_cmul (t a : ℝ) (n : ℕ) (p : P) :
    heat t n (C a * p) = C a * heat t n p := by
  unfold heat
  rw [Finset.mul_sum]
  simp_rw [iterate_derivative_C_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

@[simp] theorem heat_one (t : ℝ) (n : ℕ) : heat t n 1 = 1 := by
  unfold heat
  have hz (j : ℕ) : D^[2*(j+1)] 1 = 0 :=
    Polynomial.iterate_derivative_one (by omega)
  rw [sum_range_succ']
  simp [hz]

@[simp] theorem heat_zero (t : ℝ) (n : ℕ) : heat t n 0 = 0 := by
  simpa using heat_sub t n 1 1

private lemma heat_term (t : ℝ) (j : ℕ) :
    (t/2)^(j+1) / ((j+1).factorial:ℝ) * (((2*j+1:ℕ):ℝ) + 1) =
    t * ((t/2)^j / (j.factorial:ℝ)) := by
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  have hj : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp
  ring

theorem heat_xmul (t : ℝ) (n : ℕ) (p : P) :
    heat t (n+1) (X*p) = X*heat t (n+1) p + C t*heat t n (D p) := by
  let c (j : ℕ) := C ((t/2)^j / (j.factorial:ℝ))
  have hc : c 0 = 1 := by simp [c]
  have step (j : ℕ) :
      c (j+1) * D^[2*(j+1)] (X*p) =
      X * (c (j+1) * D^[2*(j+1)] p) + C t * (c j * D^[2*j] (D p)) := by
    have hmul : c (j+1) * C (((2*j+1:ℕ):ℝ) + 1) = C t * c j := by
      unfold c
      rw [← map_mul, heat_term, map_mul]
    rw [show 2*(j+1) = (2*j+1)+1 by omega, iter_xmul, mul_add,
        ← mul_assoc _ (C _) _, hmul, Function.iterate_succ_apply _ (2*j) p]
    ring
  change (∑ j ∈ range ((n+1)+1), c j * D^[2*j] (X*p)) =
    X * (∑ j ∈ range ((n+1)+1), c j * D^[2*j] p) +
    C t * (∑ j ∈ range (n+1), c j * D^[2*j] (D p))
  rw [sum_range_succ' (n := n+1), sum_range_succ' (n := n+1)]
  simp_rw [step]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [hc, Nat.mul_zero, Function.iterate_zero_apply, one_mul]
  ring

theorem heat_stable (t : ℝ) (n : ℕ) {p : P} (hp : p.natDegree ≤ n) :
    heat t (n+1) p = heat t n p := by
  unfold heat
  rw [Finset.sum_range_succ, iterate_derivative_eq_zero (p := p) (x := 2*(n+1)) (by omega), mul_zero, add_zero]

def ladder (t a : ℝ) (p : P) : P := (X*p - C a * p) - C t * D p

theorem heat_ladder (t a : ℝ) (n : ℕ) {p : P} (hp : p.natDegree ≤ n) :
    heat t (n+1) (ladder t a p) = (X-C a) * heat t n p := by
  have hd : (D p).natDegree ≤ n := le_trans (natDegree_derivative_le p) (by omega)
  rw [ladder, heat_sub, heat_sub, heat_cmul, heat_cmul, heat_xmul,
    heat_stable _ _ hp, heat_stable _ _ hd]
  ring

private lemma degree_cmul (a : ℝ) (p : P) : (C a * p).natDegree ≤ p.natDegree :=
  (natDegree_mul_le (p := C a) (q := p)).trans (by simp)

private lemma degree_ladder (t a : ℝ) (n : ℕ) {p : P} (hp : p.natDegree ≤ n) :
    (ladder t a p).natDegree ≤ n+1 := by
  have hd : (D p).natDegree ≤ n := le_trans (natDegree_derivative_le p) (by omega)
  exact (natDegree_sub_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le
      ((natDegree_mul_le (p := (X : P)) (q := p)).trans (by rw [natDegree_X]; omega))
      ((degree_cmul a p).trans (by omega))))
    ((degree_cmul t (D p)).trans (by omega)))

/-- Blend two subproblems by dropping the constraint at a and b respectively. -/
def blend (t a b : ℝ) (p q : P) : P :=
  C ((b-a)⁻¹) * (ladder t a p - ladder t b q)

theorem heat_blend (t a b : ℝ) (n : ℕ) {p q : P} (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) :
    heat t (n+1) (blend t a b p q) = C ((b-a)⁻¹) *
      ((X-C a)*heat t n p - (X-C b)*heat t n q) := by
  rw [blend, heat_cmul, heat_sub, heat_ladder _ _ _ hp, heat_ladder _ _ _ hq]

private lemma degree_blend (t a b : ℝ) (n : ℕ) {p q : P} (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) : (blend t a b p q).natDegree ≤ n+1 :=
  (degree_cmul _ _).trans ((natDegree_sub_le _ _).trans
    (max_le (degree_ladder _ _ _ hp) (degree_ladder _ _ _ hq)))

/-- A per-coefficient bound. -/
def Small (p : P) (M : ℝ) : Prop := ∀ i, |p.coeff i| ≤ M

private lemma small_ladder {p : P} {M t : ℝ} {n : ℕ} (a : ℝ)
    (ht : |t| ≤ 1) (hp : p.natDegree ≤ n) (hM : Small p M) :
    Small (ladder t a p) ((1+|a|+(n:ℝ))*M) := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  intro i
  have hX : |(X*p).coeff i| ≤ M := by
    cases i with
    | zero => simpa [coeff_X_mul_zero] using hm
    | succ i => simpa [coeff_X_mul] using hM i
  have hd : |(D p).coeff i| ≤ (n:ℝ)*M := by
    rw [coeff_derivative, abs_mul]
    by_cases hi : i+1 ≤ n
    · have hcast : |(i:ℝ)+1| ≤ n := by
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast hi
      simpa [Nat.cast_add, Nat.cast_one, mul_comm] using
        mul_le_mul hcast (hM (i+1)) (abs_nonneg _) (by positivity)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]
      simp only [zero_mul]
      positivity
  rw [ladder, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul]
  calc
    _ ≤ |(X*p).coeff i| + |a*p.coeff i| + |t*(D p).coeff i| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ M + |a| *M + 1*((n:ℝ)*M) := by
      rw [abs_mul, abs_mul]
      exact add_le_add (add_le_add hX (mul_le_mul_of_nonneg_left (hM i) (abs_nonneg _)))
        (mul_le_mul ht hd (abs_nonneg _) (by norm_num))
    _ = _ := by ring

private lemma small_blend {p q : P} {M t a b Δ : ℝ} {n N : ℕ}
    (ht : |t| ≤ 1) (ha : |a| ≤ 1) (hΔ : 0 < Δ) (h1 : Δ ≤ 1)
    (hab : Δ ≤ |b-a|) (hn : n ≤ N)
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (hMp : Small p M) (hMq : Small q M) :
    Small (blend t a b p q) (((5+2*(N:ℝ))/Δ)*M) := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (hMp 0)
  have hd : 0 < |b-a| := hΔ.trans_le hab
  have hb : |b| ≤ |b-a| + |a| := by simpa using abs_add_le (b-a) a
  have hn' : (n:ℝ) ≤ N := by exact_mod_cast hn
  have bound : |b-a|⁻¹ * ((1 + |a| + n) + (1 + |b| + n)) ≤ (5+2*(N:ℝ))/Δ := by
    rw [inv_mul_eq_div, div_le_div_iff₀ hd hΔ]
    nlinarith [mul_le_mul_of_nonneg_left h1 hd.le, mul_le_mul_of_nonneg_right hb hΔ.le, mul_le_mul_of_nonneg_right ha hΔ.le,
      mul_le_mul_of_nonneg_right hn' hΔ.le, mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg (α := ℝ) N)]
  intro i
  rw [blend, coeff_C_mul, coeff_sub, abs_mul, abs_inv]
  calc
    _ ≤ |b-a|⁻¹ * (((1+|a|+n)*M)+((1+|b|+n)*M)) :=
      mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
        (small_ladder a ht hp hMp i) (small_ladder b ht hq hMq i))) (by positivity)
    _ ≤ _ := by rw [← add_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right bound hm

def factors : List ℝ → P
  | [] => 1
  | x :: xs => (X - C x) * factors xs

private lemma join_one {a b : ℝ} {u v w : P} (hab : 0 < |b-a|)
    (hp : w ∣ u-1) (hq : (X-C a) * w ∣ v-1) :
    (X-C a) * w ∣ C ((b-a)⁻¹) * ((X-C a)*u - (X-C b)*v) - 1 := by
  have hinv : C ((b-a)⁻¹) * (C b - C a) = (1 : P) := by
    rw [← map_sub, ← map_mul, inv_mul_cancel₀ (abs_pos.mp hab), map_one]
  have h : C ((b-a)⁻¹) * ((X-C a)*u - (X-C b)*v) - 1 =
      C ((b-a)⁻¹) * ((X-C a)*(u-1) - (X-C b)*(v-1)) := by
    linear_combination hinv
  rw [h]
  exact dvd_mul_of_dvd_right (dvd_sub (mul_dvd_mul_left _ hp) (dvd_mul_of_dvd_right hq _)) _

private lemma join_zero {a b : ℝ} {u v w : P}
    (hp : (X-C b)*w ∣ u) (hq : w ∣ v) :
    (X-C b)*w ∣ C ((b-a)⁻¹) * ((X-C a)*u - (X-C b)*v) :=
  dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right hp _) (mul_dvd_mul_left _ hq)) _

/-- Quantitative common-time interpolation with arbitrary multiplicities.
No lower bound on same-label separation is required, even for zero-labelled
nodes of arbitrarily large magnitude. -/
theorem commonTime {t Δ : ℝ} (ht : |t| ≤ 1) (hΔ : 0 < Δ) (h1 : Δ ≤ 1)
    (N n : ℕ) (A B : List ℝ) (hn : n ≤ N) (hlen : A.length + B.length ≤ n+1)
    (ha : ∀ a ∈ A, |a| ≤ 1) (hab : ∀ a ∈ A, ∀ b ∈ B, Δ ≤ |b-a|) :
    ∃ p : P, p.natDegree ≤ n ∧ Small p (((5+2*(N:ℝ))/Δ)^n) ∧
      factors A ∣ heat t n p - 1 ∧ factors B ∣ heat t n p := by
  have hM : 1 ≤ (5 + 2*(N:ℝ)) / Δ := by
    rw [le_div_iff₀ hΔ]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have nilA : ∀ (j : ℕ) (bs : List ℝ), ∃ p : P, p.natDegree ≤ j ∧
      Small p (((5+2*(N:ℝ))/Δ)^j) ∧ factors [] ∣ heat t j p - 1 ∧ factors bs ∣ heat t j p := by
    intro j bs
    refine ⟨0, by simp, ?_, by simp [factors], by simp⟩
    intro i
    simp only [coeff_zero, abs_zero]
    positivity
  have nilB : ∀ (j : ℕ) (as' : List ℝ), ∃ p : P, p.natDegree ≤ j ∧
      Small p (((5+2*(N:ℝ))/Δ)^j) ∧ factors as' ∣ heat t j p - 1 ∧ factors [] ∣ heat t j p := by
    intro j as'
    refine ⟨1, by simp, ?_, by simp, by simp [factors]⟩
    intro i
    refine le_trans ?_ (one_le_pow₀ hM)
    cases i <;> simp [Polynomial.coeff_one]
  induction n generalizing A B with
  | zero =>
    cases A with
    | nil => exact nilA _ _
    | cons a A =>
      cases B with
      | nil => exact nilB _ _
      | cons b B => simp only [List.length_cons] at hlen; omega
  | succ n ih =>
    cases A with
    | nil => exact nilA _ _
    | cons a A =>
      cases B with
      | nil => exact nilB _ _
      | cons b B =>
        simp only [List.length_cons] at hlen
        have hpA : ∀ a ∈ A, |a| ≤ 1 := fun x hx => ha x (List.mem_cons_of_mem _ hx)
        have hpAB : ∀ x ∈ A, ∀ y ∈ b::B, Δ ≤ |y-x| :=
          fun x hx => hab x (List.mem_cons_of_mem _ hx)
        have hqAB : ∀ x ∈ a::A, ∀ y ∈ B, Δ ≤ |y-x| :=
          fun x hx y hy => hab x hx y (List.mem_cons_of_mem _ hy)
        obtain ⟨p,hp,hMp,hp1,hp0⟩ := ih A (b::B) (by omega)
          (by simp only [List.length_cons]; omega) hpA hpAB
        obtain ⟨q,hq,hMq,hq1,hq0⟩ := ih (a::A) B (by omega)
          (by simp only [List.length_cons]; omega) ha hqAB
        have hdist := hab a (by simp) b (by simp)
        refine ⟨blend t a b p q, degree_blend t a b n hp hq, ?_, ?_⟩
        · rw [pow_succ']
          exact small_blend ht (ha a (by simp)) hΔ h1 hdist (by omega) hp hq hMp hMq
        · rw [heat_blend _ _ _ _ hp hq]
          simp only [factors]
          rw [factors] at hp0 hq1
          exact ⟨join_one (hΔ.trans_le hdist) hp1 hq1, join_zero hp0 hq0⟩

/-- The finite heat polynomial, with all terms up to the polynomial's degree. -/
def W (t : ℝ) (p : P) := heat t p.natDegree p

lemma W_eq_heat {p : P} (t : ℝ) {n : ℕ} (hp : p.natDegree ≤ n) :
    W t p = heat t n p := by
  induction n, hp using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [heat_stable _ _ hn, ih]

def coeffNorm (p : P) : ℝ := ∑ i ∈ range (p.natDegree+1), |p.coeff i|

lemma coeffNorm_le {p : P} {M : ℝ} {n : ℕ} (hp : p.natDegree ≤ n) (hM : Small p M) :
    coeffNorm p ≤ ((n:ℝ)+1) * M := by
  have h0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  unfold coeffNorm
  calc
    _ ≤ ∑ _i ∈ range (p.natDegree+1), M := sum_le_sum fun i _ => hM i
    _ = ((p.natDegree:ℝ)+1)*M := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hp) h0

lemma factor_of_mem {a : ℝ} {xs : List ℝ} (ha : a ∈ xs) : X - C a ∣ factors xs := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rw [factors]
    rcases List.mem_cons.mp ha with h | h
    · subst a
      exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

lemma eval_label {p : P} {a c : ℝ} {xs : List ℝ} (ha : a ∈ xs)
    (hp : factors xs ∣ p-C c) : p.eval a = c := by
  obtain ⟨q, hq⟩ := (factor_of_mem ha).trans hp
  have h := congrArg (Polynomial.eval a) hq
  simpa [Polynomial.eval_sub, Polynomial.eval_mul, sub_eq_zero] using h

lemma derivative_label {p : P} {a c : ℝ} {xs ys : List ℝ}
    (hx : a ∈ xs) (hy : a ∈ ys) (hp : factors (xs ++ ys) ∣ p-C c) : (D p).eval a = 0 := by
  have hmul : factors (xs ++ ys) = factors xs * factors ys := by
    clear hp hx
    induction xs with
    | nil => simp [factors]
    | cons x xs ih => simp [factors, ih, mul_assoc]
  rw [hmul] at hp
  obtain ⟨q,hq⟩ := (mul_dvd_mul (factor_of_mem hx) (factor_of_mem hy)).trans hp
  have h := congrArg (fun r : P => (D r).eval a) hq
  simpa [Polynomial.eval_sub, Polynomial.eval_mul, derivative_mul] using h

/-- Common-time cut interpolant with coefficient ℓ¹ control. For s nodes,
take n = 2s−2 and repeat every node except the designated exception once. -/
theorem cut_common_time {t Δ : ℝ} (ht : |t| ≤ 1) (hΔ : 0 < Δ) (h1 : Δ ≤ 1)
    (n : ℕ) (A B : List ℝ) (hlen : A.length + B.length ≤ n+1)
    (ha : ∀ a ∈ A, |a| ≤ 1) (hab : ∀ a ∈ A, ∀ b ∈ B, Δ ≤ |b-a|) :
    ∃ p : P, p.natDegree ≤ n ∧ coeffNorm p ≤ ((n:ℝ)+1)*(((5+2*(n:ℝ))/Δ)^n) ∧
      factors A ∣ W t p - 1 ∧ factors B ∣ W t p ∧
      (∀ a ∈ A, (W t p).eval a = 1) ∧ (∀ b ∈ B, (W t p).eval b = 0) := by
  obtain ⟨p,hp,hM,hA,hB⟩ := commonTime ht hΔ h1 n n A B le_rfl hlen ha hab
  rw [← W_eq_heat t hp] at hA hB
  refine ⟨p,hp,coeffNorm_le hp hM,hA,hB,?_,?_⟩
  · intro a ha'
    exact eval_label (p := W t p) (c := 1) ha' (by simpa using hA)
  · intro b hb'
    exact eval_label (p := W t p) (c := 0) hb' (by simpa using hB)

#print axioms GMM.Interpolation.cut_common_time
#print axioms GMM.Interpolation.derivative_label

end GMM.Interpolation
end
end PartInterpolation


/-! ## MixedTime -/
section PartMixedTime











/-!
Mixed times. We separate the analytic statement about a single root collision
from the finite counting and linear algebra. The collision inequalities are
hypotheses of the mixed-time theorem.
-/

noncomputable section
namespace GMM.MixedTime
open Polynomial Finset GMM.Interpolation
local notation "Poly" => Polynomial ℝ

/-- Sum simultaneous losses once per distinct time. The terminal credit can
be one root at the exceptional point, or a count at the next boundary. -/
theorem sweep {ι : Type*} (f : ι → ℝ) (R : ℝ → ℕ) (z : ℝ) (credit : ℕ)
    (S : Finset ι) (start : ℝ) (hi : ∀ i ∈ S, f i ≤ z)
    (step : ∀ U ⊆ S, ∀ a t b : ℝ, start ≤ a → a < t → t < b → b ≤ z →
      (∀ i ∈ U, f i = t) → 2 * U.card + R b ≤ R a)
    (last : ∀ U ⊆ S, ∀ a : ℝ, start ≤ a → a < z →
      (∀ i ∈ U, f i = z) → 2 * U.card + credit ≤ R a)
    (ha : start < z) (lo : ∀ i ∈ S, start < f i) :
    2 * S.card + credit ≤ R start := by
  classical
  suffices ∀ n, ∀ V ⊆ S, V.card ≤ n → ∀ b, start ≤ b → b < z → (∀ i ∈ V, b < f i) →
      2 * V.card + credit ≤ R b from this S.card S (Subset.refl _) le_rfl start le_rfl ha lo
  intro n
  induction n with
  | zero =>
    intro V hV hcard b hsb hb _
    exact last V hV b hsb hb (fun i h => by
      have := card_pos.mpr (show V.Nonempty from ⟨i,h⟩)
      omega)
  | succ n ih =>
    intro V hV hcard b hsb hb hlo
    by_cases hall : ∀ i ∈ V, f i = z
    · exact last V hV b hsb hb hall
    push Not at hall
    obtain ⟨i,hiV,hiz⟩ := hall
    obtain ⟨j,hj,hmin⟩ := V.exists_min_image f ⟨i,hiV⟩
    have hjz : f j < z := (hmin i hiV).trans_lt (lt_of_le_of_ne (hi i (hV hiV)) hiz)
    let U := V.filter (fun k => f k = f j)
    let T := V.filter (fun k => ¬ f k = f j)
    have hU : U ⊆ V := filter_subset _ _
    have hT : T ⊆ V := filter_subset _ _
    have hpos : 0 < U.card := card_pos.mpr ⟨j, mem_filter.mpr ⟨hj,rfl⟩⟩
    have hc : U.card + T.card = V.card := card_filter_add_card_filter_not _
    have hgap : ∃ c : ℝ, f j < c ∧ c < z ∧ ∀ k ∈ T, c < f k := by
      by_cases ht : T.Nonempty
      · obtain ⟨k,hk,hkmin⟩ := T.exists_min_image f ht
        have hjk := lt_of_le_of_ne (hmin k (hT hk)) (Ne.symm (mem_filter.mp hk).2)
        obtain ⟨c,hjc,hck⟩ := exists_between hjk
        exact ⟨c,hjc,hck.trans_le (hi k (hV (hT hk))),fun l hl => hck.trans_le (hkmin l hl)⟩
      · obtain ⟨c,hjc,hcz⟩ := exists_between hjz
        exact ⟨c,hjc,hcz,fun k hk => (ht ⟨k,hk⟩).elim⟩
    obtain ⟨c,hjc,hcz,hcl⟩ := hgap
    have first := step U (hU.trans hV) b (f j) c hsb (hlo j hj) hjc hcz.le
      (fun k hk => (mem_filter.mp hk).2)
    have rest := ih T (hT.trans hV) (by omega) c (hsb.trans ((hlo j hj).trans hjc).le) hcz hcl
    omega

private theorem degree_iter (p : Poly) (j : ℕ) :
    ((derivative (R := ℝ) : Poly → Poly)^[j] p).natDegree ≤ p.natDegree - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (natDegree_derivative_le _).trans (by omega)

/-- Heat flow preserves the coefficient at the highest degree and cannot
introduce a higher monomial. -/
theorem heat_top (p : Poly) (t : ℝ) (n : ℕ) :
    (heat t n p).natDegree ≤ p.natDegree ∧
    (heat t n p).coeff p.natDegree = p.coeff p.natDegree := by
  induction n with
  | zero => simp [heat]
  | succ n ih =>
    let q := (derivative (R := ℝ) : Poly → Poly)^[2*(n+1)] p
    have hq : q.natDegree ≤ p.natDegree - 2*(n+1) := degree_iter _ _
    have hz : q.coeff p.natDegree = 0 := by
      by_cases hn : p.natDegree = 0
      · have hzero : q = 0 := iterate_derivative_eq_zero (p := p) (x := 2*(n+1)) (by omega)
        simp [hzero]
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    unfold heat
    rw [sum_range_succ]
    constructor
    · exact (natDegree_add_le _ _).trans (max_le ih.1
        (natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact hq.trans (Nat.sub_le _ _))))
    · rw [coeff_add, coeff_C_mul, hz, mul_zero, add_zero]
      exact ih.2

theorem W_ne_zero {p : Poly} (hp : p ≠ 0) (t : ℝ) : W t p ≠ 0 := by
  intro hz
  have h := (heat_top p t p.natDegree).2
  change (W t p).coeff _ = _ at h
  rw [hz, coeff_zero, coeff_natDegree] at h
  exact (leadingCoeff_ne_zero.mpr hp) h.symm

/-- Distinct real roots, including roots with even multiplicity. -/
def rootsAt (p : Poly) (t : ℝ) : ℕ := (W t p).roots.toFinset.card

theorem rootsAt_bound (p : Poly) (t : ℝ) : rootsAt p t ≤ p.natDegree :=
  (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (heat_top p t p.natDegree).1)

/-- Analytic input for a single time. At every double or higher root, at
least two roots have disappeared by b and at least one by the collision
time t itself. U need only be a subset of the collision sites. -/
def CollisionLaw (p : Poly) : Prop :=
  ∀ (U : Finset ℝ) (a t b : ℝ), a < t → t < b →
    (∀ x ∈ U, (W t p).eval x = 0 ∧ (derivative (W t p)).eval x = 0) →
    2 * U.card + rootsAt p b ≤ rootsAt p a ∧ U.card + rootsAt p t ≤ rootsAt p a

theorem count_nodes {n : ℕ} (x t : Fin n → ℝ) (y z : ℝ)
    (hd : Function.Injective (fun i => (x i, t i)))
    (he : ∀ i, (x i, t i) ≠ (y,z)) (ht : ∀ i, t i ≤ z)
    {p : Poly} (hp : p ≠ 0) (law : CollisionLaw p)
    (hv : ∀ i, (W (t i) p).eval (x i) = 0)
    (hs : ∀ i, (derivative (W (t i) p)).eval (x i) = 0)
    (hy : (W z p).eval y = 0) : 2 * n + 1 ≤ p.natDegree := by
  classical
  have sites (I : Finset (Fin n)) (u : ℝ) (hu : ∀ i ∈ I, t i = u) :
      (I.image x).card = I.card ∧
      ∀ a ∈ I.image x, (W u p).eval a = 0 ∧ (derivative (W u p)).eval a = 0 := by
    constructor
    · apply card_image_of_injOn
      intro i hi j hj hij
      exact hd (Prod.ext hij ((hu i hi).trans (hu j hj).symm))
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      rw [← hu i hi]
      exact ⟨hv i,hs i⟩
  obtain ⟨v,hv',hm⟩ := (insert z (univ.image t)).exists_min_image id (by exact ⟨z,mem_insert_self _ _⟩)
  have ha : v-1 < z := (sub_lt_self _ zero_lt_one).trans_le (hm z (mem_insert_self _ _))
  have low (i : Fin n) (_ : i ∈ univ) : v - 1 < t i :=
    (sub_lt_self _ zero_lt_one).trans_le (hm _ (mem_insert_of_mem (mem_image_of_mem t (mem_univ i))))
  have hcount : 2 * (univ : Finset (Fin n)).card + 1 ≤ rootsAt p (v-1) := by
    refine sweep t (rootsAt p) z 1 univ (v-1) (fun i _ => ht i) ?_ ?_ ha low
    · intro I _ a u b _ hau hub _ hu
      obtain ⟨hcard,hmult⟩ := sites I u hu
      rw [← hcard]
      exact (law _ a u b hau hub hmult).1
    · intro I _ a _ haz hu
      obtain ⟨hcard,hmult⟩ := sites I z hu
      have hnev : y ∉ I.image x := by
        intro h
        obtain ⟨i,hi,hiy⟩ := mem_image.mp h
        exact he i (Prod.ext hiy (hu i hi))
      have hsubset : insert y (I.image x) ⊆ (W z p).roots.toFinset := by
        intro r hr
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (W_ne_zero hp z)]
        rcases mem_insert.mp hr with rfl | hr
        · exact hy
        · exact (hmult r hr).1
      have hroot : (I.image x).card + 1 ≤ rootsAt p z := by
        rw [← card_insert_of_notMem hnev]
        exact card_le_card hsubset
      have hleft := (law _ a z (z+1) haz (by linarith) hmult).2
      omega
  simpa using hcount.trans (rootsAt_bound _ _)

private theorem W_add (p q : Poly) (t : ℝ) : W t (p+q) = W t p + W t q := by
  let m := max p.natDegree q.natDegree
  rw [W_eq_heat t (n := m) (natDegree_add_le p q), W_eq_heat t (p := p) (le_max_left _ q.natDegree),
      W_eq_heat t (p := q) (le_max_right p.natDegree _)]
  have h := heat_sub t m (p+q) q
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

private theorem W_smul (p : Poly) (t c : ℝ) : W t (c • p) = c • W t p := by
  rw [W_eq_heat t (natDegree_smul_le c p), smul_eq_C_mul, smul_eq_C_mul]
  exact heat_cmul _ _ _ _

abbrev Space (n : ℕ) := ↥(degreeLT ℝ (2*n+1))
abbrev Data (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ) × ℝ

/-- Values and slopes at n nodes and the value at the exceptional node. -/
def system {n : ℕ} (x t : Fin n → ℝ) (y z : ℝ) : Space n →ₗ[ℝ] Data n where
  toFun p := (fun i => (W (t i) p.val).eval (x i),
    fun i => (derivative (W (t i) p.val)).eval (x i), (W z p.val).eval y)
  map_add' p q := by
    simp only [Submodule.coe_add, W_add, map_add, eval_add]
    rfl
  map_smul' c p := by
    simp only [Submodule.coe_smul, W_smul, RingHom.id_apply, map_smul]
    simp only [smul_eq_C_mul, eval_mul, eval_C]
    rfl

theorem degree_space {n : ℕ} (p : Space n) : p.val.natDegree ≤ 2*n := by
  have h : p.val ∈ degreeLE ℝ (2*n : ℕ) := by
    simpa only [degreeLT_succ_eq_degreeLE] using p.property
  rw [mem_degreeLE] at h
  exact natDegree_le_iff_degree_le.mpr h

private theorem system_of_count {n : ℕ} (x t : Fin n → ℝ) (y z : ℝ)
    (count : ∀ p : Poly, p ≠ 0 → p.natDegree ≤ 2*n →
      (∀ i, (W (t i) p).eval (x i) = 0) →
      (∀ i, (derivative (W (t i) p)).eval (x i) = 0) →
      (W z p).eval y = 0 → 2*n+1 ≤ p.natDegree) :
    Function.Bijective (system x t y z) := by
  have hinj : Function.Injective (system x t y z) := by
    intro p q hpq
    have hz : system x t y z (p-q) = 0 := by rw [map_sub, hpq, sub_self]
    by_contra hne
    have hne' : (p-q).val ≠ 0 := fun h => (sub_ne_zero.mpr hne) (Subtype.ext h)
    have hdeg := degree_space (p-q)
    have hcount := count _ hne' hdeg
      (fun i => congrFun (congrArg Prod.fst hz) i)
      (fun i => congrFun (congrArg (fun d : Data n => d.2.1) hz) i)
      (congrArg (fun d : Data n => d.2.2) hz)
    omega
  have hdim : Module.finrank ℝ (Space n) = Module.finrank ℝ (Data n) := by
    rw [(degreeLTEquiv ℝ (2*n+1)).finrank_eq]
    simp [Data, Module.finrank_prod, two_mul, add_assoc]
  exact ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- General mixed-time interpolation conditional only on the single-event
root law. Arbitrary independent value and derivative targets are allowed. -/
theorem system_bijective {n : ℕ} (x t : Fin n → ℝ) (y z : ℝ)
    (hd : Function.Injective (fun i => (x i, t i)))
    (he : ∀ i, (x i, t i) ≠ (y,z)) (ht : ∀ i, t i ≤ z)
    (law : ∀ p : Poly, p ≠ 0 → p.natDegree ≤ 2*n → CollisionLaw p) :
    Function.Bijective (system x t y z) := by
  exact system_of_count x t y z fun p hp hdeg =>
    count_nodes x t y z hd he ht hp (law p hp hdeg)

/-- Counting all spatial cells of one finite partition recovers the global
count. Each point, including the unbounded exterior, belongs to one cell. -/
theorem sum_fibers {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Finset ι) (g : ι → κ) :
    (∑ j, (S.filter (fun i => g i = j)).card) = S.card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

def cellRoots {κ : Type*} [DecidableEq κ] (g : ℝ → κ) (p : Poly) (c : ℝ)
    (j : κ) (u : ℝ) : ℕ :=
  ((W u p - C c).roots.toFinset.filter (fun a => g a = j)).card

theorem sum_cellRoots {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g : ℝ → κ) (p : Poly) (u : ℝ) :
    (∑ j, cellRoots g p 0 j u) = rootsAt p u := by
  simp only [cellRoots, map_zero, sub_zero, rootsAt, sum_fibers]

/-- In one cell the analytic input applies only inside the strip and
only to this cell's level. -/
def CellLaw {κ : Type*} [DecidableEq κ] (g : ℝ → κ) (p : Poly) (c : ℝ)
    (j : κ) (A B : ℝ) : Prop :=
  ∀ (U : Finset ℝ) (a t b : ℝ), A ≤ a → a < t → t < b → b ≤ B →
    (∀ x ∈ U, g x = j ∧ (W t p).eval x = c ∧ (derivative (W t p)).eval x = 0) →
    2 * U.card + cellRoots g p c j b ≤ cellRoots g p c j a ∧
    U.card + cellRoots g p c j t ≤ cellRoots g p c j a

/-- At positive degree no heat slice is a constant polynomial. -/
theorem nonconstant_slice {p : Poly} (hd : 0 < p.natDegree) (u c : ℝ) :
    W u p - C c ≠ 0 := by
  intro h
  have htop := (heat_top p u p.natDegree).2
  change (W u p).coeff _ = _ at htop
  have hc : (C c).natDegree < p.natDegree := by simpa using hd
  rw [sub_eq_zero.mp h, coeff_eq_zero_of_natDegree_lt hc, coeff_natDegree] at htop
  exact (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hd)) htop.symm

/-- Sum local losses in a strip. When the exceptional time z is inside,
we only need to carry one surviving root at that time. Otherwise the top
edge count is carried down to the bottom. -/
theorem strip {n : ℕ} (x t : Fin n → ℝ) (y z : ℝ)
    (hd : Function.Injective (fun i => (x i,t i)))
    (he : ∀ i, (x i,t i) ≠ (y,z)) (ht : ∀ i, t i ≤ z)
    (p : Poly) (hp : 0 < p.natDegree)
    (A B : ℝ) (hab : A < B) (haz : A < z) (S : Finset (Fin n))
    (htime : ∀ i ∈ S, A < t i ∧ t i < B)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (g : ℝ → κ) (c : κ → ℝ)
    (hv : ∀ i ∈ S, (W (t i) p).eval (x i) = c (g (x i)))
    (hs : ∀ i ∈ S, (derivative (W (t i) p)).eval (x i) = 0)
    (hy : z < B → (W z p).eval y = c (g y))
    (law : ∀ j, CellLaw g p (c j) j A B)
    (lower : ∀ j, cellRoots g p (c j) j A = cellRoots g p 0 j A)
    (upper : ∀ j, cellRoots g p (c j) j B = cellRoots g p 0 j B) :
    2 * S.card + (if z < B then 1 else rootsAt p B) ≤ rootsAt p A := by
  classical
  let credit (j : κ) := if z < B then (if j = g y then 1 else 0)
    else cellRoots g p 0 j B
  let F (j : κ) := S.filter (fun i => g (x i) = j)
  have localBound (j : κ) :
      2 * (F j).card + credit j ≤ cellRoots g p 0 j A := by
    have sites (I : Finset (Fin n)) (hI : I ⊆ F j) (u : ℝ) (hu : ∀ i ∈ I, t i = u) :
        (I.image x).card = I.card ∧
        ∀ r ∈ I.image x, g r = j ∧ (W u p).eval r = c j ∧ (derivative (W u p)).eval r = 0 := by
      constructor
      · apply card_image_of_injOn
        intro i hi k hk hik
        exact hd (Prod.ext hik ((hu i hi).trans (hu k hk).symm))
      · intro r hr
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
        obtain ⟨hiS,hij⟩ := mem_filter.mp (hI hi)
        rw [← hu i hi]
        exact ⟨hij,(hv i hiS).trans (congrArg c hij),hs i hiS⟩
    rw [← lower j]
    refine sweep t (cellRoots g p (c j) j) (min z B) (credit j) (F j) A
      (fun i hi => le_min (ht i) (htime i (mem_filter.mp hi).1).2.le)
      ?_ ?_ (lt_min haz hab) (fun i hi => (htime i (mem_filter.mp hi).1).1)
    · intro I hI a u b haa hau hub hb hu
      obtain ⟨hcard,hsite⟩ := sites I hI u hu
      rw [← hcard]
      exact (law j _ a u b haa hau hub (hb.trans (min_le_right _ _)) hsite).1
    · intro I hI a haa hau hu
      unfold credit
      split_ifs with hz hj
      · rw [min_eq_left hz.le] at hu hau
        obtain ⟨hcard,hsite⟩ := sites I hI z hu
        have hleft := (law j _ a z B haa hau hz le_rfl hsite).2
        have hnev : y ∉ I.image x := by
          intro h
          obtain ⟨i,hi,hiy⟩ := mem_image.mp h
          exact he i (Prod.ext hiy (hu i hi))
        have hsubset : insert y (I.image x) ⊆
            (W z p - C (c j)).roots.toFinset.filter (fun r => g r = j) := by
          intro r hr
          rw [mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots (nonconstant_slice hp _ _),
            Polynomial.IsRoot.def, eval_sub, eval_C, sub_eq_zero]
          rcases mem_insert.mp hr with rfl | hr
          · exact ⟨(hy hz).trans (congrArg c hj.symm),hj.symm⟩
          · exact ⟨(hsite r hr).2.1,(hsite r hr).1⟩
        have hroot : (I.image x).card + 1 ≤ cellRoots g p (c j) j z := by
          rw [← card_insert_of_notMem hnev]
          exact card_le_card hsubset
        omega
      · rw [min_eq_left hz.le] at hu hau
        obtain ⟨hcard,hsite⟩ := sites I hI z hu
        have hleft := (law j _ a z B haa hau hz le_rfl hsite).1
        omega
      · rw [min_eq_right (le_of_not_gt hz)] at hu hau
        have hI0 : I = ∅ := eq_empty_of_forall_notMem fun i hi =>
          (htime i (mem_filter.mp (hI hi)).1).2.ne (hu i hi)
        obtain ⟨u,hau',hub⟩ := exists_between hau
        have hleft := (law j ∅ a u B haa hau' hub le_rfl (by simp)).1
        rw [hI0, ← upper j]
        simpa using hleft
  have hcredit : (∑ j, credit j) = if z < B then 1 else rootsAt p B := by
    by_cases hz : z < B
    · simp [credit,hz]
    · simp [credit, hz, sum_cellRoots]
  have hc : (∑ j, (F j).card) = S.card := sum_fibers S (fun i => g (x i))
  have h := sum_le_sum (s := univ) (fun j _ => localBound j)
  rw [sum_add_distrib, ← Finset.mul_sum, hc, hcredit, sum_cellRoots] at h
  exact h

/-- The finite grid property needed of a *normalized* heat solution.
Slicing functions, cell counts, and spatial cuts can vary between strips.
Before any interpolation data are imposed, the boundary counts must
transfer for every positive level at most η. -/
def BoundaryGrid {n : ℕ} (x t : Fin n → ℝ) (y z : ℝ) (label : Fin n → ℝ)
    (e : ℝ) (p : Poly) (η : ℝ) : Prop :=
  ∃ (m : ℕ) (edge : ℕ → ℝ) (index : Fin n → ℕ),
    (∀ i, index i ≤ m ∧ edge (index i) < t i ∧ t i < edge (index i + 1)) ∧
    (∀ j ≤ m, edge j < edge (j+1) ∧ edge j < z ∧ (z < edge (j+1) ↔ j = m)) ∧
    ∀ j ≤ m, ∃ (k : ℕ) (g : ℝ → Fin k) (c : Fin k → ℝ),
      (∀ i, index i = j → c (g (x i)) = label i) ∧ (j = m → c (g y) = e) ∧
      ∀ α : ℝ, 0 < α → α ≤ η → ∀ r,
        CellLaw g p (α * c r) r (edge j) (edge (j+1)) ∧
        cellRoots g p (α * c r) r (edge j) = cellRoots g p 0 r (edge j) ∧
        cellRoots g p (α * c r) r (edge (j+1)) = cellRoots g p 0 r (edge (j+1))

/-- Sum strips in time, allowing an independent spatial partition in each. -/
theorem grid_count {n : ℕ} (x t : Fin n → ℝ) (y z : ℝ)
    (hd : Function.Injective (fun i => (x i,t i)))
    (he : ∀ i, (x i,t i) ≠ (y,z)) (ht : ∀ i, t i ≤ z)
    (label : Fin n → ℝ) (e : ℝ)
    (p : Poly) (hp : 0 < p.natDegree)
    {α η : ℝ} (hα : 0 < α) (hη : α ≤ η)
    (hv : ∀ i, (W (t i) p).eval (x i) = α * label i)
    (hs : ∀ i, (derivative (W (t i) p)).eval (x i) = 0)
    (hy : (W z p).eval y = α * e)
    (grid : BoundaryGrid x t y z label e p η) :
    2*n + 1 ≤ p.natDegree := by
  classical
  obtain ⟨m,edge,index,hindex,hedge,hparts⟩ := grid
  let S (j : ℕ) := univ.filter (fun i => index i = j)
  have hcount (j : ℕ) (hj : j ≤ m) :
      2*(S j).card + (if j = m then 1 else rootsAt p (edge (j+1))) ≤ rootsAt p (edge j) := by
    obtain ⟨k,g,c,hc,hce,hlaw⟩ := hparts j hj
    obtain ⟨hab,haz,hend⟩ := hedge j hj
    simp only [← hend]
    refine strip x t y z hd he ht p hp _ _ hab haz (S j) ?_ g (fun r => α*c r) ?_
      (fun i _ => hs i) ?_ (fun r => (hlaw α hα hη r).1)
      (fun r => (hlaw α hα hη r).2.1) (fun r => (hlaw α hα hη r).2.2)
    · intro i hi
      simpa only [(mem_filter.mp hi).2] using (hindex i).2
    · intro i hi
      rw [hc i (mem_filter.mp hi).2, hv]
    · intro hz
      rw [hce (hend.mp hz), hy]
  have cover : (∑ j ∈ range (m+1), (S j).card) = n := by
    simp only [S, card_filter]
    rw [Finset.sum_comm]
    have him (i : Fin n) : index i ∈ range (m+1) := mem_range.mpr (Nat.lt_succ_of_le (hindex i).1)
    simp [him]
  have prefixCount (l : ℕ) (hl : l ≤ m) :
      2*(∑ j ∈ range l, (S j).card) + rootsAt p (edge l) ≤ rootsAt p (edge 0) := by
    induction l with
    | zero => simp
    | succ l ih =>
      have hprev := ih (by omega)
      have hstep := hcount l (by omega)
      have hne : l ≠ m := by omega
      simp only [hne, ↓reduceIte] at hstep
      rw [sum_range_succ]
      omega
  have hprev := prefixCount m le_rfl
  have hend := hcount m le_rfl
  simp only [↓reduceIte] at hend
  rw [sum_range_succ] at cover
  have hbound := rootsAt_bound p (edge 0)
  omega

theorem scaled_coeffNorm (p : Poly) {a : ℝ} (ha : 0 < a) :
    coeffNorm (a • p) = a * coeffNorm p := by
  unfold coeffNorm
  rw [smul_eq_C_mul, natDegree_C_mul ha.ne', Finset.mul_sum]
  simp only [coeff_C_mul, abs_mul, abs_of_pos ha]

/-- Conditional mixed-time cut estimate. A uniform grid estimate at
threshold 1/M for every unit polynomial of positive degree ≤ 2n gives
coefficient norm ≤ M once the finite interpolation system is invertible. -/
theorem cut_of_grid {n : ℕ} (x t : Fin n → ℝ) (y z : ℝ)
    (hd : Function.Injective (fun i => (x i,t i)))
    (he : ∀ i, (x i,t i) ≠ (y,z)) (ht : ∀ i, t i ≤ z)
    (label : Fin n → ℝ) (e : ℝ) (he1 : |e| ≤ 1)
    (M : ℝ) (hM : 1 ≤ M)
    (invertible : Function.Bijective (system x t y z))
    (grid : ∀ p : Poly, 0 < p.natDegree → p.natDegree ≤ 2*n → coeffNorm p = 1 →
      BoundaryGrid x t y z label e p M⁻¹) :
    ∃ p : Poly, p.natDegree ≤ 2*n ∧ coeffNorm p ≤ M ∧
      (∀ i, (W (t i) p).eval (x i) = label i) ∧
      (∀ i, (derivative (W (t i) p)).eval (x i) = 0) ∧ (W z p).eval y = e := by
  obtain ⟨q,hq⟩ := invertible.2 (label,0,e)
  let p : Poly := q.val
  have hdq : p.natDegree ≤ 2*n := degree_space q
  have hv (i) : (W (t i) p).eval (x i) = label i := congrFun (congrArg Prod.fst hq) i
  have hs (i) : (derivative (W (t i) p)).eval (x i) = 0 :=
    congrFun (congrArg (fun d : Data n => d.2.1) hq) i
  have hy : (W z p).eval y = e := congrArg (fun d : Data n => d.2.2) hq
  refine ⟨p,hdq,?_,hv,hs,hy⟩
  by_contra! hlarge
  have hdeg : 0 < p.natDegree := by
    by_contra! hd0
    have hc : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd0)
    have heq : p.coeff 0 = e := by
      rw [hc] at hy
      simpa [W,heat] using hy
    have hnorm : coeffNorm p = |e| := by
      rw [heq] at hc
      rw [hc]
      simp [coeffNorm]
    linarith
  let α := (coeffNorm p)⁻¹
  have hpos : 0 < coeffNorm p := by linarith
  have hα : 0 < α := inv_pos.mpr hpos
  have hη : α ≤ M⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by linarith : 0 < M) hlarge.le
  have hnorm : coeffNorm (α • p) = 1 := by
    rw [scaled_coeffNorm _ hα]
    exact inv_mul_cancel₀ hpos.ne'
  have hdegree : (α • p).natDegree = p.natDegree := by
    rw [smul_eq_C_mul, natDegree_C_mul hα.ne']
  have hlow := hdeg.trans_eq hdegree.symm
  have hhi := hdegree.le.trans hdq
  have hcount : 2*n+1 ≤ (α • p).natDegree := by
    refine grid_count x t y z hd he ht label e (α • p) hlow hα hη ?_ ?_ ?_
      (grid _ hlow hhi hnorm)
    · intro i
      rw [W_smul, smul_eq_C_mul, eval_mul, eval_C, hv]
    · intro i
      rw [W_smul, smul_eq_C_mul, derivative_C_mul, eval_mul, hs, mul_zero]
    · rw [W_smul, smul_eq_C_mul, eval_mul, eval_C, hy]
  omega

/-- Analytic inputs remaining for the quantitative theorem.
The mesh uses only times, scale, and the heat polynomial. It is independent
of the means and the binary labels of the nodes. A proof that it exists
needs the choice of time boundaries without small critical values, vertical
boundaries avoided by roots, transfer of horizontal counts and the local
root collision law. No regularity is needed at positive levels in exterior
cells disjoint from the unit spatial window. -/
def Mesh {n : ℕ} (t : Fin n → ℝ) (z Δ : ℝ) (p : Poly) (η : ℝ) : Prop :=
  ∃ (m : ℕ) (edge : ℕ → ℝ) (index : Fin n → ℕ),
    (∀ i, index i ≤ m ∧ edge (index i) < t i ∧ t i < edge (index i + 1)) ∧
    (∀ j ≤ m, edge j < edge (j+1) ∧ edge j < z ∧ (z < edge (j+1) ↔ j = m)) ∧
    ∀ j ≤ m, edge (j+1) - edge j < Δ^2 ∧
      ∃ (k : ℕ) (g : ℝ → Fin k),
        (∀ x y, |x| ≤ 1 → g x = g y → |x-y| < Δ) ∧
        (∀ r, CellLaw g p 0 r (edge j) (edge (j+1))) ∧
        ∀ r, (∃ x, |x| ≤ 1 ∧ g x = r) → ∀ α : ℝ, 0 < α → α ≤ η →
          CellLaw g p α r (edge j) (edge (j+1)) ∧
          cellRoots g p α r (edge j) = cellRoots g p 0 r (edge j) ∧
          cellRoots g p α r (edge (j+1)) = cellRoots g p 0 r (edge (j+1))

theorem norm_pos {p : Poly} (hp : p ≠ 0) : 0 < coeffNorm p := by
  unfold coeffNorm
  exact Finset.sum_pos' (fun _ _ => abs_nonneg _)
    ⟨p.natDegree,mem_range.mpr (Nat.lt_succ_self _), by
      rw [coeff_natDegree]; exact abs_pos.mpr (leadingCoeff_ne_zero.mpr hp)⟩

/-- A mesh also suffices for nonsingularity: normalize a homogeneous
solution, then apply the grid count with all levels set to zero. -/
theorem system_of_mesh {n : ℕ} (x t : Fin n → ℝ) (y z : ℝ)
    (hd : Function.Injective (fun i => (x i,t i)))
    (he : ∀ i, (x i,t i) ≠ (y,z)) (ht : ∀ i, t i ≤ z)
    {Δ η : ℝ}
    (mesh : ∀ p : Poly, 0 < p.natDegree → p.natDegree ≤ 2*n → coeffNorm p = 1 →
      Mesh t z Δ p η) : Function.Bijective (system x t y z) := by
  apply system_of_count
  intro p hp hdeg hv hs hy
  have hpos : 0 < p.natDegree := by
    by_contra! hd0
    have hc : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd0)
    have heq : p.coeff 0 = 0 := by
      rw [hc] at hy
      simpa [W,heat] using hy
    rw [heq,map_zero] at hc
    exact hp hc
  let a := (coeffNorm p)⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos hp)
  have hn : coeffNorm (a • p) = 1 := by
    rw [scaled_coeffNorm _ ha]
    exact inv_mul_cancel₀ (norm_pos hp).ne'
  have hdegree : (a • p).natDegree = p.natDegree := by
    rw [smul_eq_C_mul, natDegree_C_mul ha.ne']
  have hl := hpos.trans_eq hdegree.symm
  obtain ⟨m,edge,index,hindex,hedge,hparts⟩ := mesh _ hl (hdegree.le.trans hdeg) hn
  have hg : BoundaryGrid x t y z (fun _ => 0) 0 (a • p) 1 := by
    refine ⟨m,edge,index,hindex,hedge,?_⟩
    intro j hj
    obtain ⟨_,k,g,_,hz,_⟩ := hparts j hj
    refine ⟨k,g,fun _ => 0,fun _ _ => rfl,fun _ => rfl,?_⟩
    intro α _ _ r
    rw [mul_zero]
    exact ⟨hz r,rfl,rfl⟩
  rw [← hdegree]
  refine grid_count x t y z hd he ht (fun _ => 0) 0 _ hl zero_lt_one le_rfl ?_ ?_ ?_ hg
  · intro i
    rw [W_smul, smul_eq_C_mul, eval_mul, hv, mul_zero, mul_zero]
  · intro i
    rw [W_smul, smul_eq_C_mul, derivative_C_mul, eval_mul, hs, mul_zero]
  · rw [W_smul, smul_eq_C_mul, eval_mul, hy, mul_zero, mul_zero]

/-- Label each cell one iff it contains a one-labelled node. The parabolic
distance condition excludes opposite labels in that cell even when
zero-labelled means are unbounded. Apply the normalized cut estimate. -/
theorem cut_of_mesh {n : ℕ} (x t : Fin n → ℝ) (y z : ℝ)
    (hd : Function.Injective (fun i => (x i,t i)))
    (he : ∀ i, (x i,t i) ≠ (y,z)) (ht : ∀ i, t i ≤ z)
    (S : Finset (ℝ × ℝ)) (L : ℝ × ℝ → Prop) [DecidablePred L]
    (hi : ∀ i, (x i,t i) ∈ S) (hy : (y,z) ∈ S)
    (Δ M : ℝ) (hΔ : 0 < Δ) (hM : 1 ≤ M)
    (hw : ∀ u ∈ S, L u → |u.1| ≤ 1)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, L u → ¬ L v →
      Δ ≤ max |u.1-v.1| (Real.sqrt |u.2-v.2|))
    (mesh : ∀ p : Poly, 0 < p.natDegree → p.natDegree ≤ 2*n → coeffNorm p = 1 →
      Mesh t z Δ p M⁻¹) :
    ∃ p : Poly, p.natDegree ≤ 2*n ∧ coeffNorm p ≤ M ∧
      (∀ i, (W (t i) p).eval (x i) = if L (x i,t i) then 1 else 0) ∧
      (∀ i, (derivative (W (t i) p)).eval (x i) = 0) ∧
      (W z p).eval y = if L (y,z) then 1 else 0 := by
  classical
  refine cut_of_grid x t y z hd he ht (fun i => if L (x i,t i) then 1 else 0)
    (if L (y,z) then 1 else 0) (by split <;> norm_num) M hM (system_of_mesh x t y z hd he ht mesh) ?_
  intro p hp hdeg hn
  obtain ⟨m,edge,index,hindex,hedge,hparts⟩ := mesh p hp hdeg hn
  refine ⟨m,edge,index,hindex,hedge,?_⟩
  intro j hj
  obtain ⟨hheight,k,g,hwidth,hzero,hactive⟩ := hparts j hj
  let active (r : Fin k) : Prop :=
    ∃ u ∈ S, L u ∧ edge j < u.2 ∧ u.2 < edge (j+1) ∧ g u.1 = r
  let c (r : Fin k) : ℝ := if active r then 1 else 0
  have matchLabel (v : ℝ × ℝ) (hv : v ∈ S) (hv0 : edge j < v.2) (hv1 : v.2 < edge (j+1)) :
      c (g v.1) = if L v then 1 else 0 := by
    have hiff : active (g v.1) ↔ L v := by
      refine ⟨?_,fun hl => ⟨v,hv,hl,hv0,hv1,rfl⟩⟩
      rintro ⟨u,hu,hlu,hu0,hu1,hg⟩
      by_contra hlv
      have dx := hwidth _ _ (hw u hu hlu) hg
      have dt : |u.2 - v.2| < Δ^2 := abs_lt.mpr ⟨by linarith,by linarith⟩
      have ds : Real.sqrt |u.2 - v.2| < Δ := by
        nlinarith [Real.sq_sqrt (abs_nonneg (u.2-v.2))]
      exact (not_le.mpr (max_lt dx ds)) (hsep u hu v hv hlu hlv)
    simp only [c,hiff]
  refine ⟨k,g,c,?_,?_,?_⟩
  · intro i hi'
    have htime := (hindex i).2
    rw [hi'] at htime
    exact matchLabel _ (hi i) htime.1 htime.2
  · intro hjm
    exact matchLabel _ hy (hedge j hj).2.1 ((hedge j hj).2.2.mpr hjm)
  · intro α hα hη r
    by_cases hr : active r
    · have hc : c r = 1 := by simp [c,hr]
      obtain ⟨u,hu,hlu,_,_,hg⟩ := hr
      rw [hc,mul_one]
      exact hactive r ⟨u.1,hw u hu hlu,hg⟩ α hα hη
    · have hc : c r = 0 := by simp [c,hr]
      rw [hc,mul_zero]
      exact ⟨hzero r,rfl,rfl⟩

#print axioms GMM.MixedTime.system_of_mesh
#print axioms GMM.MixedTime.cut_of_mesh
#print axioms GMM.MixedTime.grid_count
#print axioms GMM.MixedTime.cut_of_grid
#print axioms GMM.MixedTime.system_bijective
#print axioms GMM.MixedTime.strip

end GMM.MixedTime
end
end PartMixedTime


/-! ## TwoNodes -/
section PartTwoNodes







/-!
Two nodes at arbitrary times, ordered so the second is the exceptional node.
A quadratic is represented by its three real coefficients in descending order.
-/

noncomputable section
namespace GMM.TwoNodes

@[ext] structure Quad where
  a : ℝ
  b : ℝ
  c : ℝ

def poly (p : Quad) (z : ℝ) : ℝ := p.a * z^2 + p.b * z + p.c
def slope (p : Quad) (z : ℝ) : ℝ := 2*p.a*z + p.b
def second (p : Quad) : ℝ := 2*p.a
def W (p : Quad) (z v : ℝ) : ℝ := p.a * (z^2+v) + p.b * z + p.c
def coeffNorm (p : Quad) : ℝ := |p.a| + |p.b| + |p.c|

theorem heat_formula (p : Quad) (z v : ℝ) :
    W p z v = poly p z + (v/2) * second p := by
  unfold W poly second
  ring

theorem spatial_taylor (p : Quad) (z v h : ℝ) :
    W p (z+h) v = W p z v + h * slope p z + h^2 * p.a := by
  unfold W slope
  ring

def gap (x t y u : ℝ) : ℝ := (y-x)^2 + (u-t)
def rho (x t y u : ℝ) : ℝ := max |y-x| (Real.sqrt |u-t|)

theorem gap_pos {x t y u : ℝ} (ht : t ≤ u) (hd : x ≠ y ∨ t ≠ u) :
    0 < gap x t y u := by
  unfold gap
  rcases hd with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h)))
      (sub_nonneg.mpr ht)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sub_pos.mpr (lt_of_le_of_ne ht h))

theorem gap_ge {x t y u Δ : ℝ} (ht : t ≤ u) (hΔ : 0 < Δ) (h : Δ ≤ rho x t y u) :
    Δ^2 ≤ gap x t y u := by
  unfold gap
  unfold rho at h
  rcases le_max_iff.mp h with h | h
  · have hs : Δ^2 ≤ |y-x|^2 := by nlinarith
    rw [sq_abs] at hs
    linarith
  · have hs : Δ^2 ≤ (Real.sqrt |u-t|)^2 := by nlinarith
    rw [Real.sq_sqrt (abs_nonneg _), abs_of_nonneg (sub_nonneg.mpr ht)] at hs
    linarith [sq_nonneg (y-x)]

def centered (x t c m a : ℝ) : Quad :=
  ⟨a, m - 2*a*x, c - m*x + a*(x^2-t)⟩

def interpolate (x t y u c d m : ℝ) : Quad :=
  centered x t c m ((d-c-m*(y-x)) / gap x t y u)

def Matches (p : Quad) (x t y u c d m : ℝ) : Prop :=
  W p x t = c ∧ W p y u = d ∧ slope p x = m

theorem second_node (x t y u c m a : ℝ) :
    W (centered x t c m a) y u = c + m*(y-x) + a * gap x t y u := by
  simp only [W, centered, gap]
  ring

theorem correct {x t y u : ℝ} (ht : t ≤ u) (hd : x ≠ y ∨ t ≠ u) (c d m : ℝ) :
    Matches (interpolate x t y u c d m) x t y u c d m := by
  unfold Matches interpolate
  refine ⟨?_, ?_, ?_⟩
  · simp only [W, centered]
    ring
  · rw [second_node, div_mul_cancel₀ _ (gap_pos ht hd).ne']
    ring
  · simp only [slope, centered]
    ring

lemma centered_rep {p : Quad} {x t c m : ℝ} (hx : W p x t = c) (hm : slope p x = m) :
    p = centered x t c m p.a := by
  subst c m
  apply Quad.ext
  · rfl
  · simp only [centered, slope]
    ring
  · simp only [centered, W, slope]
    ring

/-- Nonsingular interpolation, including ties in the latest time and arbitrary
prescribed derivative at the nonexceptional node. -/
theorem unique {p : Quad} {x t y u c d m : ℝ} (ht : t ≤ u) (hd : x ≠ y ∨ t ≠ u)
    (hp : Matches p x t y u c d m) :
    p = interpolate x t y u c d m := by
  obtain ⟨hx,hy,hm⟩ := hp
  have hr := centered_rep hx hm
  rw [hr, second_node] at hy
  have hA : p.a = (d-c-m*(y-x)) / gap x t y u := by
    rw [eq_div_iff (gap_pos ht hd).ne']
    linarith
  exact hr.trans (congrArg (centered x t c m) hA)

theorem system {x t y u : ℝ} (ht : t ≤ u) (hd : x ≠ y ∨ t ≠ u) (c d m : ℝ) :
    ∃! p : Quad, Matches p x t y u c d m :=
  ⟨interpolate x t y u c d m, correct ht hd c d m, fun _ hp => unique ht hd hp⟩

private lemma norm_centered {x t c a : ℝ} (ht : |t| ≤ 1) (hc : |c| ≤ 1) :
    coeffNorm (centered x t c 0 a) ≤ 1 + |a| *(2*x^2+3) := by
  have hterm : |x^2-t| ≤ x^2+1 := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (sq_nonneg x)]
    linarith
  have hconst : |c + a*(x^2-t)| ≤ 1 + |a| *(x^2+1) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add hc (mul_le_mul_of_nonneg_left hterm (abs_nonneg _))
  have hlin : |2*a*x| ≤ |a| *(x^2+1) := by
    have hx : 2*|x| ≤ x^2+1 := by nlinarith [sq_nonneg (|x|-1), sq_abs x]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [mul_le_mul_of_nonneg_left hx (abs_nonneg a)]
  simp only [coeffNorm, centered, zero_mul, sub_zero, zero_sub, abs_neg]
  linarith

private lemma mean_bound {x t y u : ℝ} (ht : t ≤ u) (h : |x| ≤ 1 ∨ |y| ≤ 1) :
    x^2 ≤ 2 + 2*gap x t y u := by
  unfold gap
  rcases h with h | h
  · have hx := abs_le.mp h
    nlinarith [hx.1, hx.2, sq_nonneg (y-x)]
  · have hy := abs_le.mp h
    nlinarith [hy.1, hy.2, sq_nonneg (x-2*y)]

def Binary (c : ℝ) : Prop := c = 0 ∨ c = 1

private lemma bound_binary {c : ℝ} (hc : Binary c) : |c| ≤ 1 := by
  rcases hc with rfl | rfl <;> norm_num

/-- Only the means carrying label one must be bounded. The upper time needs
no upper bound, and equal labels do not require separation. -/
theorem cut_bound {x t y u c d Δ : ℝ}
    (ht : t ≤ u) (ht0 : |t| ≤ 1)
    (hc : Binary c) (hd : Binary d)
    (hx : c = 1 → |x| ≤ 1) (hy : d = 1 → |y| ≤ 1)
    (hΔ : 0 < Δ) (h1 : Δ ≤ 1) (hsep : c ≠ d → Δ ≤ rho x t y u) :
    coeffNorm (interpolate x t y u c d 0) ≤ 12 / Δ^2 := by
  have hΔ2 : 0 < Δ^2 := sq_pos_of_pos hΔ
  have hsmall : Δ^2 ≤ 1 := by nlinarith
  have hbase := bound_binary hc
  simp only [interpolate, zero_mul, sub_zero]
  by_cases he : c = d
  · subst d
    simp only [sub_self, zero_div, coeffNorm, centered, zero_mul, mul_zero, sub_zero,
      abs_zero, zero_add, add_zero]
    rw [le_div_iff₀ hΔ2]
    nlinarith [mul_le_mul_of_nonneg_right hbase hΔ2.le]
  have hlarge := gap_ge ht hΔ (hsep he)
  have hpos := hΔ2.trans_le hlarge
  have hmeans : |x| ≤ 1 ∨ |y| ≤ 1 := by
    rcases hc with hc | hc
    · rcases hd with hd | hd
      · exact (he (hc.trans hd.symm)).elim
      · exact Or.inr (hy hd)
    · exact Or.inl (hx hc)
  have hdiff : |d-c| = 1 := by
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact (he rfl).elim
    · norm_num
    · norm_num
    · exact (he rfl).elim
  refine (norm_centered ht0 hbase).trans ?_
  rw [abs_div, hdiff, abs_of_pos hpos]
  calc
    1 + 1 / gap x t y u * (2*x^2+3)
        ≤ 1 + 1 / gap x t y u * (7 + 4*gap x t y u) := by
          apply add_le_add le_rfl
          exact mul_le_mul_of_nonneg_left (by linarith [mean_bound ht hmeans]) (by positivity)
    _ = 5 + 7 / gap x t y u := by
      rw [mul_add, ← mul_assoc, mul_comm (1/gap x t y u) 4, mul_assoc,
        one_div, inv_mul_cancel₀ hpos.ne']
      ring
    _ ≤ 5 + 7 / Δ^2 :=
      add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) hΔ2 hlarge)
    _ ≤ 12 / Δ^2 := by
      rw [← le_sub_iff_add_le, ← sub_div, le_div_iff₀ hΔ2]
      linarith

/-- Cut interpolation for two nodes with exceptional node (y,u). -/
theorem cut {x t y u c d Δ : ℝ}
    (ht : t ≤ u) (hdist : x ≠ y ∨ t ≠ u) (ht0 : |t| ≤ 1)
    (hc : Binary c) (hd : Binary d)
    (hx : c = 1 → |x| ≤ 1) (hy : d = 1 → |y| ≤ 1)
    (hΔ : 0 < Δ) (h1 : Δ ≤ 1) (hsep : c ≠ d → Δ ≤ rho x t y u) :
    ∃ p : Quad, Matches p x t y u c d 0 ∧ coeffNorm p ≤ 12 / Δ^2 ∧
      ∀ q : Quad, Matches q x t y u c d 0 → q = p :=
  ⟨interpolate x t y u c d 0, correct ht hdist c d 0,
    cut_bound ht ht0 hc hd hx hy hΔ h1 hsep, fun _ hq => unique ht hdist hq⟩

#print axioms GMM.TwoNodes.system
#print axioms GMM.TwoNodes.cut
end GMM.TwoNodes
end
end PartTwoNodes


/-! ## Transport -/
section PartTransport













/-!
# Quantiles from Gaussian moments

The reduction from cut interpolation to transport. Both measures are represented on
their pooled support, with zero weights allowed. Coefficients are indexed from zero,
so the mass constraint really is among the moment inequalities. The analytic input
`CutBound` is an explicit hypothesis. This file does not establish the heat
interpolation theorem.

The argument works on the whole real quantile axis. Outside the unit interval both
quantiles agree for subprobabilities, and the proof never needs to charge padding
at the upper cutoff as another interpolation node.
-/

noncomputable section
open Finset MeasureTheory
namespace GMM.Transport

/-- Thresholds of the two laws, pooled, with the padding value removed. -/
def cuts {α : Type*} (s : Finset α) (κ : α → ℝ) (H : ℝ) : Finset ℝ :=
  (s.image κ).erase H

def cdf {α : Type*} (s : Finset α) (κ w : α → ℝ) (x : ℝ) : ℝ :=
  ∑ z ∈ s, w z * (if κ z ≤ x then 1 else 0)

theorem cdf_mono {α : Type*} {s : Finset α} {κ w : α → ℝ}
    (hw : ∀ z ∈ s, 0 ≤ w z) : Monotone (cdf s κ w) := by
  intro a b hab
  apply sum_le_sum
  intro z hz
  apply mul_le_mul_of_nonneg_left _ (hw z hz)
  by_cases h : κ z ≤ a
  · simp [h, h.trans hab]
  · simp only [ite_eq_right h]
    split <;> norm_num

/-- Generalized inverse for a finite set of cuts and a cumulative mass function.
Padding at H is automatic since H is always a candidate. -/
def quant (G : Finset ℝ) (H : ℝ) (F : ℝ → ℝ) (t : ℝ) :=
  (insert H (G.filter fun x => t ≤ F x)).min' (insert_nonempty _ _)

theorem quant_mem (G : Finset ℝ) (H : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    quant G H F t ∈ insert H G := by
  have h := min'_mem (insert H (G.filter fun x => t ≤ F x)) (insert_nonempty _ _)
  exact (insert_subset_insert H (filter_subset _ _)) h

theorem quant_mono (G : Finset ℝ) (H : ℝ) (F : ℝ → ℝ) :
    Monotone (quant G H F) := by
  intro t u htu
  apply min'_le
  have h := min'_mem (insert H (G.filter fun x => u ≤ F x)) (insert_nonempty _ _)
  rcases mem_insert.mp h with h|h
  · exact mem_insert.mpr (.inl h)
  · exact mem_insert.mpr (.inr (mem_filter.mpr
      ⟨(mem_filter.mp h).1, htu.trans (mem_filter.mp h).2⟩))

theorem quant_le_iff {G : Finset ℝ} {H x t : ℝ} {F : ℝ → ℝ}
    (hF : Monotone F) (hx : x ∈ G) (hH : x < H) :
    quant G H F t ≤ x ↔ t ≤ F x := by
  constructor
  · intro h
    have hq := min'_mem (insert H (G.filter fun a => t ≤ F a)) (insert_nonempty _ _)
    rcases mem_insert.mp hq with e|e
    · exact False.elim (hH.not_ge (e.symm.le.trans h))
    · exact (mem_filter.mp e).2.trans (hF h)
  · intro h
    exact min'_le _ _ (mem_insert.mpr (.inr (mem_filter.mpr ⟨hx, h⟩)))

/-- First pooled value strictly above the cut, with the upper endpoint as fallback. -/
def nextCut (G : Finset ℝ) (H x : ℝ) : ℝ :=
  (insert H (G.filter fun y => x < y)).min' (insert_nonempty _ _)

def gap (G : Finset ℝ) (H x : ℝ) : ℝ := nextCut G H x - x

theorem nextCut_mem (G : Finset ℝ) (H x : ℝ) : nextCut G H x ∈ insert H G := by
  exact (insert_subset_insert H (filter_subset _ _))
    (min'_mem (insert H (G.filter fun y => x < y)) (insert_nonempty _ _))

theorem lt_nextCut {G : Finset ℝ} {H x : ℝ} (h : x < H) : x < nextCut G H x := by
  have hm := min'_mem (insert H (G.filter fun y => x < y)) (insert_nonempty _ _)
  rcases mem_insert.mp hm with e|e
  · exact h.trans_eq e.symm
  · exact (mem_filter.mp e).2

theorem nextCut_le {G : Finset ℝ} {H x y : ℝ} (h : x < y) (hy : y ∈ insert H G) :
    nextCut G H x ≤ y := by
  apply min'_le
  rcases mem_insert.mp hy with e|e
  · exact mem_insert.mpr (.inl e)
  · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨e, h⟩))

/-- Telescoping the gaps requires neither an enumeration nor distinctness hypotheses
on the unprojected atoms. -/
theorem gap_sum {G : Finset ℝ} {H : ℝ} (hG : ∀ x ∈ G, x < H)
    (a b : ℝ) (ha : a ∈ insert H G) (hb : b ∈ insert H G) (hab : a ≤ b) :
    b - a = ∑ x ∈ G.filter (fun x => a ≤ x ∧ x < b), gap G H x := by
  rcases hab.eq_or_lt with e|h
  · subst b
    simp [show (G.filter (fun x => a ≤ x ∧ x < a)) = ∅ from
      filter_eq_empty_iff.mpr (fun _ _ hp => hp.2.not_ge hp.1)]
  have hbH : b ≤ H := by
    rcases mem_insert.mp hb with h'|h'
    · exact h'.le
    · exact (hG b h').le
  have haH := h.trans_le hbH
  have haG : a ∈ G := (mem_insert.mp ha).resolve_left haH.ne
  have hac : a < nextCut G H a := lt_nextCut haH
  have hcb := nextCut_le h hb
  have heq : G.filter (fun x => a ≤ x ∧ x < b) =
      insert a (G.filter (fun x => nextCut G H a ≤ x ∧ x < b)) := by
    ext x
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hx,hax,hxb⟩
      rcases hax.eq_or_lt with h'|h'
      · exact Or.inl h'.symm
      · exact Or.inr ⟨hx, nextCut_le h' (mem_insert_of_mem hx), hxb⟩
    · rintro (rfl|⟨hx,hcx,hxb⟩)
      · exact ⟨haG,le_rfl,h⟩
      · exact ⟨hx,hac.le.trans hcx,hxb⟩
  have hrec := gap_sum hG (nextCut G H a) b (nextCut_mem G H a) hb hcb
  rw [heq, sum_insert (by simp [hac.not_ge]), ← hrec, gap]
  ring
termination_by (G.filter (fun x => a ≤ x)).card
decreasing_by
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, hac.le.trans (mem_filter.mp hx).2⟩
  · exact fun hsub => hac.not_ge (mem_filter.mp (hsub (mem_filter.mpr ⟨haG,le_rfl⟩))).2

def crossing (F D : ℝ → ℝ) (x : ℝ) : Set ℝ :=
  Set.Ioc (min (F x) (D x)) (max (F x) (D x))

def charge (G : Finset ℝ) (H : ℝ) (F D : ℝ → ℝ) (p : ℕ) (x : ℝ) : ℝ → ℝ :=
  (crossing F D x).indicator (fun _ => gap G H x ^ p)

theorem charge_nonneg {G : Finset ℝ} {H x : ℝ} (F D : ℝ → ℝ) (p : ℕ)
    (hx : x < H) (t : ℝ) : 0 ≤ charge G H F D p x t := by
  apply Set.indicator_nonneg
  intro _ _
  exact pow_nonneg (sub_nonneg.mpr (lt_nextCut hx).le) _

theorem charge_integrable (G : Finset ℝ) (H : ℝ) (F D : ℝ → ℝ) (p : ℕ) (x : ℝ) :
    Integrable (charge G H F D p x) volume := by
  unfold charge crossing
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  exact integrableOn_const measure_Ioc_lt_top.ne

theorem charge_integral (G : Finset ℝ) (H : ℝ) (F D : ℝ → ℝ) (p : ℕ) (x : ℝ) :
    ∫ t, charge G H F D p x t = gap G H x ^ p * |F x - D x| := by
  unfold charge crossing
  rw [integral_indicator measurableSet_Ioc, setIntegral_const,
    Real.volume_real_Ioc_of_le min_le_max, smul_eq_mul, mul_comm]
  rcases le_total (F x) (D x) with h|h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]

theorem quant_gap {G : Finset ℝ} {H : ℝ} {F D : ℝ → ℝ}
    (hG : ∀ x ∈ G, x < H) (hF : Monotone F) (hD : Monotone D) (t : ℝ) :
    |quant G H F t - quant G H D t| = ∑ x ∈ G, charge G H F D 1 x t := by
  let a := quant G H F t
  let b := quant G H D t
  have ha : a ∈ insert H G := quant_mem _ _ _ _
  have hb : b ∈ insert H G := quant_mem _ _ _ _
  have hm : min a b ∈ insert H G := by
    rcases le_total a b with h|h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have hM : max a b ∈ insert H G := by
    rcases le_total a b with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have he : |a - b| = max a b - min a b := by
    rcases le_total a b with h|h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
  change |a - b| = _
  rw [he, gap_sum hG _ _ hm hM min_le_max, sum_filter]
  refine sum_congr rfl ?_
  intro x hx
  have hc : min a b ≤ x ∧ x < max a b ↔ t ∈ crossing F D x := by
    have h1 : a ≤ x ↔ t ≤ F x := quant_le_iff hF hx (hG x hx)
    have h2 : b ≤ x ↔ t ≤ D x := quant_le_iff hD hx (hG x hx)
    simp only [crossing, Set.mem_Ioc, min_le_iff, le_max_iff,
      ← not_le, max_le_iff, le_min_iff, h1, h2]
    exact and_comm
  by_cases ht : t ∈ crossing F D x
  · rw [ite_eq_left (hc.mpr ht)]
    simp [charge, ht]
  · rw [ite_eq_right (mt hc.mp ht)]
    simp [charge, ht]

/-- The crude finite maximum bound costs one extra factor of the number of cuts
compared to Hölder, absorbed into the final constant. -/
theorem sum_pow_bound {G : Finset ℝ} {u : ℝ → ℝ} {p : ℕ} (hp : 0 < p)
    (hu : ∀ x ∈ G, 0 ≤ u x) :
    (∑ x ∈ G, u x)^p ≤ (G.card : ℝ)^p * ∑ x ∈ G, (u x)^p := by
  rcases G.eq_empty_or_nonempty with h|h
  · simp [h, zero_pow hp.ne']
  obtain ⟨a, ha, hmax⟩ := exists_max_image G u h
  have hs : (∑ x ∈ G, u x) ≤ (G.card : ℝ) * u a := by
    simpa [nsmul_eq_mul] using (sum_le_sum (s := G) (g := fun _ => u a) hmax)
  have hu' : ∀ x ∈ G, 0 ≤ (u x)^p := fun x hx => pow_nonneg (hu x hx) _
  calc
    _ ≤ ((G.card : ℝ) * u a)^p := pow_le_pow_left₀ (sum_nonneg hu) hs _
    _ = (G.card : ℝ)^p * (u a)^p := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (single_le_sum hu' ha) (by positivity)

theorem quant_pow_le {G : Finset ℝ} {H : ℝ} {F D : ℝ → ℝ} {p : ℕ}
    (hp : 0 < p) (hG : ∀ x ∈ G, x < H) (hF : Monotone F) (hD : Monotone D) (t : ℝ) :
    |quant G H F t - quant G H D t| ^ p ≤
      (G.card : ℝ)^p * ∑ x ∈ G, charge G H F D p x t := by
  rw [quant_gap hG hF hD]
  apply (sum_pow_bound hp (fun x hx => charge_nonneg (G := G) F D 1 (hG x hx) t)).trans
  apply le_of_eq
  congr 1
  refine sum_congr rfl ?_
  intro x hx
  by_cases h : t ∈ crossing F D x
  · simp [charge, h]
  · simp [charge, h, zero_pow hp.ne']

theorem quant_integrable {G : Finset ℝ} {H : ℝ} {F D : ℝ → ℝ} {p : ℕ}
    (hp : 0 < p) (hG : ∀ x ∈ G, x < H) (hF : Monotone F) (hD : Monotone D) :
    Integrable (fun t => |quant G H F t - quant G H D t| ^ p) volume := by
  have hI := (integrable_finsetSum G (fun x _ => charge_integrable G H F D p x)).const_mul
    ((G.card : ℝ)^p)
  apply hI.mono'
  · have hm : Measurable (fun t => |quant G H F t - quant G H D t|) :=
      continuous_abs.measurable.comp ((quant_mono G H F).measurable.sub (quant_mono G H D).measurable)
    exact (hm.pow_const p).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact quant_pow_le hp hG hF hD t

/-- Integrate the gap charges. No extension of the measures to a continuous transport
problem is required. -/
theorem quant_integral_le {G : Finset ℝ} {H : ℝ} {F D : ℝ → ℝ} {p : ℕ}
    (hp : 0 < p) (hG : ∀ x ∈ G, x < H) (hF : Monotone F) (hD : Monotone D) :
    ∫ t in Set.Ioo (0 : ℝ) 1, |quant G H F t - quant G H D t| ^ p ≤
      (G.card : ℝ)^p * ∑ x ∈ G, gap G H x ^ p * |F x - D x| := by
  have hq := quant_integrable hp hG hF hD
  have hs := integrable_finsetSum G (fun x _ => charge_integrable G H F D p x)
  calc
    _ ≤ ∫ t, |quant G H F t - quant G H D t| ^ p := by
      exact integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall fun _ => pow_nonneg (abs_nonneg _) _) hq
    _ ≤ ∫ t, (G.card : ℝ)^p * ∑ x ∈ G, charge G H F D p x t :=
      integral_mono hq (hs.const_mul _) (quant_pow_le hp hG hF hD)
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum G (fun x _ => charge_integrable G H F D p x)]
      simp_rw [charge_integral]

abbrev Node := ℝ × ℝ

/-- Monomial evaluation by the heat semigroup, in the parametrization (mean, variance).
For nonnegative variance this is the raw Gaussian moment formula. -/
def heat (z : Node) (j : ℕ) : ℝ :=
  ∑ i ∈ range (j / 2 + 1),
    ((j.factorial : ℝ) / (i.factorial * ((j - 2 * i).factorial : ℝ))) *
      (z.2 / 2)^i * z.1^(j - 2 * i)

def scale (c : ℝ) (z : Node) : Node := (c * z.1, c^2 * z.2)

theorem scale_injective {c : ℝ} (hc : 0 < c) : Function.Injective (scale c) := by
  intro x y h
  exact Prod.ext (mul_left_cancel₀ hc.ne' (congrArg Prod.fst h))
    (mul_left_cancel₀ (pow_pos hc 2).ne' (congrArg Prod.snd h))

theorem heat_scale (z : Node) (j : ℕ) (c : ℝ) :
    heat (scale c z) j = c^j * heat z j := by
  unfold heat scale
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have hij : 2*i + (j - 2*i) = j := by
    have := mem_range.mp hi
    omega
  have hc : c^j = (c^2)^i * c^(j-2*i) := by
    rw [← pow_mul, ← pow_add, hij]
  simp only [mul_div_assoc, mul_pow]
  rw [hc]
  ring

def raw (s : Finset Node) (w : Node → ℝ) (j : ℕ) : ℝ :=
  ∑ z ∈ s, w z * heat z j

/-- The interpolation input at a fixed node and degree budget. The map Z lets us
use normalized coordinates for interpolation while keeping the original indices.
The binary label is the predicate L; only its true side requires bounded means.
The original cut lemma implies this version by zero-padding the coefficient vector. -/
def CutBound (m p : ℕ) (K : ℝ) : Prop :=
  ∀ (s : Finset Node) (Z : Node → Node) (L : Node → Prop) [DecidablePred L] (Δ : ℝ),
    s.card ≤ m → Function.Injective Z → 0 < Δ → Δ ≤ 1 →
    (∀ z ∈ s, |(Z z).2| ≤ 1) →
    (∀ z ∈ s, L z → |(Z z).1| ≤ 1) →
    (∀ z ∈ s, ∀ z' ∈ s, L z → ¬ L z' →
      Δ ≤ max |(Z z).1 - (Z z').1| (Real.sqrt |(Z z).2 - (Z z').2|)) →
    ∃ f : Fin (p+1) → ℝ, (∑ j, |f j|) ≤ K * (Δ⁻¹)^p ∧
      ∀ z ∈ s, (∑ j, f j * heat (Z z) j.val) = if L z then 1 else 0

theorem cdf_expansion {s : Finset Node} {κ : Node → ℝ} {x c : ℝ} {p : ℕ}
    {f : Fin (p+1) → ℝ}
    (hf : ∀ z ∈ s, (∑ j, f j * heat (scale c z) j.val) =
      if κ z ≤ x then 1 else 0) (w : Node → ℝ) :
    cdf s κ w x = ∑ j, f j * c^j.val * raw s w j.val := by
  unfold cdf raw
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin (p+1))))]
  refine sum_congr rfl ?_
  intro z hz
  rw [← hf z hz, mul_sum]
  refine sum_congr rfl ?_
  intro j _
  rw [heat_scale]
  ring

theorem cdf_error {s : Finset Node} {κ u v : Node → ℝ} {x c ε : ℝ} {p : ℕ}
    {f : Fin (p+1) → ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hm : ∀ j ≤ p, |raw s u j - raw s v j| ≤ ε)
    (hf : ∀ z ∈ s, (∑ j, f j * heat (scale c z) j.val) =
      if κ z ≤ x then 1 else 0) :
    |cdf s κ u x - cdf s κ v x| ≤ (∑ j, |f j|) * ε := by
  rw [cdf_expansion hf u, cdf_expansion hf v, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  rw [← mul_sub, abs_mul, abs_mul, abs_of_pos (pow_pos hc _)]
  have hj : c^j.val ≤ 1 := pow_le_one₀ hc.le hc1
  exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hj)
    (hm _ (Nat.le_of_lt_succ j.isLt)) (abs_nonneg _) (abs_nonneg _)

def kappa (H : ℝ) (z : Node) : ℝ := min H ((1 + z.1)^2 + z.2)

theorem cut_bounds {s : Finset Node} {H : ℝ} (hH : 1 ≤ H)
    (hs : ∀ z ∈ s, 0 ≤ z.2 ∧ z.2 ≤ H) :
    ∀ x ∈ cuts s (kappa H) H, 0 ≤ x ∧ x < H := by
  intro x hx
  obtain ⟨hn, hm⟩ := mem_erase.mp hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
  exact ⟨le_min (by linarith) (add_nonneg (sq_nonneg _) (hs z hz).1),
    lt_of_le_of_ne (min_le_left _ _) hn⟩

theorem below_cut {z : Node} {H x : ℝ} (hx : x < H) (hz : 0 ≤ z.2)
    (h : kappa H z ≤ x) :
    (1 + z.1)^2 + z.2 ≤ x ∧ |1 + z.1| ≤ Real.sqrt H ∧ |z.1| ≤ 1 + Real.sqrt H := by
  have ha := (min_le_iff.mp h).resolve_left hx.not_ge
  have hb : |1 + z.1| ≤ Real.sqrt H := by
    have hs : (1 + z.1)^2 ≤ H := by linarith
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hs
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  exact ⟨ha, hb, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Compare the statistic with parabolic distance after scaling. The quadratic
expansion only uses the mean on the lower side of the gap. -/
theorem gap_separation {H x y : ℝ} {z w : Node} (hH : 1 ≤ H)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ H) (hz : 0 ≤ z.2)
    (h1 : kappa H z ≤ x) (h2 : y ≤ kappa H w) :
    let Z := scale (2 * Real.sqrt H)⁻¹
    (y - x) / (8 * H) ≤ max |(Z z).1 - (Z w).1| (Real.sqrt |(Z z).2 - (Z w).2|) := by
  have hH0 : 0 < H := by linarith
  let d := 2 * Real.sqrt H
  have hd : 0 < d := by unfold d; positivity
  have hd2 : d^2 = 4 * H := by
    unfold d
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ H)]
    ring
  let Δ := (y - x) / (8 * H)
  have hΔ : 0 < Δ := div_pos (sub_pos.mpr hxy) (by positivity)
  have hΔ' : Δ ≤ 1 / 2 := by
    unfold Δ
    rw [div_le_iff₀ (by positivity : 0 < 8 * H)]
    linarith
  have hΔe : 8 * H * Δ = y - x := mul_div_cancel₀ _ (by positivity : 8 * H ≠ 0)
  obtain ⟨hlo,habs,_⟩ := below_cut (hxy.trans_le hy) hz h1
  have hhi : y ≤ (1 + w.1)^2 + w.2 := h2.trans (min_le_right _ _)
  change Δ ≤ max |d⁻¹ * z.1 - d⁻¹ * w.1| (Real.sqrt |(d⁻¹)^2 * z.2 - (d⁻¹)^2 * w.2|)
  by_contra h
  obtain ⟨hm, hv⟩ := max_lt_iff.mp (lt_of_not_ge h)
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hd), inv_mul_lt_iff₀ hd] at hm
  have hv' := pow_lt_pow_left₀ hv (Real.sqrt_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  rw [Real.sq_sqrt (abs_nonneg _), ← mul_sub, abs_mul,
    abs_of_pos (pow_pos (inv_pos.mpr hd) _), inv_pow, inv_mul_lt_iff₀ (pow_pos hd _)] at hv'
  have hq : (w.1 - z.1)^2 ≤ d^2 * Δ^2 := by
    rw [← mul_pow, ← sq_abs (w.1 - z.1), abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) hm.le _
  have hl : 2 * (1+z.1) * (w.1-z.1) ≤ d^2 * Δ := by
    calc
      _ ≤ |2 * (1+z.1) * (w.1-z.1)| := le_abs_self _
      _ = 2 * |1+z.1| * |z.1-w.1| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_sub_comm]
      _ ≤ d * (d * Δ) := mul_le_mul (by unfold d; linarith) hm.le (abs_nonneg _) hd.le
      _ = _ := by ring
  have hh : w.2 - z.2 < d^2 * Δ^2 := by
    rw [abs_sub_comm] at hv'
    exact (le_abs_self _).trans_lt hv'
  have hc : 2 * d^2 * Δ^2 ≤ d^2 * Δ := by
    nlinarith [mul_le_mul_of_nonneg_left hΔ' (show 0 ≤ d^2 * Δ by positivity)]
  have hde : 2 * d^2 * Δ = y-x := by rw [hd2]; linarith
  nlinarith only [hlo,hhi,hq,hl,hh,hc,hde]

/-- Local interpolation suffices for transport. Only positive scalings of
this particular support occur in the proof. -/
def ScaledCutBound (s : Finset Node) (p : ℕ) (K : ℝ) : Prop :=
  ∀ (c : ℝ), 0 < c → ∀ (L : Node → Prop) [DecidablePred L] (Δ : ℝ),
    0 < Δ → Δ ≤ 1 →
    (∀ z ∈ s, |(scale c z).2| ≤ 1) →
    (∀ z ∈ s, L z → |(scale c z).1| ≤ 1) →
    (∀ z ∈ s, ∀ y ∈ s, L z → ¬ L y →
      Δ ≤ max |(scale c z).1 - (scale c y).1| (Real.sqrt |(scale c z).2 - (scale c y).2|)) →
    ∃ f : Fin (p+1) → ℝ, (∑ j, |f j|) ≤ K * (Δ⁻¹)^p ∧
      ∀ z ∈ s, (∑ j, f j * heat (scale c z) j.val) = if L z then 1 else 0

theorem CutBound.scaled {s : Finset Node} {p m : ℕ} {K : ℝ}
    (hc : CutBound m p K) (hcard : s.card ≤ m) : ScaledCutBound s p K := by
  intro c hpos L inst Δ
  exact hc s (scale c) L Δ hcard (scale_injective hpos)

theorem one_gap_scaled {s : Finset Node} {H K ε : ℝ} {p : ℕ} {u v : Node → ℝ}
    (hH : 1 ≤ H) (hε : 0 ≤ ε)
    (hs : ∀ z ∈ s, 0 ≤ z.2 ∧ z.2 ≤ H)
    (hc : ScaledCutBound s p K) (hm : ∀ j ≤ p, |raw s u j - raw s v j| ≤ ε)
    (x : ℝ) (hx : x ∈ cuts s (kappa H) H) :
    gap (cuts s (kappa H) H) H x ^ p *
      |cdf s (kappa H) u x - cdf s (kappa H) v x| ≤ K * (8 * H)^p * ε := by
  have hH0 : 0 < H := by linarith
  let G := cuts s (kappa H) H
  let y := nextCut G H x
  obtain ⟨hx0,hxH⟩ := cut_bounds hH hs x hx
  have hxy : x < y := lt_nextCut hxH
  have hyH : y ≤ H := nextCut_le hxH (mem_insert_self _ _)
  let Δ := (y-x)/(8*H)
  have hΔ : 0 < Δ := div_pos (sub_pos.mpr hxy) (by positivity)
  have hΔ1 : Δ ≤ 1 := by
    unfold Δ
    rw [div_le_iff₀ (by positivity : 0 < 8 * H)]
    linarith
  let d := 2 * Real.sqrt H
  have hsqrt : 1 ≤ Real.sqrt H := by simpa using Real.sqrt_le_sqrt hH
  have hd : 1 ≤ d := by unfold d; linarith
  have hd0 : 0 < d := by linarith
  have hd2 : d^2 = 4 * H := by
    unfold d
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ H)]
    ring
  let Z := scale d⁻¹
  let L := fun z => kappa H z ≤ x
  have hV : ∀ z ∈ s, |(Z z).2| ≤ 1 := by
    intro z hz
    obtain ⟨hz0,hz1⟩ := hs z hz
    change |(d⁻¹)^2 * z.2| ≤ 1
    rw [abs_of_nonneg (by positivity), inv_pow, inv_mul_le_iff₀ (pow_pos hd0 _), hd2]
    linarith
  have hM : ∀ z ∈ s, L z → |(Z z).1| ≤ 1 := by
    intro z hz hl
    have h := (below_cut hxH (hs z hz).1 hl).2.2
    change |d⁻¹ * z.1| ≤ 1
    rw [abs_mul, abs_of_pos (inv_pos.mpr hd0), inv_mul_le_iff₀ hd0]
    unfold d
    linarith
  have hsep : ∀ z ∈ s, ∀ z' ∈ s, L z → ¬ L z' →
      Δ ≤ max |(Z z).1 - (Z z').1| (Real.sqrt |(Z z).2 - (Z z').2|) := by
    intro z hz w hw hl hr
    have hwG : kappa H w ∈ insert H G := by
      by_cases e : kappa H w = H
      · exact mem_insert.mpr (.inl e)
      · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨e, mem_image_of_mem _ hw⟩))
    exact gap_separation hH hx0 hxy hyH (hs z hz).1 hl (nextCut_le (lt_of_not_ge hr) hwG)
  have hi := inv_pos.mpr hd0
  obtain ⟨f,hf,he⟩ := hc d⁻¹ hi (fun z => kappa H z ≤ x) Δ hΔ hΔ1 hV hM hsep
  have hi1 : d⁻¹ ≤ 1 := by
    simpa using (inv_le_inv₀ hd0 zero_lt_one).mpr hd
  have hb := cdf_error (κ := kappa H) (x := x) hi hi1 hm he
  have hg : 0 < y - x := sub_pos.mpr hxy
  have hcancel : (y - x) * Δ⁻¹ = 8 * H := by
    unfold Δ
    rw [inv_div, mul_div_cancel₀ _ hg.ne']
  calc
    _ ≤ (y-x)^p * (K * (Δ⁻¹)^p * ε) :=
      mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right hf hε)) (pow_nonneg hg.le _)
    _ = K * ((y-x) * Δ⁻¹)^p * ε := by rw [mul_pow]; ring
    _ = _ := by rw [hcancel]

theorem one_gap {s : Finset Node} {H K ε : ℝ} {m p : ℕ} {u v : Node → ℝ}
    (hH : 1 ≤ H) (hε : 0 ≤ ε) (hcard : s.card ≤ m)
    (hs : ∀ z ∈ s, 0 ≤ z.2 ∧ z.2 ≤ H)
    (hc : CutBound m p K) (hm : ∀ j ≤ p, |raw s u j - raw s v j| ≤ ε)
    (x : ℝ) (hx : x ∈ cuts s (kappa H) H) :
    gap (cuts s (kappa H) H) H x ^ p *
      |cdf s (kappa H) u x - cdf s (kappa H) v x| ≤ K * (8 * H)^p * ε := by
  exact one_gap_scaled hH hε hs (hc.scaled hcard) hm x hx

/-- Quantile stack for a pooled support and a mass function. -/
def stack (s : Finset Node) (H : ℝ) (u : Node → ℝ) : ℝ → ℝ :=
  quant (cuts s (kappa H) H) H (cdf s (kappa H) u)

/-- Reduction of transport to interpolation. For m = 2k, p = 4k-2 and
K = (Ck)^(32k) the extra factor m^(p+1) fits the exponent 40k. -/
theorem transport_of_scaled_cut {s : Finset Node} {H K ε : ℝ} {m p : ℕ} {u v : Node → ℝ}
    (hH : 1 ≤ H) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hp : 0 < p) (hcard : s.card ≤ m)
    (hs : ∀ z ∈ s, 0 ≤ z.2 ∧ z.2 ≤ H)
    (hu : ∀ z ∈ s, 0 ≤ u z) (hv : ∀ z ∈ s, 0 ≤ v z)
    (hc : ScaledCutBound s p K) (hm : ∀ j ≤ p, |raw s u j - raw s v j| ≤ ε) :
    ∫ t in Set.Ioo (0 : ℝ) 1, |stack s H u t - stack s H v t| ^ p ≤
      (m : ℝ)^(p+1) * K * (8*H)^p * ε := by
  let G := cuts s (kappa H) H
  have hH0 : 0 < H := by linarith
  have hG : ∀ x ∈ G, x < H := fun x hx => (cut_bounds hH hs x hx).2
  have hn : G.card ≤ m := by
    unfold G cuts
    exact card_erase_le.trans (card_image_le.trans hcard)
  have hn' : (G.card : ℝ) ≤ m := by exact_mod_cast hn
  refine (quant_integral_le hp hG (cdf_mono (κ := kappa H) hu)
    (cdf_mono (κ := kappa H) hv)).trans ?_
  calc
    _ ≤ (G.card : ℝ)^p * ∑ _x ∈ G, K * (8*H)^p * ε :=
      mul_le_mul_of_nonneg_left (sum_le_sum (one_gap_scaled hH hε hs hc hm)) (by positivity)
    _ = (G.card : ℝ)^(p+1) * K * (8*H)^p * ε := by
      rw [sum_const, nsmul_eq_mul, pow_succ]
      ring
    _ ≤ _ := by gcongr

theorem transport_of_cut {s : Finset Node} {H K ε : ℝ} {m p : ℕ} {u v : Node → ℝ}
    (hH : 1 ≤ H) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hp : 0 < p) (hcard : s.card ≤ m)
    (hs : ∀ z ∈ s, 0 ≤ z.2 ∧ z.2 ≤ H)
    (hu : ∀ z ∈ s, 0 ≤ u z) (hv : ∀ z ∈ s, 0 ≤ v z)
    (hc : CutBound m p K) (hm : ∀ j ≤ p, |raw s u j - raw s v j| ≤ ε) :
    ∫ t in Set.Ioo (0 : ℝ) 1, |stack s H u t - stack s H v t| ^ p ≤
      (m : ℝ)^(p+1) * K * (8*H)^p * ε := by
  exact transport_of_scaled_cut hH hK hε hp hcard hs hu hv (hc.scaled hcard) hm

/-- Simultaneous control over any finite collection of directions. The event is
stated using an existential quantifier, avoiding a convention for the maximum
of an empty family. -/
theorem simultaneous {ι : Type*} [Fintype ι] {p : ℕ} {δ M : ℝ}
    (hδ : 0 < δ) (e : ι → ℝ → ℝ)
    (hI : ∀ i, IntegrableOn (fun t => |e i t| ^ p) (Set.Ioo 0 1) volume)
    (hB : ∀ i, ∫ t in Set.Ioo (0 : ℝ) 1, |e i t| ^ p ≤ M)
    (hMeas : ∀ i, Measurable (e i)) :
    let bad := {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ i, δ < |e i t|}
    volume.real bad ≤ (Fintype.card ι : ℝ) * M / δ^p := by
  let bad := {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ i, δ < |e i t|}
  have hsub : bad ⊆ Set.Ioo 0 1 := fun _ h => h.1
  have hb : MeasurableSet bad := by
    have heq : bad = Set.Ioo 0 1 ∩ ⋃ i, {t | δ < |e i t|} := by
      ext t
      simp [bad]
    rw [heq]
    exact measurableSet_Ioo.inter (MeasurableSet.iUnion fun i =>
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (hMeas i)))
  have hi : IntegrableOn (fun _ => δ^p) bad volume :=
    integrableOn_const (lt_of_le_of_lt (measure_mono hsub) measure_Ioo_lt_top).ne
  have hs : IntegrableOn (fun t => ∑ i, |e i t| ^ p) (Set.Ioo 0 1) volume :=
    integrable_finsetSum univ (fun i _ => hI i)
  change volume.real bad ≤ _
  apply (le_div_iff₀ (pow_pos hδ p)).mpr
  calc
    _ = ∫ _t in bad, δ^p := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ t in bad, ∑ i, |e i t|^p := by
      apply integral_mono_ae hi (hs.mono_set hsub)
      filter_upwards [ae_restrict_mem hb] with t ht
      obtain ⟨i, hi'⟩ := ht.2
      exact (pow_le_pow_left₀ hδ.le hi'.le p).trans (single_le_sum
        (fun j _ => pow_nonneg (abs_nonneg (e j t)) _) (mem_univ i))
    _ ≤ ∫ t in Set.Ioo (0 : ℝ) 1, ∑ i, |e i t|^p :=
      integral_mono_measure (Measure.restrict_mono hsub le_rfl)
        (Filter.Eventually.of_forall fun _ => sum_nonneg fun _ _ =>
          pow_nonneg (abs_nonneg _) _) hs
    _ ≤ _ := by
      rw [integral_finsetSum univ (f := fun i t => |e i t|^p) (fun i _ => hI i)]
      simpa [nsmul_eq_mul] using sum_le_sum (s := univ) (g := fun _ => M) (fun i _ => hB i)

/-- The paper's choice of degree and exponent, conditional on the cut bound.
There is no lower bound on the masses of individual atoms. -/
theorem transport_4k {s : Finset Node} {H C ε : ℝ} {k : ℕ} {u v : Node → ℝ}
    (hH : 1 ≤ H) (hC : 2 ≤ C) (hε : 0 ≤ ε) (hk : 1 ≤ k) (hcard : s.card ≤ 2*k)
    (hs : ∀ z ∈ s, 0 ≤ z.2 ∧ z.2 ≤ H)
    (hu : ∀ z ∈ s, 0 ≤ u z) (hv : ∀ z ∈ s, 0 ≤ v z)
    (hc : CutBound (2*k) (4*k-2) ((C*k)^(32*k)))
    (hm : ∀ j ≤ 4*k-2, |raw s u j - raw s v j| ≤ ε) :
    ∫ t in Set.Ioo (0 : ℝ) 1, |stack s H u t - stack s H v t| ^ (4*k-2) ≤
      (C*k)^(40*k) * (8*H)^(4*k-2) * ε := by
  have hC0 : 0 < C := by linarith
  have hH0 : 0 < H := by linarith
  have h1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have h2 : 1 ≤ C*k := one_le_mul_of_one_le_of_one_le (by linarith) h1
  have h3 : ((2*k : ℕ) : ℝ) ≤ C*k := by
    push_cast
    exact mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)
  refine (transport_of_cut (p := 4*k-2) (K := (C*k)^(32*k)) hH (by positivity) hε (by omega) hcard hs hu hv hc hm).trans ?_
  apply mul_le_mul_of_nonneg_right _ hε
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (C*k)^(4*k-2+1) * (C*k)^(32*k) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h3 _) (by positivity)
    _ = (C*k)^((4*k-2+1)+32*k) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ h2 (by omega)

/-- Application to a collection of pairs of fitted and true laws. Every direction
has its own support. All directions use the same quantile variable t. -/
theorem coupled {ι : Type*} [Fintype ι] {H C ε δ : ℝ} {k : ℕ}
    (s : ι → Finset Node) (u v : ι → Node → ℝ)
    (hδ : 0 < δ) (hH : 1 ≤ H) (hC : 2 ≤ C) (hε : 0 ≤ ε) (hk : 1 ≤ k)
    (hcard : ∀ i, (s i).card ≤ 2*k)
    (hs : ∀ i, ∀ z ∈ s i, 0 ≤ z.2 ∧ z.2 ≤ H)
    (hu : ∀ i, ∀ z ∈ s i, 0 ≤ u i z) (hv : ∀ i, ∀ z ∈ s i, 0 ≤ v i z)
    (hc : CutBound (2*k) (4*k-2) ((C*k)^(32*k)))
    (hm : ∀ i, ∀ j ≤ 4*k-2, |raw (s i) (u i) j - raw (s i) (v i) j| ≤ ε) :
    volume.real {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ i, δ < |stack (s i) H (u i) t - stack (s i) H (v i) t|} ≤
      (Fintype.card ι : ℝ) * ((C*k)^(40*k) * (8*H)^(4*k-2) * ε) / δ^(4*k-2) := by
  let e := fun i t => stack (s i) H (u i) t - stack (s i) H (v i) t
  refine simultaneous (p := 4*k-2) (M := (C*k)^(40*k) * (8*H)^(4*k-2) * ε) hδ e ?_ ?_ ?_
  · intro i
    have hG : ∀ x ∈ cuts (s i) (kappa H) H, x < H :=
      fun x hx => (cut_bounds hH (hs i) x hx).2
    exact (quant_integrable (p := 4*k-2) (by omega) hG
      (cdf_mono (κ := kappa H) (hu i)) (cdf_mono (κ := kappa H) (hv i))).integrableOn
  · intro i
    exact transport_4k hH hC hε hk (hcard i) (hs i) (hu i) (hv i) hc (hm i)
  · intro i
    unfold e stack
    exact (quant_mono _ _ _).measurable.sub (quant_mono _ _ _).measurable

#print axioms quant_integral_le
#print axioms transport_of_cut
#print axioms simultaneous
#print axioms coupled

end GMM.Transport
end
end PartTransport


/-! ## GaussianMoments -/
section PartGaussianMoments




/-!
The generating function of the scalar Gaussian satisfies a first order
differential equation. Its iterated derivatives give a three-term recurrence,
which the explicit factorial formula used in `heat` satisfies as well.
-/
noncomputable section
namespace GMM.Transport
open ProbabilityTheory MeasureTheory Finset
open scoped NNReal

private def summand (z : Node) (n i : ℕ) : ℝ :=
  ((n.factorial : ℝ) / (i.factorial * ((n - 2 * i).factorial : ℝ))) *
    (z.2 / 2)^i * z.1^(n - 2 * i)

private theorem linear_summand (z : Node) (n i : ℕ) (hi : 2*i ≤ n+1) :
    (((n+2-2*i : ℕ):ℝ) / (n+2)) * summand z (n+2) i =
      z.1 * summand z (n+1) i := by
  have he : n+2-2*i = n+1-2*i+1 := by omega
  unfold summand
  rw [he, Nat.factorial_succ (n+1), Nat.factorial_succ (n+1-2*i), pow_succ z.1]
  simp only [Nat.cast_mul, Nat.cast_succ]
  field_simp
  ring

private theorem variance_summand (z : Node) (n i : ℕ) :
    (2*((i+1 : ℕ):ℝ) / (n+2)) * summand z (n+2) (i+1) =
      (n+1:ℝ) * z.2 * summand z n i := by
  unfold summand
  rw [show n+2-2*(i+1) = n-2*i by omega, Nat.factorial_succ (n+1),
    Nat.factorial_succ n, Nat.factorial_succ i, pow_succ (z.2/2)]
  simp only [Nat.cast_mul, Nat.cast_succ]
  field_simp
  ring

theorem heat_recurrence (z : Node) (n : ℕ) :
    heat z (n+2) = z.1 * heat z (n+1) + (n+1:ℝ) * z.2 * heat z n := by
  let r := (n+2)/2+1
  let f (i : ℕ) := (((n+2-2*i : ℕ):ℝ) / (n+2)) * summand z (n+2) i
  let g (i : ℕ) := (2*(i:ℝ) / (n+2)) * summand z (n+2) i
  have hf : ∑ i ∈ range r, f i = z.1 * heat z (n+1) := by
    have hsub : range ((n+1)/2+1) ⊆ range r := range_mono (by unfold r; omega)
    rw [← sum_subset hsub, heat, mul_sum]
    · refine sum_congr rfl ?_
      intro i hi
      exact linear_summand z n i (by rw [mem_range] at hi; omega)
    · intro i hi hn
      simp only [mem_range, r] at hi hn
      simp [f, show n+2-2*i = 0 by omega]
  have hg : ∑ i ∈ range r, g i = (n+1:ℝ)*z.2 * heat z n := by
    rw [show r = n/2+1+1 by unfold r; omega, sum_range_succ', show g 0 = 0 by simp [g],
      add_zero, heat, mul_sum]
    exact sum_congr rfl (fun i _ => variance_summand z n i)
  change ∑ i ∈ range r, summand z (n+2) i = _
  rw [← hf, ← hg, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i hi
  simp only [r, mem_range] at hi
  unfold f g
  rw [← add_mul, ← add_div, Nat.cast_sub (by omega)]
  push_cast
  rw [show (n:ℝ)+2-2*i+2*i = n+2 by ring, div_self (by positivity), one_mul]

private theorem gaussian_interior (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    t ∈ interior (integrableExpSet id (gaussianReal m v)) := by
  rw [integrableExpSet_id_gaussianReal, interior_univ]
  exact Set.mem_univ t

private def jet (m : ℝ) (v : ℝ≥0) (n : ℕ) : ℝ → ℝ :=
  iteratedDeriv n (mgf id (gaussianReal m v))

private theorem jet_deriv (m : ℝ) (v : ℝ≥0) (n : ℕ) (t : ℝ) :
    HasDerivAt (jet m v n) (jet m v (n+1) t) t := by
  unfold jet
  rw [iteratedDeriv_succ]
  exact (differentiableAt_iteratedDeriv_mgf (gaussian_interior m v t) n).hasDerivAt

private theorem jet_zero (m : ℝ) (v : ℝ≥0) :
    jet m v 0 = fun t => Real.exp (m*t + (v:ℝ)*t^2/2) := by
  unfold jet
  rw [iteratedDeriv_zero, mgf_id_gaussianReal]

private theorem jet_step (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    jet m v (n+1) = fun t => (m+(v:ℝ)*t) * jet m v n t +
      (n:ℝ) * (v:ℝ) * jet m v (n-1) t := by
  induction n with
  | zero =>
    funext t
    have h := jet_deriv m v 0 t
    rw [jet_zero] at h
    have d : HasDerivAt (fun y : ℝ => m*y + (v:ℝ)*y^2/2) (m+(v:ℝ)*t) t := by
      convert ((hasDerivAt_id' t).const_mul m).add
        ((((hasDerivAt_id' t).pow 2).const_mul (v:ℝ)).div_const 2) using 1
      norm_num
      ring
    rw [h.unique d.exp, jet_zero]
    simp
    ring
  | succ n ih =>
    funext t
    have h := jet_deriv m v (n+1) t
    rw [ih] at h
    have hd : HasDerivAt (fun y : ℝ => m+(v:ℝ)*y) (v:ℝ) t := by
      simpa using (((hasDerivAt_id' t).const_mul (v:ℝ)).const_add m)
    have hh := (hd.mul (jet_deriv m v n t)).add
      ((jet_deriv m v (n-1) t).const_mul ((n:ℝ)*(v:ℝ)))
    rw [h.unique hh]
    cases n <;> simp <;> ring

private theorem jet_at_zero (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    jet m v n 0 = heat (m,(v:ℝ)) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [jet_zero, heat]
  | one =>
    rw [show 1 = 0+1 from rfl, jet_step m v 0, jet_zero]
    norm_num [heat]
  | more n ih ih' =>
    rw [heat_recurrence, jet_step m v (n+1)]
    simp [ih,ih']

/-- For all orders, including order zero and degenerate variance, the scalar
Gaussian's ordinary real moments are exactly the heat-polynomial entries. -/
theorem gaussian_moment (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    (∫ x : ℝ, x^n ∂gaussianReal m v) = heat (m,(v:ℝ)) n := by
  rw [← jet_at_zero, jet, iteratedDeriv_mgf_zero (gaussian_interior m v 0) n]
  rfl

#print axioms gaussian_moment

/-- The measure corresponding to the finite pooled scalar support.
Weights may sum to less than one. -/
def scalarLaw (s : Finset Node) (w : Node → ℝ) : Measure ℝ :=
  ∑ z ∈ s, ENNReal.ofReal (w z) • gaussianReal z.1 z.2.toNNReal

/-- All polynomial moments are integrable, even for unbounded means. -/
theorem scalarLaw_integrable (s : Finset Node) (w : Node → ℝ) (n : ℕ) :
    Integrable (fun x : ℝ => x^n) (scalarLaw s w) := by
  rw [scalarLaw, integrable_finsetSum_measure]
  intro z _
  exact (integrable_pow_of_mem_interior_integrableExpSet
    (gaussian_interior z.1 z.2.toNNReal 0) n).smul_measure ENNReal.ofReal_ne_top

/-- Identify the mixed moments in the transport theorem with actual integrals. -/
theorem scalarLaw_moment {s : Finset Node} {w : Node → ℝ}
    (hv : ∀ z ∈ s, 0 ≤ z.2) (hw : ∀ z ∈ s, 0 ≤ w z) (n : ℕ) :
    (∫ x : ℝ, x^n ∂scalarLaw s w) = raw s w n := by
  have h := scalarLaw_integrable s w n
  rw [scalarLaw, integrable_finsetSum_measure] at h
  rw [scalarLaw, integral_finsetSum_measure h, raw]
  refine sum_congr rfl ?_
  intro z hz
  have hvar : (z.2.toNNReal : ℝ) = z.2 := by
    apply Real.coe_toNNReal
    exact hv z hz
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hw z hz),
    gaussian_moment, hvar]

#print axioms scalarLaw_moment

/-- Transport directly from moment errors of the Gaussian measures. The
interpolation hypothesis is the sole remaining input about heat polynomials. -/
theorem transport_scalarLaws {s : Finset Node} {H C ε : ℝ} {k : ℕ} {u v : Node → ℝ}
    (hH : 1 ≤ H) (hC : 2 ≤ C) (hε : 0 ≤ ε) (hk : 1 ≤ k) (hcard : s.card ≤ 2*k)
    (hs : ∀ z ∈ s, 0 ≤ z.2 ∧ z.2 ≤ H)
    (hu : ∀ z ∈ s, 0 ≤ u z) (hv : ∀ z ∈ s, 0 ≤ v z)
    (hc : CutBound (2*k) (4*k-2) ((C*k)^(32*k)))
    (hm : ∀ j ≤ 4*k-2, |(∫ x : ℝ, x^j ∂scalarLaw s u) -
        (∫ x : ℝ, x^j ∂scalarLaw s v)| ≤ ε) :
    ∫ t in Set.Ioo (0 : ℝ) 1, |stack s H u t - stack s H v t| ^ (4*k-2) ≤
      (C*k)^(40*k) * (8*H)^(4*k-2) * ε := by
  refine transport_4k hH hC hε hk hcard hs hu hv hc ?_
  have hvar : ∀ z ∈ s, 0 ≤ z.2 := fun z hz => (hs z hz).1
  intro j hj
  rw [← scalarLaw_moment hvar hu, ← scalarLaw_moment hvar hv]
  exact hm j hj

#print axioms transport_scalarLaws
end GMM.Transport
end
end PartGaussianMoments


/-! ## HeatBasis -/
section PartHeatBasis




/-!
# Polynomial and moment representations of the heat operator

The coordinates of the polynomial interpolant are exactly the test
coefficients on Gaussian moments, including at negative formal times.
-/

noncomputable section
namespace GMM.Transport
open Finset Polynomial
local notation "Poly" => Polynomial ℝ

theorem heat_monomial (z : Node) (n : ℕ) :
    (Interpolation.W z.2 ((X : Poly)^n)).eval z.1 = heat z n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Interpolation.W, heat]
  | one =>
    have h := Interpolation.heat_xmul z.2 0 (1 : Poly)
    simp at h
    simp [Interpolation.W, heat, h]
  | more n ih ih' =>
    rw [Interpolation.W_eq_heat z.2 (n := n+2) (by simp), pow_succ' (X : Poly) (n+1),
      Interpolation.heat_xmul, derivative_X_pow_succ, Interpolation.heat_cmul]
    rw [← Interpolation.W_eq_heat z.2 (p := (X : Poly)^(n+1)) (n := n+2) (by simp),
      ← Interpolation.W_eq_heat z.2 (p := (X : Poly)^n) (n := n+1) (by simp)]
    rw [eval_add, eval_mul, eval_X, ih', eval_mul, eval_C, eval_mul, eval_C, ih,
      heat_recurrence]
    ring

private theorem heat_sum (t : ℝ) (n : ℕ) (f : ℕ → Poly) (r : ℕ) :
    Interpolation.heat t n (∑ j ∈ range r, f j) =
      ∑ j ∈ range r, Interpolation.heat t n (f j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, sum_range_succ, ← ih]
    have h := Interpolation.heat_sub t n ((∑ j ∈ range r, f j) + f r) (f r)
    rw [add_sub_cancel_right] at h
    exact (eq_sub_iff_add_eq.mp h).symm

theorem heat_basis (z : Node) {p : Poly} {n : ℕ} (hp : p.natDegree ≤ n) :
    ∑ j ∈ range (n+1), p.coeff j * heat z j = (Interpolation.W z.2 p).eval z.1 := by
  rw [Interpolation.W_eq_heat z.2 hp]
  conv => rhs; rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
  rw [heat_sum, eval_finsetSum]
  refine sum_congr rfl ?_
  intro j hj
  have hj' : ((X : Poly)^j).natDegree ≤ n := by
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Interpolation.heat_cmul, eval_mul, eval_C, ← Interpolation.W_eq_heat z.2 hj',
    heat_monomial]

theorem coeff_vector {p : Poly} {n : ℕ} (hp : p.natDegree ≤ n) :
    (∑ j : Fin (n+1), |p.coeff j.val|) = Interpolation.coeffNorm p ∧
    ∀ z : Node, (∑ j : Fin (n+1), p.coeff j.val * heat z j.val) =
      (Interpolation.W z.2 p).eval z.1 := by
  constructor
  · rw [Fin.sum_univ_eq_sum_range (fun i => |p.coeff i|), Interpolation.coeffNorm]
    symm
    refine sum_subset (range_mono (Nat.succ_le_succ hp)) ?_
    intro i _ hi
    rw [coeff_eq_zero_of_natDegree_lt (by rw [mem_range] at hi; omega), abs_zero]
  · intro z
    rw [Fin.sum_univ_eq_sum_range (fun i => p.coeff i * heat z i)]
    exact heat_basis z hp

#print axioms heat_basis
#print axioms coeff_vector
end GMM.Transport
end

noncomputable section
namespace GMM.Transport
open Finset Polynomial

/-- A polynomial cut certificate directly on a finite set of parameter pairs. -/
def PolynomialCut (m n : ℕ) (K : ℝ) : Prop :=
  ∀ (s : Finset Node) (L : Node → Prop) [DecidablePred L] (Δ : ℝ),
    s.card ≤ m → 0 < Δ → Δ ≤ 1 →
    (∀ z ∈ s, |z.2| ≤ 1) →
    (∀ z ∈ s, L z → |z.1| ≤ 1) →
    (∀ z ∈ s, ∀ y ∈ s, L z → ¬ L y →
      Δ ≤ max |z.1 - y.1| (Real.sqrt |z.2 - y.2|)) →
    ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ Interpolation.coeffNorm p ≤ K * (Δ⁻¹)^n ∧
      ∀ z ∈ s, (Interpolation.W z.2 p).eval z.1 = if L z then 1 else 0

/-- A polynomial bound on the actual normalized node set suffices for transport.
The normalized labels are transported along the injective coordinate change. -/
theorem cutBound_of_polynomial {m n : ℕ} {K : ℝ} (hc : PolynomialCut m n K) :
    CutBound m n K := by
  intro s Z L inst Δ hcard hZ hd hd1 ht hm hsep
  let M (x : Node) := L (Function.invFun Z x)
  have hM (z : Node) : M (Z z) ↔ L z := by
    unfold M
    rw [Function.leftInverse_invFun hZ z]
  have h₁ : ∀ z ∈ s.image Z, |z.2| ≤ 1 := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact ht a ha
  have h₂ : ∀ z ∈ s.image Z, M z → |z.1| ≤ 1 := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact fun h => hm a ha ((hM a).mp h)
  have h₃ : ∀ z ∈ s.image Z, ∀ y ∈ s.image Z, M z → ¬ M y →
      Δ ≤ max |z.1-y.1| (Real.sqrt |z.2-y.2|) := by
    intro z hz y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [hM, hM]
    exact hsep a ha b hb
  obtain ⟨p,hp,hk,he⟩ := hc (s.image Z) M Δ (card_image_le.trans hcard) hd hd1 h₁ h₂ h₃
  obtain ⟨hn,hb⟩ := coeff_vector hp
  refine ⟨fun j => p.coeff j.val, hn.trans_le hk, ?_⟩
  intro z hz
  rw [hb, he _ (mem_image_of_mem Z hz)]
  simp only [hM]

/-- Unconditional interpolation test for any number of nodes at common time. -/
theorem constant_time_vector {s : Finset Node} (Z : Node → Node) (L : Node → Prop) [DecidablePred L]
    {t Δ : ℝ} {n : ℕ} (ht : |t| ≤ 1) (hd : 0 < Δ) (hd1 : Δ ≤ 1)
    (hcard : s.card ≤ n+1) (hvar : ∀ z ∈ s, (Z z).2 = t)
    (hm : ∀ z ∈ s, L z → |(Z z).1| ≤ 1)
    (hsep : ∀ z ∈ s, ∀ y ∈ s, L z → ¬ L y → Δ ≤ |(Z y).1-(Z z).1|) :
    ∃ f : Fin (n+1) → ℝ, (∑ j, |f j|) ≤ ((n:ℝ)+1)*(((5+2*(n:ℝ))/Δ)^n) ∧
      ∀ z ∈ s, (∑ j, f j * heat (Z z) j.val) = if L z then 1 else 0 := by
  let A := ((s.filter L).toList.map (fun z => (Z z).1))
  let B := ((s.filter (fun z => ¬ L z)).toList.map (fun z => (Z z).1))
  have hlen : A.length + B.length ≤ n+1 := by
    simp only [A, B, List.length_map, Finset.length_toList, card_filter_add_card_filter_not]
    exact hcard
  have ha : ∀ a ∈ A, |a| ≤ 1 := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hz,hL⟩ := mem_filter.mp (mem_toList.mp hz)
    exact hm z hz hL
  have hab : ∀ a ∈ A, ∀ b ∈ B, Δ ≤ |b-a| := by
    intro a ha b hb
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    obtain ⟨hz,hL⟩ := mem_filter.mp (mem_toList.mp hz)
    obtain ⟨hy,hM⟩ := mem_filter.mp (mem_toList.mp hy)
    exact hsep z hz y hy hL hM
  obtain ⟨p,hp,hk,_,_,hA,hB⟩ := Interpolation.cut_common_time ht hd hd1 n A B hlen ha hab
  obtain ⟨hn,hb⟩ := coeff_vector hp
  refine ⟨fun j => p.coeff j.val, hn.trans_le hk, ?_⟩
  intro z hz
  rw [hb, hvar z hz]
  by_cases h : L z
  · rw [ite_eq_left h]
    exact hA (Z z).1 (List.mem_map.mpr ⟨z,mem_toList.mpr (mem_filter.mpr ⟨hz,h⟩),rfl⟩)
  · rw [ite_eq_right h]
    exact hB (Z z).1 (List.mem_map.mpr ⟨z,mem_toList.mpr (mem_filter.mpr ⟨hz,h⟩),rfl⟩)

#print axioms cutBound_of_polynomial
#print axioms constant_time_vector
end GMM.Transport
end

noncomputable section
namespace GMM.Transport
open Finset MeasureTheory

theorem constant_time_scaled {s : Finset Node} {n : ℕ} {t : ℝ}
    (hcard : s.card ≤ n+1) (hvar : ∀ z ∈ s, z.2 = t) :
    ScaledCutBound s n (((n:ℝ)+1)*(5+2*n)^n) := by
  intro c _ L inst Δ hd hd1 hv hm hsep
  have ht : ∃ b : ℝ, |b| ≤ 1 ∧ ∀ z ∈ s, (scale c z).2 = b := by
    rcases s.eq_empty_or_nonempty with h|⟨a,ha⟩
    · exact ⟨0,by norm_num, by simp [h]⟩
    · refine ⟨(scale c a).2, hv a ha, ?_⟩
      intro z hz
      simp only [scale, hvar a ha, hvar z hz]
  obtain ⟨b,hb,hb'⟩ := ht
  have hs : ∀ z ∈ s, ∀ y ∈ s, L z → ¬ L y → Δ ≤ |(scale c y).1-(scale c z).1| := by
    intro z hz y hy hl hr
    have h := hsep z hz y hy hl hr
    rw [abs_sub_comm (scale c y).1]
    rw [hb' z hz, hb' y hy, sub_self, abs_zero, Real.sqrt_zero,
      max_eq_left (abs_nonneg ((scale c z).1-(scale c y).1))] at h
    exact h
  obtain ⟨f,hf,he⟩ := constant_time_vector (scale c) L hb hd hd1 hcard hb' hm hs
  refine ⟨f, ?_, he⟩
  rw [div_eq_mul_inv, mul_pow, ← mul_assoc] at hf
  exact hf

/-- For common variance there is no interpolation assumption. Order n ≥ 1
controls every pooled support with at most n+1 atoms, even when the means have
no a priori bound. The input is an inequality for ordinary measure integrals. -/
theorem transport_common_variance {s : Finset Node} {H ε t : ℝ} {n : ℕ} {u v : Node → ℝ}
    (hH : 1 ≤ H) (hε : 0 ≤ ε) (hn : 0 < n) (hcard : s.card ≤ n+1)
    (ht : 0 ≤ t) (htH : t ≤ H) (hvar : ∀ z ∈ s, z.2 = t)
    (hu : ∀ z ∈ s, 0 ≤ u z) (hv : ∀ z ∈ s, 0 ≤ v z)
    (hm : ∀ j ≤ n, |(∫ x : ℝ, x^j ∂scalarLaw s u) -
        (∫ x : ℝ, x^j ∂scalarLaw s v)| ≤ ε) :
    ∫ r in Set.Ioo (0 : ℝ) 1, |stack s H u r - stack s H v r| ^ n ≤
      (s.card : ℝ)^(n+1) * (((n:ℝ)+1)*(5+2*n)^n) * (8*H)^n * ε := by
  have hs : ∀ z ∈ s, 0 ≤ z.2 ∧ z.2 ≤ H := by
    intro z hz
    rw [hvar z hz]
    exact ⟨ht,htH⟩
  refine transport_of_scaled_cut hH (by positivity) hε hn le_rfl hs hu hv
    (constant_time_scaled hcard hvar) ?_
  have hpos : ∀ z ∈ s, 0 ≤ z.2 := fun z hz => (hs z hz).1
  intro j hj
  rw [← scalarLaw_moment hpos hu, ← scalarLaw_moment hpos hv]
  exact hm j hj

#print axioms constant_time_scaled
#print axioms transport_common_variance
end GMM.Transport
end
end PartHeatBasis


/-! ## MeshTransport -/
section PartMeshTransport




/-!
# From a mixed-time mesh estimate to transport

The analytic hypothesis refers only to heat polynomials and time values.
The distinguished node is chosen at a largest time, then the other nodes
are enumerated without repetition. The polynomial and vector certificates
are derived from this hypothesis.
-/

noncomputable section
namespace GMM.Transport
open Finset MeasureTheory

/-- Mesh estimate uniform over bounded times and all normalized polynomials
up to the interpolation degree. No node locations or labels occur here. -/
def UniformMesh (m p : ℕ) (K : ℝ) : Prop :=
  ∀ (n : ℕ), n+1 ≤ m → ∀ (t : Fin n → ℝ) (z Δ : ℝ),
    (∀ i, |t i| ≤ 1) → |z| ≤ 1 → (∀ i, t i ≤ z) → 0 < Δ → Δ ≤ 1 →
    ∀ q : Polynomial ℝ, 0 < q.natDegree → q.natDegree ≤ 2*n →
      Interpolation.coeffNorm q = 1 → MixedTime.Mesh t z Δ q (K * (Δ⁻¹)^p)⁻¹

theorem polynomialCut_of_mesh {m p : ℕ} {K : ℝ} (hk : 1 ≤ K) (hp : 2*m-2 ≤ p)
    (mesh : UniformMesh m p K) : PolynomialCut m p K := by
  intro s L inst Δ hcard hd hd1 ht hm hsep
  have hinv : 1 ≤ Δ⁻¹ := by simpa using (inv_le_inv₀ zero_lt_one hd).mpr hd1
  have hM : 1 ≤ K * (Δ⁻¹)^p := one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ hinv)
  rcases s.eq_empty_or_nonempty with h|hne
  · refine ⟨0, by simp, ?_, by simp [h]⟩
    simpa [Interpolation.coeffNorm] using (zero_le_one.trans hM)
  obtain ⟨a,ha,hmax⟩ := exists_max_image s Prod.snd hne
  let T := s.erase a
  let n := T.card
  let e : Fin n ≃ ↥T := T.equivFin.symm
  let x (i : Fin n) := (e i).val.1
  let t (i : Fin n) := (e i).val.2
  have hn : n+1 ≤ m := by
    have h := card_erase_add_one ha
    exact h.trans_le hcard
  have hnp : 2*n ≤ p := by omega
  have hi (i : Fin n) : (x i, t i) ∈ s := mem_of_mem_erase (e i).property
  have hd' : Function.Injective (fun i => (x i,t i)) := by
    intro i j hij
    exact e.injective (Subtype.ext hij)
  have he (i : Fin n) : (x i,t i) ≠ (a.1,a.2) :=
    (mem_erase.mp (e i).property).1
  have hz (i : Fin n) : t i ≤ a.2 := hmax _ (hi i)
  obtain ⟨q,hq,hk',hv,_,hlast⟩ :=
    MixedTime.cut_of_mesh x t a.1 a.2 hd' he hz s L hi ha Δ (K * (Δ⁻¹)^p)
      hd hM hm hsep
      (mesh n hn t a.2 Δ (fun i => ht _ (hi i)) (ht _ ha) hz hd hd1)
  refine ⟨q, hq.trans hnp, hk', ?_⟩
  intro z hz'
  by_cases hza : z = a
  · subst z
    exact hlast
  obtain ⟨i,hi'⟩ := e.surjective ⟨z, mem_erase.mpr ⟨hza,hz'⟩⟩
  have hzi : (x i,t i) = z := congrArg Subtype.val hi'
  exact Eq.mp (congrArg (fun w : Node =>
    (Interpolation.W w.2 q).eval w.1 = if L w then 1 else 0) hzi) (hv i)

theorem cutBound_of_mesh {m p : ℕ} {K : ℝ} (hk : 1 ≤ K) (hp : 2*m-2 ≤ p)
    (mesh : UniformMesh m p K) : CutBound m p K :=
  cutBound_of_polynomial (polynomialCut_of_mesh hk hp mesh)

theorem transport_of_mesh {s : Finset Node} {H C ε : ℝ} {k : ℕ} {u v : Node → ℝ}
    (hH : 1 ≤ H) (hC : 2 ≤ C) (hε : 0 ≤ ε) (hk : 1 ≤ k) (hcard : s.card ≤ 2*k)
    (hs : ∀ z ∈ s, 0 ≤ z.2 ∧ z.2 ≤ H)
    (hu : ∀ z ∈ s, 0 ≤ u z) (hv : ∀ z ∈ s, 0 ≤ v z)
    (mesh : UniformMesh (2*k) (4*k-2) ((C*k)^(32*k)))
    (hm : ∀ j ≤ 4*k-2, |(∫ x : ℝ, x^j ∂scalarLaw s u) -
        (∫ x : ℝ, x^j ∂scalarLaw s v)| ≤ ε) :
    ∫ r in Set.Ioo (0 : ℝ) 1, |stack s H u r - stack s H v r| ^ (4*k-2) ≤
      (C*k)^(40*k) * (8*H)^(4*k-2) * ε := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hK : 1 ≤ (C*k)^(32*k) := one_le_pow₀
    (one_le_mul_of_one_le_of_one_le (by linarith) hk')
  exact transport_scalarLaws hH hC hε hk hcard hs hu hv
    (cutBound_of_mesh hK (by omega) mesh) hm

#print axioms polynomialCut_of_mesh
#print axioms transport_of_mesh
end GMM.Transport
end
end PartMeshTransport


/-! ## MeshLocal -/
section PartMeshLocal




/-!
Construction of the horizontal time partition. Two local results remain
analytic hypotheses. The first selects a time with no small critical value
in one prescribed short interval. The second gives a spatial partition
and local root-count laws between two such times.
-/
noncomputable section
namespace GMM.MixedTime
open Finset Polynomial GMM.Interpolation
local notation "Poly" => Polynomial ℝ

def RegularTime (p : Poly) (η u : ℝ) : Prop :=
  ∀ x : ℝ, |x| ≤ 2 → (derivative (W u p)).eval x = 0 → η < |(W u p).eval x|

/-- The time-selection estimate, including avoidance of a prescribed finite set. -/
def TimeSelector (p : Poly) (η h : ℝ) : Prop :=
  ∀ (T : Finset ℝ) (a : ℝ), -2 ≤ a → a+h ≤ 2 →
    ∃ u : ℝ, a < u ∧ u < a+h ∧ u ∉ T ∧ RegularTime p η u

/-- Analytic partition input for a single strip. Positive levels matter
only in cells meeting the bounded spatial window. -/
def SpatialPartition (p : Poly) (Δ η h : ℝ) : Prop :=
  ∀ A B : ℝ, -2 ≤ A → A < B → B ≤ 2 → B-A ≤ 2*h →
    RegularTime p η A → RegularTime p η B →
    ∃ (k : ℕ) (g : ℝ → Fin k),
      (∀ x y, |x| ≤ 1 → g x = g y → |x-y| < Δ) ∧
      (∀ r, CellLaw g p 0 r A B) ∧
      ∀ r, (∃ x, |x| ≤ 1 ∧ g x = r) → ∀ α : ℝ, 0 < α → α ≤ η →
        CellLaw g p α r A B ∧
        cellRoots g p α r A = cellRoots g p 0 r A ∧
        cellRoots g p α r B = cellRoots g p 0 r B

/-- Build bins of length h starting one bin before -1, then stop
at the first upper edge above the latest time. The node assignment
uses the first upper edge strictly above each node, so ties at the
latest time automatically land in the final strip. -/
theorem mesh_of_local {n : ℕ} (t : Fin n → ℝ) (z : ℝ)
    (ht : ∀ i, |t i| ≤ 1) (hz : |z| ≤ 1) (hlast : ∀ i, t i ≤ z)
    (p : Poly) (Δ η h : ℝ) (hh : 0 < h) (hh1 : 2*h ≤ 1) (hhΔ : 2*h < Δ^2)
    (sel : TimeSelector p η h) (spatial : SpatialPartition p Δ η h) :
    Mesh t z Δ p η := by
  classical
  let T := insert z (univ.image t)
  let L (j : ℕ) : ℝ := -1 - h + (j:ℝ)*h
  have hL (j : ℕ) : -2 ≤ L j := by
    unfold L
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hh.le]
  have succL (j : ℕ) : L (j+1) = L j + h := by
    unfold L
    push_cast
    ring
  have bins (j : ℕ) : ∃ u : ℝ, L j < u ∧ u < L j+h ∧
      (L j + h ≤ 2 → u ∉ T ∧ RegularTime p η u) := by
    by_cases hj : L j + h ≤ 2
    · obtain ⟨u,h₁,h₂,h₃,h₄⟩ := sel T _ (hL j) hj
      exact ⟨u,h₁,h₂,fun _ => ⟨h₃,h₄⟩⟩
    · exact ⟨L j + h/2,by linarith,by linarith,fun he => (hj he).elim⟩
  choose edge hedge using bins
  have hstart : edge 0 < -1 := by
    have h₀ := (hedge 0).2.1
    simp only [L, Nat.cast_zero, zero_mul] at h₀
    linarith
  have crossed : ∃ j : ℕ, z < edge (j+1) := by
    obtain ⟨j,hj⟩ := exists_nat_gt ((z+1)/h)
    have hj' := (div_lt_iff₀ hh).mp hj
    refine ⟨j,lt_trans ?_ (hedge (j+1)).1⟩
    rw [succL]
    unfold L
    linarith
  let m := Nat.find crossed
  have hm : z < edge (m+1) := Nat.find_spec crossed
  have left (j : ℕ) (hj : j ≤ m) : edge j ≤ z := by
    cases j with
    | zero => exact hstart.le.trans (abs_le.mp hz).1
    | succ j => exact not_lt.mp (Nat.find_min crossed (show j < m by omega))
  have binok (j : ℕ) (hj : j ≤ m) : L j+h ≤ 2 ∧ L (j+1)+h ≤ 2 := by
    have hj' := (hedge j).1.trans_le ((left j hj).trans (abs_le.mp hz).2)
    rw [succL]
    constructor <;> linarith
  have avoid (j : ℕ) (hj : j ≤ m) : edge j ∉ T := ((hedge j).2.2 (binok j hj).1).1
  have strict (j : ℕ) : edge j < edge (j+1) := by
    apply lt_trans (hedge j).2.1
    rw [← succL]
    exact (hedge (j+1)).1
  have node (i : Fin n) : ∃ j : ℕ, j ≤ m ∧ edge j < t i ∧ t i < edge (j+1) := by
    have hi : ∃ j : ℕ, t i < edge (j+1) := ⟨m,(hlast i).trans_lt hm⟩
    let j := Nat.find hi
    have hj : j ≤ m := Nat.find_min' hi ((hlast i).trans_lt hm)
    have hlo : edge j ≤ t i := by
      cases hval : j with
      | zero => exact hstart.le.trans (abs_le.mp (ht i)).1
      | succ k => exact not_lt.mp (Nat.find_min hi (show k < j by omega))
    have hne : edge j ≠ t i := by
      intro h
      apply avoid j hj
      rw [h]
      exact mem_insert_of_mem (mem_image_of_mem t (mem_univ i))
    exact ⟨j,hj,lt_of_le_of_ne hlo hne,Nat.find_spec hi⟩
  choose index hindex using node
  refine ⟨m,edge,index,hindex,?_,?_⟩
  · intro j hj
    have hne : edge j ≠ z := fun h => avoid j hj (h.symm ▸ mem_insert_self z (univ.image t))
    refine ⟨strict j,lt_of_le_of_ne (left j hj) hne,?_,?_⟩
    · intro h
      exact le_antisymm hj (Nat.find_min' crossed h)
    · rintro rfl
      exact hm
  · intro j hj
    have hwidth : edge (j+1) - edge j ≤ 2*h := by
      have hstep := (hedge (j+1)).2.1
      rw [succL] at hstep
      linarith [(hedge j).1]
    have hs := binok j hj
    exact ⟨hwidth.trans_lt hhΔ, spatial _ _ ((hL j).trans (hedge j).1.le) (strict j)
      ((hedge (j+1)).2.1.le.trans hs.2) hwidth
      ((hedge j).2.2 hs.1).2 ((hedge (j+1)).2.2 hs.2).2⟩

end GMM.MixedTime

namespace GMM.Transport
open GMM.MixedTime

/-- The two local hypotheses are independent of all node data, including
the number of distinct times and their spacings. -/
def LocalHeat (m r : ℕ) (K : ℝ) : Prop :=
  ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 →
    ∀ p : Polynomial ℝ, 0 < p.natDegree → p.natDegree ≤ 2*m-2 →
      Interpolation.coeffNorm p = 1 →
      ∃ h : ℝ, 0 < h ∧ 2*h ≤ 1 ∧ 2*h < Δ^2 ∧
        TimeSelector p (K * (Δ⁻¹)^r)⁻¹ h ∧ SpatialPartition p Δ (K * (Δ⁻¹)^r)⁻¹ h

theorem uniformMesh_of_local {m r : ℕ} {K : ℝ} (localHeat : LocalHeat m r K) :
    UniformMesh m r K := by
  intro n hn t z Δ ht hz hlast hΔ hΔ1 p hp hdeg hnorm
  obtain ⟨h,hh,hh1,hhΔ,sel,spatial⟩ := localHeat Δ hΔ hΔ1 p hp (by omega) hnorm
  exact mesh_of_local t z ht hz hlast p Δ _ h hh hh1 hhΔ sel spatial

theorem cutBound_of_local {m r : ℕ} {K : ℝ} (hK : 1 ≤ K) (hr : 2*m-2 ≤ r)
    (localHeat : LocalHeat m r K) : CutBound m r K :=
  cutBound_of_mesh hK hr (uniformMesh_of_local localHeat)

#print axioms GMM.MixedTime.mesh_of_local
#print axioms GMM.Transport.cutBound_of_local

end GMM.Transport
end
end PartMeshLocal


/-! ## Scalar -/
section PartScalar





/-!
Feasibility witness for the bounded scalar polynomial constraints. This treats
the unobserved true labels as witnesses, not as data supplied to an algorithm.
-/
namespace GMM.Scalar
open GMM.Transport Finset
noncomputable section

private theorem fact_bound {z : ℝ} (hz : 1 ≤ z) (j : ℕ) (hj : (j:ℝ) ≤ z) :
    (j.factorial : ℝ) ≤ z^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    exact mul_le_mul hj (ih ((Nat.cast_le.mpr (Nat.le_succ _)).trans hj))
      (by positivity) (by linarith)

theorem heat_majorant {k j : ℕ} {z : ℝ} (x : Node) (hk : 1 ≤ k)
    (hj : j ≤ 4*k) (hz : 20 * (k:ℝ) ≤ z)
    (hm : |x.1| ≤ z^2) (hv : |x.2| ≤ z^2) :
    |heat x j| ≤ z^(21*k) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hz' : 1 ≤ z := by linarith
  have hj' : (j:ℝ) ≤ 4 * k := by exact_mod_cast hj
  have hz2 : 1 ≤ z^2 := one_le_pow₀ hz'
  have hs (i : ℕ) (hi : i ∈ range (j/2+1)) :
      |((j.factorial : ℝ) / (i.factorial * ((j-2*i).factorial : ℝ))) *
        (x.2/2)^i * x.1^(j-2*i)| ≤ z^(5*j) := by
    have hi' := mem_range.mp hi
    have hf (l : ℕ) : (1:ℝ) ≤ l.factorial := by
      exact_mod_cast (show 1 ≤ l.factorial from Nat.factorial_pos l)
    have hden := one_le_mul_of_one_le_of_one_le (hf i) (hf (j-2*i))
    have ha : |x.2/2| ≤ z^2 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [sq_nonneg z]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ (j.factorial:ℝ) / (i.factorial * ((j-2*i).factorial : ℝ))), abs_pow, abs_pow]
    have h1 := (div_le_self (show (0:ℝ) ≤ j.factorial by positivity) hden).trans
      (fact_bound hz' j (by linarith))
    have h2 := (pow_le_pow_left₀ (abs_nonneg _) ha i).trans
      (pow_le_pow_right₀ hz2 (show i ≤ j by omega))
    have h3 := (pow_le_pow_left₀ (abs_nonneg _) hm (j-2*i)).trans
      (pow_le_pow_right₀ hz2 (Nat.sub_le _ _))
    refine (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
      (by positivity) (by positivity)).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_add]
    exact le_of_eq (congrArg (fun l : ℕ => z^l) (by omega))
  unfold heat
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hs).trans ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  have hcard : ((j/2+1 : ℕ):ℝ) ≤ z := by
    have hj2 : ((j/2:ℕ):ℝ) ≤ j := by exact_mod_cast Nat.div_le_self j 2
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  refine (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ z^(5*j))).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ hz' (by omega)

theorem exp_dominates {B z : ℝ} {k : ℕ}
    (hb : 100 ≤ B) (hk : (k:ℝ) ≤ B) (hz : B^30 ≤ z) :
    Real.exp (-(z^2 / (2*B^20))) * z^(3050*k) ≤ 1 := by
  have hB : 1 ≤ B := by linarith
  have hz1 : 1 ≤ z := (one_le_pow₀ hB).trans hz
  have hzp : 0 < z := by linarith
  have hBp : 0 < B := by linarith
  have hb2 : (100:ℝ)^2 ≤ B^2 := pow_le_pow_left₀ (by norm_num) hb _
  have h₁ : 6100*(k:ℝ) ≤ B^10 := by
    apply le_trans _ (pow_le_pow_right₀ hB (show 3 ≤ 10 by decide))
    nlinarith [mul_le_mul_of_nonneg_right hb2 hBp.le]
  have h₂ : 6100*(k:ℝ)*B^20 ≤ z := by
    refine (mul_le_mul_of_nonneg_right h₁ (pow_nonneg hBp.le 20)).trans ?_
    rw [← pow_add]
    exact hz
  have h₃ : (3050*(k:ℝ)) * z ≤ z^2 / (2*B^20) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right h₂ hzp.le]
  have hlog := Real.log_le_sub_one_of_pos hzp
  apply (Real.log_le_log_iff (by positivity) zero_lt_one).mp
  rw [Real.log_one, Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_left (show Real.log z ≤ z by linarith)
    (show 0 ≤ 3050*(k:ℝ) by positivity)]

theorem tail {B z w γ : ℝ} {k j : ℕ} (x : Node) (hb : 100 ≤ B)
    (hk : 1 ≤ k) (hkB : (k:ℝ) ≤ B) (hj : j ≤ 4*k)
    (hw : 0 < w) (hw' : w ≤ 1) (hz : B^30/w < z)
    (hg : 0 ≤ γ) (he : γ ≤ Real.exp (-(z^2 / (2*B^20))))
    (hm : |x.1| ≤ z^2) (hv : |x.2| ≤ z^2) :
    |γ * heat x j| ≤ w / (20*k*B^(3000*k)) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hB : 1 ≤ B := by linarith
  have hh : B^30 ≤ z := by
    refine le_trans ?_ hz.le
    rw [le_div_iff₀ hw]
    exact mul_le_of_le_one_right (by positivity) hw'
  have hBz : B^2 ≤ z := (pow_le_pow_right₀ hB (show 2 ≤ 30 by decide)).trans hh
  have hz' : 20 * (k:ℝ) ≤ z := by nlinarith
  have hz1 : 1 ≤ z := by linarith
  have hbz : B ≤ z := by nlinarith
  have hwz : w⁻¹ ≤ z := by
    rw [← one_div]
    exact (div_le_div_of_nonneg_right (one_le_pow₀ hB) hw.le).trans hz.le
  rw [abs_mul, abs_of_nonneg hg]
  rw [le_div_iff₀ (by positivity)]
  apply (div_le_one hw).mp
  rw [div_eq_mul_inv]
  calc
    _ = γ * (|heat x j| * (20 * k) * B^(3000*k) * w⁻¹) := by ring
    _ ≤ Real.exp (-(z^2 / (2*B^20))) * (z^(21*k) * z * z^(3000*k) * z) := by
      have hheat := heat_majorant x hk hj hz' hm hv
      gcongr
    _ ≤ Real.exp (-(z^2 / (2*B^20))) * z^(3050*k) := by
      rw [← pow_succ, ← pow_add, ← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (by omega)) (by positivity)
    _ ≤ 1 := exp_dominates hb hkB hh

/-- Delete the labels beyond the scalar search box. The estimate and the
omitted labels together cost at most β/10 of the β/4 feasibility slack. -/
theorem feasible {k : ℕ} (x : Fin k → Node) (γ z : Fin k → ℝ) (B w : ℝ)
    (M : ℕ → ℝ) (hb : 100 ≤ B) (hk : 1 ≤ k) (hkB : (k:ℝ) ≤ B)
    (hw : 0 < w) (hw' : w ≤ 1) (hg : ∀ i, 0 ≤ γ i)
    (he : ∀ i, γ i ≤ Real.exp (-(z i ^ 2 / (2*B^20))))
    (hfar : ∀ i, B^30/w < z i → |(x i).1| ≤ z i ^ 2 ∧ |(x i).2| ≤ z i ^ 2)
    (hestimate : ∀ j ≤ 4*k-2, |(∑ i, γ i * heat (x i) j) - M j| ≤
      (w / B^(3000*k)) / 20) :
    let keep := fun i => if z i ≤ B^30/w then γ i else 0
    (∀ i, 0 ≤ keep i ∧ keep i ≤ γ i) ∧
    ∀ j ≤ 4*k-2, |(∑ i, keep i * heat (x i) j) - M j| ≤
      (w / B^(3000*k)) / 4 := by
  let keep := fun i => if z i ≤ B^30/w then γ i else 0
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hbp : 0 < B := by linarith
  constructor
  · intro i
    change 0 ≤ keep i ∧ keep i ≤ γ i
    unfold keep
    split <;> simp [hg]
  intro j hj
  have hdel : |(∑ i, γ i * heat (x i) j) - ∑ i, keep i * heat (x i) j| ≤
      (w / B^(3000*k)) / 20 := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    have ht (i : Fin k) :
        |γ i * heat (x i) j - keep i * heat (x i) j| ≤ w / (20*k*B^(3000*k)) := by
      unfold keep
      split
      · rw [sub_self, abs_zero]; positivity
      · rename_i hi
        have h := lt_of_not_ge hi
        rw [zero_mul, sub_zero]
        exact tail (x i) hb hk hkB (by omega) hw hw' h (hg i) (he i)
          (hfar i h).1 (hfar i h).2
    apply (sum_le_sum (s := univ) (fun i _ => ht i)).trans
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by field_simp)
  change |(∑ i, keep i * heat (x i) j) - M j| ≤ _
  rw [abs_sub_comm] at hdel
  apply (abs_sub_le _ (∑ i, γ i * heat (x i) j) _).trans
  linarith [hestimate j hj, show 0 ≤ w / B^(3000*k) by positivity]

end
end GMM.Scalar

#print axioms GMM.Scalar.feasible
end PartScalar


/-! ## SmallTransport -/
section PartSmallTransport




/-!
# Explicit transport for pooled supports of size at most two

The general transport argument takes a coefficient estimate as input.
Here the estimate is proved via the quadratic interpolation formula, including
unequal times, missing masses and arbitrary locations for the unbounded means.
-/

noncomputable section
namespace GMM.Transport
open Finset MeasureTheory
open GMM.TwoNodes (Quad W coeffNorm Binary rho)

private def vec (p : Quad) : Fin 3 → ℝ := ![p.c, p.b, p.a]

private theorem heat_small (z : Node) :
    heat z 0 = 1 ∧ heat z 1 = z.1 ∧ heat z 2 = z.1^2 + z.2 := by
  norm_num [heat, sum_range_succ, Nat.factorial]
  ring

private theorem quad_eval (p : Quad) (z : Node) :
    (∑ j, vec p j * heat z j.val) = W p z.1 z.2 := by
  obtain ⟨h0,h1,h2⟩ := heat_small z
  rw [Fin.sum_univ_three]
  change p.c * heat z 0 + p.b * heat z 1 + p.a * heat z 2 = _
  rw [h0,h1,h2]
  unfold W
  ring

private theorem quad_norm (p : Quad) : (∑ j, |vec p j|) = coeffNorm p := by
  rw [Fin.sum_univ_three]
  change |p.c| + |p.b| + |p.a| = _
  unfold coeffNorm
  ring

private theorem witness {a b : Node} {Δ : ℝ}
    (hd : 0 < Δ) (hd1 : Δ ≤ 1) (ha : |a.1| ≤ 1) (hta : |a.2| ≤ 1) (htb : |b.2| ≤ 1)
    (hne : a ≠ b)
    (hsep : Δ ≤ max |a.1 - b.1| (Real.sqrt |a.2 - b.2|)) :
    ∃ p : Quad, W p a.1 a.2 = 1 ∧ W p b.1 b.2 = 0 ∧ coeffNorm p ≤ 12 / Δ^2 := by
  have h1 : Binary 1 := Or.inr rfl
  have h0 : Binary 0 := Or.inl rfl
  have hm : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
    by_contra! h
    exact hne (Prod.ext h.1 h.2)
  rcases le_total a.2 b.2 with h|h
  · have hsep' : Δ ≤ rho a.1 a.2 b.1 b.2 := by
      unfold rho
      rwa [abs_sub_comm b.1, abs_sub_comm b.2]
    obtain ⟨p, ⟨hpa,hpb,_⟩, hp,_⟩ :=
      TwoNodes.cut h hm hta h1 h0 (fun _ => ha) (by norm_num) hd hd1 (fun _ => hsep')
    exact ⟨p, hpa,hpb,hp⟩
  · have hm' : b.1 ≠ a.1 ∨ b.2 ≠ a.2 := hm.imp Ne.symm Ne.symm
    obtain ⟨p, ⟨hpb,hpa,_⟩, hp,_⟩ :=
      TwoNodes.cut h hm' htb h0 h1 (by norm_num) (fun _ => ha) hd hd1 (fun _ => hsep)
    exact ⟨p,hpa,hpb,hp⟩

theorem two_nodes : CutBound 2 2 12 := by
  intro s Z L inst Δ hcard hZ hΔ hΔ1 hV hM hsep
  by_cases h : ∃ a ∈ s, L a
  · obtain ⟨a,ha,hLa⟩ := h
    by_cases h' : ∃ b ∈ s, ¬ L b
    · obtain ⟨b,hb,hLb⟩ := h'
      have hne : a ≠ b := by rintro rfl; contradiction
      have hs : ({a,b} : Finset Node) = s := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          rw [mem_insert, mem_singleton] at hz
          rcases hz with rfl|rfl
          · exact ha
          · exact hb
        · simpa [hne] using hcard
      obtain ⟨p,hpa,hpb,hp⟩ := witness hΔ hΔ1 (hM a ha hLa)
        (hV a ha) (hV b hb) (hZ.ne hne) (hsep a ha b hb hLa hLb)
      refine ⟨vec p,?_,?_⟩
      · rw [quad_norm, inv_pow, ← div_eq_mul_inv]
        exact hp
      · intro z hz
        rw [quad_eval]
        rw [← hs, mem_insert, mem_singleton] at hz
        rcases hz with rfl|rfl
        · simpa [hLa] using hpa
        · simpa [hLb] using hpb
    · let p : Quad := ⟨0,0,1⟩
      refine ⟨vec p,?_,?_⟩
      · rw [quad_norm]
        have h0 : 1 ≤ Δ⁻¹ := by simpa using (inv_le_inv₀ zero_lt_one hΔ).mpr hΔ1
        have h1 := pow_le_pow_left₀ zero_le_one h0 2
        norm_num [coeffNorm,p] at h1 ⊢
        linarith
      · intro z hz
        have hL : L z := by by_contra hh; exact h' ⟨z,hz,hh⟩
        rw [quad_eval, ite_eq_left hL]
        simp [W,p]
  · refine ⟨0,?_,?_⟩
    · simp only [Pi.zero_apply, abs_zero, sum_const_zero]
      positivity
    · intro z hz
      have hL : ¬ L z := fun hh => h ⟨z,hz,hh⟩
      simp [hL]

/-- An explicit constant of 96 in front of (8H)^2 times the moment error. -/
theorem transport_two_nodes {s : Finset Node} {H ε : ℝ} {u v : Node → ℝ}
    (hH : 1 ≤ H) (hε : 0 ≤ ε) (hcard : s.card ≤ 2)
    (hs : ∀ z ∈ s, 0 ≤ z.2 ∧ z.2 ≤ H)
    (hu : ∀ z ∈ s, 0 ≤ u z) (hv : ∀ z ∈ s, 0 ≤ v z)
    (hm : ∀ j ≤ 2, |raw s u j - raw s v j| ≤ ε) :
    ∫ t in Set.Ioo (0 : ℝ) 1, |stack s H u t - stack s H v t| ^ 2 ≤
      96 * (8*H)^2 * ε := by
  have h := transport_of_cut (K := 12) (p := 2) hH (by norm_num) hε
    (by decide) hcard hs hu hv two_nodes hm
  norm_num at h ⊢
  exact h

#print axioms transport_two_nodes
end GMM.Transport
end

/-!
# Simultaneous quantile control at the manuscript's parameters

The bounds |V| ≤ B^3, Ck ≤ B and J₀ ≤ B^5 are deliberately loose. The
numerical inequality is independent of the moment and interpolation hypotheses.
-/

noncomputable section
open Finset MeasureTheory
namespace GMM.Transport

theorem exceptional_arithmetic {B C w : ℝ} {k N : ℕ}
    (hB : 100 ≤ B) (hw : 0 < w) (hk : 1 ≤ k) (hC : 2 ≤ C)
    (hCk : C * k ≤ B) (hN : (N : ℝ) ≤ B^3) :
    (N : ℝ) * ((C*k)^(40*k) * (8*B^100)^(4*k-2) * (w / B^(3000*k))) /
      ((B^550)⁻¹)^(4*k-2) ≤ w / B^(250*k) := by
  have hBp : 0 < B := by linarith
  have hCp : 0 < C := by linarith
  have hB1 : 1 ≤ B := by linarith
  let p := 4*k-2
  have hcap : 8*B^100 ≤ B^101 := by
    rw [show B^101 = B^100 * B by exact pow_succ B 100, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hbase : (N : ℝ) * (C*k)^(40*k) * (8*B^100)^p * (B^550)^p * B^(250*k)
      ≤ B^(3000*k) := by
    calc
      _ ≤ B^3 * B^(40*k) * (B^101)^p * (B^550)^p * B^(250*k) := by gcongr
      _ = B^(3 + 40*k + 101*p + 550*p + 250*k) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
      _ ≤ _ := pow_le_pow_right₀ hB1 (by unfold p; omega)
  rw [inv_pow, div_inv_eq_mul, div_eq_mul_inv w, le_div_iff₀ (by positivity : 0 < B^(250*k))]
  calc
    _ = w * ((N : ℝ) * (C*k)^(40*k) * (8*B^100)^p * (B^550)^p * B^(250*k)) *
          (B^(3000*k))⁻¹ := by unfold p; ring
    _ ≤ w * B^(3000*k) * (B^(3000*k))⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase hw.le) (by positivity)
    _ = _ := by rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

theorem exceptional_strict {B w : ℝ} {k J : ℕ}
    (hB : 100 ≤ B) (hw : 0 < w) (hk : 1 ≤ k) (hJ : 0 < J)
    (hJ' : (J : ℝ) ≤ B^5) :
    w / B^(250*k) < w / (100 * J) := by
  have h1 : 1 < B := by linarith
  have h0 : 0 < B := by linarith
  apply div_lt_div_of_pos_left hw (by positivity)
  calc
    _ ≤ B * B^5 := by gcongr
    _ = B^6 := by rw [mul_comm, ← pow_succ]
    _ < _ := pow_lt_pow_right₀ h1 (by omega)

theorem coupled_parameters {ι : Type*} [Fintype ι] {B C w : ℝ} {k J : ℕ}
    (s : ι → Finset Node) (u v : ι → Node → ℝ)
    (hB : 100 ≤ B) (hw : 0 < w) (hk : 1 ≤ k) (hC : 2 ≤ C)
    (hCk : C*k ≤ B) (hN : (Fintype.card ι : ℝ) ≤ B^3)
    (hJ : 0 < J) (hJ' : (J : ℝ) ≤ B^5)
    (hcard : ∀ i, (s i).card ≤ 2*k)
    (hs : ∀ i, ∀ z ∈ s i, 0 ≤ z.2 ∧ z.2 ≤ B^100)
    (hu : ∀ i, ∀ z ∈ s i, 0 ≤ u i z) (hv : ∀ i, ∀ z ∈ s i, 0 ≤ v i z)
    (hc : CutBound (2*k) (4*k-2) ((C*k)^(32*k)))
    (hm : ∀ i, ∀ j ≤ 4*k-2, |raw (s i) (u i) j - raw (s i) (v i) j| ≤ w / B^(3000*k)) :
    volume.real {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ i, (B^550)⁻¹ <
      |stack (s i) (B^100) (u i) t - stack (s i) (B^100) (v i) t|} ≤
      w / B^(250*k) ∧ w / B^(250*k) < w / (100 * J) := by
  have h0 : 0 < B := by linarith
  have h1 : 1 ≤ B := by linarith
  refine ⟨?_, exceptional_strict hB hw hk hJ hJ'⟩
  have h := coupled (δ := (B^550)⁻¹) (H := B^100) (ε := w / B^(3000*k)) s u v
    (by positivity) (one_le_pow₀ h1) hC (by positivity) hk hcard hs hu hv hc hm
  exact h.trans (exceptional_arithmetic hB hw hk hC hCk hN)

/-- Lower edge of the true quantile interval, in a common order of labels. -/
def before {α : Type*} [LinearOrder α] (s : Finset α) (w : α → ℝ) (i : α) : ℝ :=
  ∑ j ∈ s, w j * (if j < i then 1 else 0)

theorem quant_ordered {α : Type*} [LinearOrder α] {s : Finset α} {w κ : α → ℝ}
    {i : α} {G : Finset ℝ} {H t : ℝ} (hi : i ∈ s) (hw : ∀ j ∈ s, 0 ≤ w j)
    (hκ : MonotoneOn κ (↑s : Set α)) (hG : ∀ x ∈ G, x < H)
    (hs : κ i ∈ insert H G)
    (ht : t ∈ Set.Ioc (before s w i) (before s w i + w i)) :
    quant G H (cdf s κ w) t = κ i := by
  have he : before s w i + w i = ∑ j ∈ s, w j * (if j ≤ i then 1 else 0) := by
    have hdiag : w i = ∑ j ∈ s, (if j = i then w j else 0) := by simp [hi]
    unfold before
    rw [hdiag, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro j hj
    rcases lt_trichotomy j i with h|h|h
    · simp [h,h.le,h.ne]
    · simp [h]
    · simp [h.not_ge,h.not_gt,h.ne']
  have hF := cdf_mono (κ := κ) hw
  have hlo : t ≤ cdf s κ w (κ i) := by
    refine ht.2.trans ?_
    rw [he]
    refine sum_le_sum ?_
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (hw j hj)
    by_cases h : j ≤ i
    · simp [h,hκ hj hi h]
    · simp only [ite_eq_right h]
      split <;> norm_num
  apply le_antisymm
  · rcases mem_insert.mp hs with h|h
    · rw [h]
      exact min'_le _ _ (mem_insert_self _ _)
    · exact (quant_le_iff hF h (hG _ h)).mpr hlo
  · let q := quant G H (cdf s κ w) t
    change κ i ≤ q
    by_contra h
    have hqi : q < κ i := lt_of_not_ge h
    have hiH : κ i ≤ H := by
      rcases mem_insert.mp hs with h'|h'
      · exact h'.le
      · exact (hG _ h').le
    have hqG : q ∈ G := (mem_insert.mp (quant_mem G H (cdf s κ w) t)).resolve_left
      (hqi.trans_le hiH).ne
    have hq : t ≤ cdf s κ w q := (quant_le_iff hF hqG (hG q hqG)).mp le_rfl
    apply ht.1.not_ge
    refine hq.trans (sum_le_sum ?_)
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (hw j hj)
    by_cases h' : κ j ≤ q
    · have hji : j < i := lt_of_not_ge (fun hij => hqi.not_ge ((hκ hi hj hij).trans h'))
      simp [h', hji]
    · simp only [ite_eq_right h']
      split <;> norm_num

/-- Every direction selects the same true component for an interval of exactly
its mixing mass, even when the projected statistics tie. The grids can also
contain the cut values of arbitrary fitted laws. -/
theorem common_interval {α ι : Type*} [LinearOrder α] {s : Finset α} {w : α → ℝ}
    {i : α} {κ : ι → α → ℝ} {G : ι → Finset ℝ} {H : ℝ}
    (hi : i ∈ s) (hw : ∀ j ∈ s, 0 ≤ w j)
    (hm : ∀ d, MonotoneOn (κ d) (↑s : Set α)) (hG : ∀ d, ∀ x ∈ G d, x < H)
    (hs : ∀ d, κ d i ∈ insert H (G d)) :
    ∃ a b : ℝ, volume.real (Set.Ioc a b) = w i ∧
      ∀ t ∈ Set.Ioc a b, ∀ d, quant (G d) H (cdf s (κ d) w) t = κ d i := by
  refine ⟨before s w i, before s w i + w i, ?_, ?_⟩
  · rw [Real.volume_real_Ioc_of_le (le_add_of_nonneg_right (hw i hi)), add_sub_cancel_left]
  · intro t ht d
    exact quant_ordered hi hw (hm d) (hG d) (hs d) ht

#print axioms common_interval

#print axioms exceptional_arithmetic
#print axioms coupled_parameters
end GMM.Transport
end
end PartSmallTransport


/-! ## Lift -/
section PartLift










/-!
# Finite differences in a common quantile cell

The statistic is evaluated at real vectors. The error hypothesis only refers
to the points that the algorithm queries. The two norms below are the
Euclidean and Frobenius norms, respectively, written as coordinate sums.
-/

noncomputable section
namespace GMM.Lift

open Finset

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Vec (I : Type*) := I → ℝ
abbrev Mat (I : Type*) := I → I → ℝ

def nrm (x : Vec I) : ℝ := Real.sqrt (∑ i, x i ^ 2)
def frob (A : Mat I) : ℝ := nrm (fun ij : I × I => A ij.1 ij.2)
def D (m : Vec I) (S : Mat I) (m' : Vec I) (S' : Mat I) :=
  nrm (m - m') + frob (S - S')

def row (A : Mat I) (x : Vec I) (i : I) := ∑ j, A i j * x j
def bil (A : Mat I) (x y : Vec I) := ∑ i, x i * row A y i
def u (m : Vec I) (K : Mat I) (x : Vec I) :=
  1 + 2 * (∑ i, x i * m i) + bil K x x

def Sym (A : Mat I) : Prop := ∀ i j, A i j = A j i
def shift (g : Vec I) (i : I) (s : ℝ) : Vec I := fun j => g j + if i = j then s else 0

theorem shift_row (K : Mat I) (g : Vec I) (i j : I) (s : ℝ) :
    row K (shift g i s) j = row K g j + K j i * s := by
  simp [row, shift, mul_add, sum_add_distrib, mul_ite]

theorem bil_shift_left (K : Mat I) (g x : Vec I) (i : I) (s : ℝ) :
    bil K (shift g i s) x = bil K g x + s * row K x i := by
  simp [bil, shift, add_mul, sum_add_distrib, ite_mul]

omit [DecidableEq I] in
theorem bil_swap {K : Mat I} (hK : Sym K) (x y : Vec I) :
    bil K x y = bil K y x := by
  simp only [bil, row, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [hK i j]
  ring

theorem u_shift (m : Vec I) {K : Mat I} (hK : Sym K) (g : Vec I) (i : I) (s : ℝ) :
    u m K (shift g i s) =
      u m K g + 2 * s * (m i + row K g i) + s^2 * K i i := by
  have hlin : (∑ j, shift g i s j * m j) = (∑ j, g j * m j) + s * m i := by
    simp [shift, add_mul, sum_add_distrib, ite_mul]
  unfold u
  rw [hlin, bil_shift_left, shift_row, bil_swap hK g, bil_shift_left]
  ring

/-- The diagonal uses the central difference. The off-diagonal
formula is symmetric in its indices since the shifts commute. -/
def estimateK (f : Vec I → ℝ) (g : Vec I) (s : ℝ) : Mat I := fun i j =>
  if i = j then
    (f (shift g i s) + f (shift g i (-s)) - 2 * f g) / (2 * s^2)
  else
    (f (shift (shift g i s) j s) - f (shift g i s) - f (shift g j s) + f g) / (2 * s^2)

def estimateM (f : Vec I → ℝ) (g : Vec I) (s : ℝ) : Vec I := fun i =>
  (f (shift g i s) - f (shift g i (-s))) / (4 * s) - row (estimateK f g s) g i

def cov (K : Mat I) (m : Vec I) : Mat I := fun i j => K i j - m i * m j
def estimateS (f : Vec I → ℝ) (g : Vec I) (s : ℝ) : Mat I :=
  cov (estimateK f g s) (estimateM f g s)

omit [Fintype I] in
theorem estimateK_sym (f : Vec I → ℝ) (g : Vec I) (s : ℝ) :
    Sym (estimateK f g s) := by
  intro i j
  by_cases h : i = j
  · subst j; rfl
  have hswap : shift (shift g i s) j s = shift (shift g j s) i s := by
    funext l
    simp only [shift]
    ring
  simp only [estimateK, ite_eq_right h, ite_eq_right (Ne.symm h), hswap]
  ring

theorem estimateS_sym (f : Vec I → ℝ) (g : Vec I) (s : ℝ) :
    Sym (estimateS f g s) := by
  intro i j
  simp only [estimateS, cov]
  rw [estimateK_sym f g s i j, mul_comm]

theorem exactK (m : Vec I) {K : Mat I} (hK : Sym K) (g : Vec I) {s : ℝ} (hs : s ≠ 0) :
    estimateK (u m K) g s = K := by
  funext i j
  by_cases hij : i = j
  · subst j
    simp [estimateK, u_shift m hK]
    field_simp; ring
  · simp only [estimateK, ite_eq_right hij, u_shift m hK, shift_row]
    rw [hK j i]
    field_simp; ring

theorem exactM (m : Vec I) {K : Mat I} (hK : Sym K) (g : Vec I) {s : ℝ} (hs : s ≠ 0) :
    estimateM (u m K) g s = m := by
  funext i
  simp only [estimateM, exactK m hK g hs, u_shift m hK]
  field_simp; ring

theorem exactS (m : Vec I) {K : Mat I} (hK : Sym K) (g : Vec I) {s : ℝ} (hs : s ≠ 0) :
    estimateS (u m K) g s = cov K m := by
  rw [estimateS, exactM m hK g hs, exactK m hK g hs]

/-- The directions used by the reconstruction. -/
def Queried (g : Vec I) (s : ℝ) (v : Vec I) : Prop :=
  v = g ∨ (∃ i, v = shift g i s) ∨ (∃ i, v = shift g i (-s)) ∨
    ∃ i j, i ≠ j ∧ v = shift (shift g i s) j s

omit [Fintype I] in
/-- An `e`-accurate tuple costs at most `2*e/s^2` in each second moment. -/
theorem entry_error {f q : Vec I → ℝ} {g : Vec I} {s e : ℝ} (hs : 0 < s)
    (h : ∀ v, Queried g s v → |f v - q v| ≤ e) (i j : I) :
    |estimateK f g s i j - estimateK q g s i j| ≤ 2 * e / s^2 := by
  have h0 := abs_le.mp (h g (Or.inl rfl))
  have hp := abs_le.mp (h _ (Or.inr (Or.inl ⟨i, rfl⟩)))
  have hd : 0 < 2 * s ^ 2 := by positivity
  by_cases hij : i = j
  · subst j
    have hm := abs_le.mp (h _ (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))))
    simp [estimateK]
    rw [← sub_div, abs_div, abs_of_pos hd, div_le_div_iff₀ hd (sq_pos_of_pos hs)]
    have he : |(f (shift g i s) + f (shift g i (-s)) - 2 * f g) -
        (q (shift g i s) + q (shift g i (-s)) - 2 * q g)| ≤ 4 * e := by
      rw [abs_le]
      constructor <;> linarith
    exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq (by ring)
  · have hp' := abs_le.mp (h _ (Or.inr (Or.inl ⟨j, rfl⟩)))
    have hm := abs_le.mp (h _ (Or.inr (Or.inr (Or.inr ⟨i, j, hij, rfl⟩))))
    simp only [estimateK, ite_eq_right hij]
    rw [← sub_div, abs_div, abs_of_pos hd, div_le_div_iff₀ hd (sq_pos_of_pos hs)]
    have he : |(f (shift (shift g i s) j s) - f (shift g i s) - f (shift g j s) + f g) -
        (q (shift (shift g i s) j s) - q (shift g i s) - q (shift g j s) + q g)| ≤ 4 * e := by
      rw [abs_le]
      constructor <;> linarith
    exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq (by ring)

omit [DecidableEq I] in
theorem row_error {A C : Mat I} {g : Vec I} {b : ℝ}
    (hg : ∀ i, |g i| ≤ 1) (h : ∀ i j, |A i j - C i j| ≤ b) (i : I) :
    |row A g i - row C g i| ≤ Fintype.card I * b := by
  unfold row
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : I, b := by
      refine sum_le_sum (fun j _ => ?_)
      rw [← sub_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hg j)).trans (h i j)
    _ = _ := by simp

theorem mean_error {f q : Vec I → ℝ} {g : Vec I} {s e : ℝ}
    (hs : 0 < s) (he : 0 ≤ e) (hg : ∀ i, |g i| ≤ 1)
    (h : ∀ v, Queried g s v → |f v - q v| ≤ e) (i : I) :
    |estimateM f g s i - estimateM q g s i| ≤ e/s + Fintype.card I * (2*e/s^2) := by
  have hp := abs_le.mp (h _ (Or.inr (Or.inl ⟨i, rfl⟩)))
  have hm := abs_le.mp (h _ (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))))
  have hd : 0 < 4 * s := by positivity
  have hlin : |(f (shift g i s) - f (shift g i (-s))) / (4*s) -
      (q (shift g i s) - q (shift g i (-s))) / (4*s)| ≤ e/s := by
    rw [← sub_div, abs_div, abs_of_pos hd, div_le_div_iff₀ hd hs]
    have h' : |(f (shift g i s) - f (shift g i (-s))) -
        (q (shift g i s) - q (shift g i (-s)))| ≤ 4 * e := by
      rw [abs_le]
      constructor <;> linarith
    exact (mul_le_mul_of_nonneg_right h' hs.le).trans_eq (by ring)
  have hr := row_error hg (entry_error hs h) i
  unfold estimateM
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hlin, abs_le.mp hr]

omit [DecidableEq I] in
theorem nrm_upper {x : Vec I} {b : ℝ} (hb : 0 ≤ b) (hx : ∀ i, |x i| ≤ b) :
    nrm x ≤ Fintype.card I * b := by
  have hsq : (∑ i, x i ^ 2) ≤ Fintype.card I * b ^ 2 := by
    calc
      _ ≤ ∑ _i : I, b ^ 2 := sum_le_sum fun i _ => by
        rw [← sq_abs (x i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
      _ = _ := by simp
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, hsq.trans ?_⟩
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hn : Fintype.card I ≤ (Fintype.card I)^2 := by
    generalize Fintype.card I = n
    induction n with
    | zero => simp
    | succ n ih => nlinarith
  exact_mod_cast hn

omit [DecidableEq I] in
theorem coord_le (x : Vec I) (i : I) : |x i| ≤ nrm x := by
  rw [nrm, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (f := fun j => x j ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ i))

omit [DecidableEq I] in
theorem frob_upper {A : Mat I} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i j, |A i j| ≤ b) :
    frob A ≤ (Fintype.card I : ℝ)^2 * b := by
  simpa [frob, Fintype.card_prod, sq] using
    (nrm_upper (x := fun ij : I × I => A ij.1 ij.2) hb (fun ij => h ij.1 ij.2))

omit [DecidableEq I] in
theorem cov_error {A C : Mat I} {x y : Vec I} {b c M : ℝ}
    (hK : ∀ i j, |A i j - C i j| ≤ b) (hm : ∀ i, |x i - y i| ≤ c)
    (hsz : nrm x ≤ M ∨ nrm y ≤ M) (hc : c ≤ M) (i j : I) :
    |cov A x i j - cov C y i j| ≤ b + 3*M*c := by
  have h1 : |x i| + |y j| ≤ 3 * M := by
    rcases hsz with h | h
    · have hx := (coord_le x i).trans h
      have hy := (coord_le x j).trans h
      have hj : |y j| ≤ |x j| + |x j - y j| := by
        rw [abs_sub_comm (x j) (y j), add_comm]
        simpa using abs_add_le (y j - x j) (x j)
      linarith [hm j]
    · have hx := (coord_le y i).trans h
      have hy := (coord_le y j).trans h
      have hi : |x i| ≤ |y i| + |x i - y i| := by
        rw [add_comm]
        simpa using abs_add_le (x i - y i) (y i)
      linarith [hm i]
  have hc0 := (abs_nonneg _).trans (hm i)
  have h2 : |x i * x j - y i * y j| ≤ 3*M*c := by
    calc
      _ = |x i * (x j - y j) + y j * (x i - y i)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ = |x i| * |x j - y j| + |y j| * |x i - y i| := by rw [abs_mul, abs_mul]
      _ ≤ |x i| * c + |y j| * c :=
        add_le_add (mul_le_mul_of_nonneg_left (hm j) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hm i) (abs_nonneg _))
      _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right h1 hc0
  unfold cov
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (hK i j), abs_le.mp h2]

private theorem div_mono_power {B a : ℝ} (h : 1 ≤ B) (ha : 0 ≤ a)
    {m n : ℕ} (hle : m ≤ n) : a / B^n ≤ a / B^m :=
  div_le_div_of_nonneg_left ha (pow_pos (by linarith : 0 < B) _) (pow_le_pow_right₀ h hle)

/-- Lemma "Stability of the finite differences". One component's
unclipped statistic suffices at a time. The premise allowing either
small mean is used in opposite directions for soundness and coverage. -/
theorem stability {B : ℝ} (hB : 16 ≤ B) (hd : (Fintype.card I : ℝ) ≤ B)
    {m g : Vec I} {K : Mat I} (hK : Sym K) (hg : ∀ i, |g i| ≤ 1)
    {f : Vec I → ℝ}
    (h : ∀ v, Queried g (1 / B^65) v → |f v - u m K v| ≤ 1 / B^550)
    (hsz : nrm m ≤ B^40 ∨ nrm (estimateM f g (1 / B^65)) ≤ B^40) :
    D (estimateM f g (1 / B^65)) (estimateS f g (1 / B^65)) m (cov K m) ≤ 1 / B^370 := by
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hs : 0 < 1 / B^65 := by positivity
  have he : 0 ≤ 1 / B^550 := by positivity
  have hk' := entry_error hs h
  have hm' := mean_error hs he hg h
  rw [exactK m hK g hs.ne'] at hk'
  rw [exactM m hK g hs.ne'] at hm'
  have simplK : 2 * (1 / B^550) / (1 / B^65)^2 = 2 / B^420 := by field_simp
  have simplM : (1 / B^550) / (1 / B^65) = 1 / B^485 := by field_simp
  rw [simplK] at hk'
  rw [simplK, simplM] at hm'
  have hm : ∀ i, |estimateM f g (1 / B^65) i - m i| ≤ 3 / B^419 := by
    intro i
    refine (hm' i).trans ?_
    calc
      _ ≤ 1 / B^419 + B * (2 / B^420) :=
        add_le_add (div_mono_power hB1 (by norm_num) (by decide))
          (mul_le_mul_of_nonneg_right hd (by positivity))
      _ = _ := by field_simp; ring
  have hc : 3 / B^419 ≤ B^40 := by
    calc
      _ ≤ 3 / B^0 := div_mono_power hB1 (by norm_num) (by decide)
      _ ≤ B^1 := by simpa using (by linarith : 3 ≤ B)
      _ ≤ _ := pow_le_pow_right₀ hB1 (by decide)
  have hS : ∀ i j, |(estimateS f g (1 / B^65) - cov K m) i j| ≤ 11 / B^379 := by
    intro i j
    refine (cov_error hk' hm (Or.symm hsz) hc i j).trans ?_
    calc
      _ ≤ 2 / B^379 + 3 * B^40 * (3 / B^419) :=
        add_le_add (div_mono_power hB1 (by norm_num) (by decide)) le_rfl
      _ = _ := by field_simp; ring
  have hmN : nrm (estimateM f g (1 / B^65) - m) ≤ 3 / B^418 := by
    calc
      _ ≤ Fintype.card I * (3 / B^419) := nrm_upper (by positivity) hm
      _ ≤ B * (3 / B^419) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = _ := by field_simp
  have hsN : frob (estimateS f g (1 / B^65) - cov K m) ≤ 11 / B^377 := by
    calc
      _ ≤ (Fintype.card I : ℝ)^2 * (11 / B^379) := frob_upper (by positivity) hS
      _ ≤ B^2 * (11 / B^379) := by gcongr
      _ = _ := by field_simp
  calc
    _ ≤ 3 / B^418 + 11 / B^377 := add_le_add hmN hsN
    _ ≤ 3 / B^371 + 11 / B^371 :=
      add_le_add (div_mono_power hB1 (by norm_num) (by decide))
        (div_mono_power hB1 (by norm_num) (by decide))
    _ = 14 / B^371 := by ring
    _ ≤ B / B^371 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by field_simp

/-! ### The deterministic part of the common-order lemma

The following argument works coordinatewise. It tolerates a larger
Lipschitz bound than the paper since the mesh has five spare powers of B.
It does not assume genericity of two distinct parameter pairs.
-/

def gap (m m' : Vec I) (K K' : Mat I) (x : Vec I) : ℝ :=
  u m K x - u m' K' x

private theorem gap_shift {m m' g : Vec I} {K K' : Mat I}
    (hK : Sym K) (hK' : Sym K') {B C s t : ℝ}
    (hB : 1 ≤ B) (hd : (Fintype.card I : ℝ) ≤ B) (hc : 0 ≤ C)
    (hm : ∀ i, |m i - m' i| ≤ C) (hk : ∀ i j, |K i j - K' i j| ≤ C)
    (hg : ∀ j, |g j| ≤ 2) (ht : |t| ≤ s) (hs : s ≤ 1) (i : I) :
    |gap m m' K K' (shift g i t) - gap m m' K K' g| ≤ 7*s*B*C := by
  have hs0 := (abs_nonneg _).trans ht
  have hb0 : 0 ≤ B := by linarith
  have hr : |row K g i - row K' g i| ≤ 2 * B * C := by
    unfold row
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : I, C * 2 := by
        refine sum_le_sum (fun j _ => ?_)
        rw [← sub_mul, abs_mul]
        exact mul_le_mul (hk i j) (hg j) (abs_nonneg _) hc
      _ = Fintype.card I * (C * 2) := by simp
      _ ≤ B * (C * 2) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = _ := by ring
  have hlin : |m i - m' i + (row K g i - row K' g i)| ≤ 3 * B * C := by
    refine (abs_add_le _ _).trans ((add_le_add (hm i) hr).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_right hB hc]
  have hsq : |t^2| ≤ s := by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs t, sq]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ht.trans hs)).trans ht
  unfold gap
  rw [u_shift m hK, u_shift m' hK']
  calc
    _ = |2*t*(m i - m' i + (row K g i - row K' g i)) + t^2*(K i i - K' i i)| := by
      congr 1
      ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ 2*s*(3*B*C) + s*C := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) hlin (abs_nonneg _) (by positivity))
        (mul_le_mul hsq (hk i i) (abs_nonneg _) hs0)
    _ ≤ 7*s*B*C := by
      nlinarith [mul_le_mul_of_nonneg_left hB (mul_nonneg hs0 hc)]

/-- A normalized gap exceeding the small-ball threshold at the base point
preserves its strict sign throughout all the queried directions. -/
theorem common_order {m m' g : Vec I} {K K' : Mat I} (hK : Sym K) (hK' : Sym K')
    {B C : ℝ} (hB : 16 ≤ B) (hd : (Fintype.card I : ℝ) ≤ B) (hc : 0 ≤ C)
    (hm : ∀ i, |m i - m' i| ≤ C) (hk : ∀ i j, |K i j - K' i j| ≤ C)
    (hg : ∀ j, |g j| ≤ 1) (hgap : C / B^60 < |gap m m' K K' g|)
    {v : Vec I} (hv : Queried g (1 / B^65) v) :
    (u m K v < u m' K' v ↔ u m K g < u m' K' g) ∧
    (u m' K' v < u m K v ↔ u m' K' g < u m K g) := by
  have hb : 1 ≤ B := by linarith
  have hb0 : 0 < B := by linarith
  let s := 1 / B^65
  have hs : s ≤ 1 := (div_le_iff₀ (by positivity : 0 < B^65)).mpr
    (by simpa using one_le_pow₀ hb (n := 65))
  have hs0 : 0 ≤ s := by unfold s; positivity
  have hg2 : ∀ j, |g j| ≤ 2 := fun j => (hg j).trans (by norm_num)
  have hg' (i : I) : ∀ j, |shift g i s j| ≤ 2 := by
    intro j
    unfold shift
    split
    · refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg hs0]
      linarith [hg j]
    · simpa using hg2 j
  have hp := gap_shift hK hK' hb hd hc hm hk hg2 (abs_of_nonneg hs0).le hs
  have hn := gap_shift hK hK' hb hd hc hm hk hg2
    (by rw [abs_neg, abs_of_nonneg hs0] : |-s| ≤ s) hs
  have hnn : 0 ≤ 7 * s * B * C := by positivity
  have hΔ : |gap m m' K K' v - gap m m' K K' g| ≤ 14*s*B*C := by
    rcases hv with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, _, rfl⟩
    · simp only [sub_self, abs_zero]
      positivity
    · linarith [hp i]
    · linarith [hn i]
    · have hq := gap_shift hK hK' hb hd hc hm hk (hg' i) (abs_of_nonneg hs0).le hs j
      refine (abs_sub_le _ (gap m m' K K' (shift g i s)) _).trans ?_
      linarith [hp i]
  have hsmall : 14*s*B*C ≤ C / B^60 := by
    calc
      _ = 14 * C / B^64 := by unfold s; field_simp
      _ ≤ B^4 * C / B^64 := by
        have h14 : (14 : ℝ) ≤ B^4 :=
          (show (14 : ℝ) ≤ B^1 by simpa using (by linarith : 14 ≤ B)).trans
            (pow_le_pow_right₀ hb (by decide))
        gcongr
      _ = _ := by field_simp
  have hlt := abs_lt.mp ((hΔ.trans hsmall).trans_lt hgap)
  unfold gap at hlt
  rcases le_total (u m K g - u m' K' g) 0 with h | h
  · rw [abs_of_nonpos h] at hlt
    constructor <;> constructor <;> intro <;> linarith
  · rw [abs_of_nonneg h] at hlt
    constructor <;> constructor <;> intro <;> linarith

/-! ### Filtering a finite partition of the quantile axis

For each fitted cell `j`, the argument takes its total length,
the mass of its inaccurate part, and the overlaps of the accurate part
with the true cells. A separate index records the overlap with padding.
No origin of these masses from moments is assumed implicitly.
-/

variable {A J : Type*} [Fintype A] [Fintype J]

def kept (B ℓ : ℝ) (g : Vec I) (len : ℝ) (f : Vec I → ℝ) : Prop :=
  ℓ ≤ len ∧
  (∀ v, Queried g (1 / B^65) v → f v ≤ B^90) ∧
  nrm (estimateM f g (1 / B^65)) ≤ B^40 ∧
  frob (estimateS f g (1 / B^65)) ≤ B^40

private theorem cap_gap {B : ℝ} (hb : 16 ≤ B) :
    1 / B^550 ≤ 1 ∧ B^90 + 1 < B^100 := by
  have h : 1 ≤ B := by linarith
  have h0 : 0 < B := by linarith
  constructor
  · simpa using (div_mono_power (a := 1) h (by norm_num) (show 0 ≤ 550 by decide))
  · have h90 : 1 ≤ B^90 := one_le_pow₀ h
    have h10 : 16 ≤ B^10 := by
      exact (show (16 : ℝ) ≤ B^1 by simpa using hb).trans (pow_le_pow_right₀ h (by decide))
    rw [show (100:ℕ) = 90 + 10 from rfl, pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h10 (by positivity : 0 ≤ B^90)]

/-- The accuracy condition below is only imposed on cells of positive
good overlap. In particular, an absent or zero-weight label is irrelevant. -/
theorem retained_soundness {B ℓ : ℝ} (hb : 16 ≤ B) (hd : (Fintype.card I : ℝ) ≤ B)
    {g : Vec I} (hg : ∀ i, |g i| ≤ 1) {m : A → Vec I} {K : A → Mat I}
    (hk : ∀ a, Sym (K a)) {f : Vec I → ℝ}
    {good : A → ℝ} {bad pad len : ℝ} (hkeep : kept B ℓ g len f)
    (htot : len = (∑ a, good a) + pad + bad) (hbad : bad < ℓ)
    (hp : 0 < pad → |f g - B^100| ≤ 1 / B^550)
    (hfit : ∀ a, 0 < good a → ∀ v, Queried g (1 / B^65) v →
      |f v - min (B^100) (u (m a) (K a) v)| ≤ 1 / B^550) :
    ∃ a, 0 < good a ∧ D (estimateM f g (1/B^65)) (estimateS f g (1/B^65))
      (m a) (cov (K a) (m a)) ≤ 1 / B^370 := by
  obtain ⟨hL, hcut, hM, _⟩ := hkeep
  obtain ⟨he, hcap⟩ := cap_gap hb
  have hp0 : pad ≤ 0 := by
    by_contra! h
    linarith [(abs_le.mp (hp h)).1, hcut g (Or.inl rfl)]
  have hpos : ∃ a, 0 < good a := by
    by_contra! h
    have hsum : (∑ a, good a) ≤ 0 := sum_nonpos (fun a _ => h a)
    linarith
  obtain ⟨a, ha⟩ := hpos
  refine ⟨a, ha, stability hb hd (hk a) hg ?_ (Or.inr hM)⟩
  intro v hv
  have h := hfit a ha v hv
  have hlt : u (m a) (K a) v < B^100 := by
    by_contra! hlarge
    rw [min_eq_left hlarge] at h
    linarith [(abs_le.mp h).1, hcut v hv]
  rwa [min_eq_right hlt.le] at h

private theorem size_estimate {X : Type*} [Fintype X] {B : ℝ}
    (hb : 16 ≤ B) (hd : (Fintype.card X : ℝ) ≤ B^2) {x y : Vec X}
    (hsmall : nrm y ≤ B^20) (hclose : nrm (x - y) ≤ 1 / B^370) :
    nrm x ≤ B^40 := by
  have h1 : 1 ≤ B := by linarith
  have hb0 : 0 < B := by linarith
  have he : 1 / B^370 ≤ 1 := by
    simpa using (div_mono_power (a := 1) h1 (by norm_num) (show 0 ≤ 370 by decide))
  have hx (i : X) : |x i| ≤ 2 * B^20 := by
    have he' := ((coord_le (x - y) i).trans hclose).trans he
    change |x i - y i| ≤ 1 at he'
    have h' := (coord_le y i).trans hsmall
    have h20 : 1 ≤ B^20 := one_le_pow₀ h1
    rw [abs_le]
    constructor <;> linarith [abs_le.mp h', abs_le.mp he']
  calc
    _ ≤ Fintype.card X * (2 * B^20) := nrm_upper (by positivity) hx
    _ ≤ B^2 * (2 * B^20) := mul_le_mul_of_nonneg_right hd (by positivity)
    _ ≤ B^2 * (B * B^20) := by
      have h2 : 2 ≤ B := by linarith
      gcongr
    _ = B^23 := by ring
    _ ≤ _ := pow_le_pow_right₀ h1 (by decide)

/-- Heavy-label coverage, starting with the good overlaps for one true label.
The hypotheses on `u` and the parameter norms are the bounds needed
before the algorithm applies the two numerical cutoffs. -/
theorem retained_coverage {B w ℓ : ℝ} (hb : 16 ≤ B) (hd : (Fintype.card I : ℝ) ≤ B)
    {g m : Vec I} (hg : ∀ i, |g i| ≤ 1) {K : Mat I} (hk : Sym K)
    (hm : nrm m ≤ B^20) (hs : frob (cov K m) ≤ B^20)
    (hu : ∀ v, Queried g (1/B^65) v → u m K v ≤ B^90 - 1)
    {f : J → Vec I → ℝ} {good len : J → ℝ} {bad mass : ℝ}
    (hℓ : 0 < ℓ) (hcount : Fintype.card J * ℓ ≤ w / 20)
    (hheavy : w / 2 ≤ mass) (hw : 0 < w) (hbad : bad ≤ w / 100)
    (htot : mass = (∑ j, good j) + bad) (hlen : ∀ j, good j ≤ len j)
    (hfit : ∀ j, 0 < good j → ∀ v, Queried g (1/B^65) v →
      |f j v - min (B^100) (u m K v)| ≤ 1 / B^550) :
    ∃ j, kept B ℓ g (len j) (f j) ∧
      D (estimateM (f j) g (1/B^65)) (estimateS (f j) g (1/B^65)) m (cov K m)
        ≤ 1 / B^370 := by
  have h1 : 1 ≤ B := by linarith
  have hpos : ∃ j, ℓ < good j := by
    by_contra! h
    have hsum : (∑ j, good j) ≤ Fintype.card J * ℓ := by
      calc
        _ ≤ ∑ _j : J, ℓ := sum_le_sum (fun j _ => h j)
        _ = _ := by simp
    linarith
  obtain ⟨j, hj⟩ := hpos
  obtain ⟨he, hcap⟩ := cap_gap hb
  have hacc (v : Vec I) (hv : Queried g (1/B^65) v) :
      |f j v - u m K v| ≤ 1 / B^550 := by
    have h := hfit j (hℓ.trans hj) v hv
    rwa [min_eq_right (by linarith [hu v hv] : u m K v ≤ B^100)] at h
  have hM : nrm m ≤ B^40 := hm.trans (pow_le_pow_right₀ h1 (by decide))
  have hD := stability hb hd hk hg hacc (Or.inl hM)
  refine ⟨j, ⟨hj.le.trans (hlen j), ?_, ?_, ?_⟩, hD⟩
  · intro v hv
    linarith [(abs_le.mp (hacc v hv)).2, hu v hv]
  · have hd' : (Fintype.card I : ℝ) ≤ B^2 :=
      hd.trans (by simpa using (pow_le_pow_right₀ h1 (show 1 ≤ 2 by decide)))
    apply size_estimate hb hd' hm
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hD
  · have hd' : (Fintype.card (I × I) : ℝ) ≤ B^2 := by
      rw [Fintype.card_prod, Nat.cast_mul, sq]
      exact mul_le_mul hd hd (by positivity) (by linarith)
    unfold frob at hs ⊢
    apply size_estimate hb hd' hs
    exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hD

#print axioms exactK
#print axioms exactM
#print axioms exactS
#print axioms stability
#print axioms common_order
#print axioms retained_soundness
#print axioms retained_coverage

end GMM.Lift
end
end PartLift


/-! ## Crude -/
section PartCrude


/-!
# From a component second moment to the two CrudeList cutoffs

Positive semidefiniteness is expressed directly by the quadratic form.
There is no eigenvalue lower bound. The numerical estimates leave slack
to accommodate fitted tuples as in the last step of CrudeList.
-/

noncomputable section
namespace GMM.Lift

open Finset
set_option maxHeartbeats 800000
variable {I : Type*} [Fintype I] [DecidableEq I]

def PSD (S : Mat I) := ∀ x : Vec I, 0 ≤ bil S x x
def trace (S : Mat I) := ∑ i, S i i
def KOf (m : Vec I) (S : Mat I) : Mat I := fun i j => S i j + m i * m j

omit [Fintype I] [DecidableEq I] in
theorem cov_KOf (m : Vec I) (S : Mat I) : cov (KOf m S) m = S := by
  funext i j
  simp [cov, KOf]

omit [Fintype I] [DecidableEq I] in
theorem KOf_sym (m : Vec I) {S : Mat I} (hs : Sym S) : Sym (KOf m S) := by
  intro i j
  unfold KOf
  rw [hs i j, mul_comm]

private theorem shift_form {S : Mat I} (hs : Sym S) (x : Vec I) (i : I) (t : ℝ) :
    bil S (shift x i t) (shift x i t) =
      bil S x x + 2*t*row S x i + t^2 * S i i := by
  have h := u_shift (0 : Vec I) hs x i t
  simp only [u, Pi.zero_apply, mul_zero, sum_const_zero, add_zero, zero_add] at h
  linarith

private theorem single_form {S : Mat I} (hs : Sym S) (i : I) :
    bil S (shift 0 i 1) (shift 0 i 1) = S i i := by
  rw [shift_form hs]
  simp [bil, row]

theorem diag_nonneg {S : Mat I} (hs : Sym S) (hp : PSD S) (i : I) :
    0 ≤ S i i := (hp _).trans_eq (single_form hs i)

theorem abs_entry_le_trace {S : Mat I} (hs : Sym S) (hp : PSD S) (i j : I) :
    |S i j| ≤ trace S := by
  have hd (l : I) : S l l ≤ trace S :=
    single_le_sum (f := fun k => S k k) (fun k _ => diag_nonneg hs hp k) (mem_univ l)
  have h (t : ℝ) := hp (shift (shift 0 j 1) i t)
  have h' (t : ℝ) : 0 ≤ S j j + 2*t*S i j + t^2 * S i i := by
    have hx := h t
    rw [shift_form hs, single_form hs, shift_row] at hx
    simpa [row] using hx
  rw [abs_le]
  constructor <;> linarith [h' 1, h' (-1), hd i, hd j]

omit [Fintype I] in
private theorem shift_abs (g : Vec I) (i j : I) (t : ℝ) :
    |shift g i t j| ≤ |g j| + |t| := by
  unfold shift
  split
  · exact abs_add_le _ _
  · rw [add_zero]
    exact le_add_of_nonneg_right (abs_nonneg t)

omit [Fintype I] in
theorem query_abs {B : ℝ} (hb : 16 ≤ B) {g v : Vec I} (hg : ∀ j, |g j| ≤ 1)
    (hv : Queried g (1/B^65) v) (j : I) : |v j| ≤ 3 := by
  have h1 : 1 ≤ B := by linarith
  have h0 : 0 < B := by linarith
  have hs : |1/B^65| ≤ 1 := by
    rw [abs_of_pos (by positivity : 0 < 1/B^65), div_le_iff₀ (by positivity : 0 < B^65)]
    simpa using (one_le_pow₀ h1 (n := 65))
  rcases hv with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, l, _, rfl⟩
  · linarith [hg j]
  · linarith [hg j, shift_abs g i j (1/B^65)]
  · have h := shift_abs g i j (-(1/B^65))
    rw [abs_neg] at h
    linarith [hg j]
  · linarith [hg j, shift_abs g i j (1/B^65),
      shift_abs (shift g i (1/B^65)) l j (1/B^65)]

theorem query_norm {B : ℝ} (hb : 16 ≤ B) {g v : Vec I} (hg : ∀ j, |g j| ≤ 1)
    (hv : Queried g (1/B^65) v) :
    nrm v ≤ 3 * Real.sqrt (Fintype.card I) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _i : I, (3:ℝ)^2 := sum_le_sum fun i _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (query_abs hb hg hv i) 2
    _ = _ := by simp [mul_comm]

omit [DecidableEq I] in
private theorem sum_abs_bound {B C : ℝ} (hd : (Fintype.card I : ℝ) ≤ B)
    (hc : 0 ≤ C) {f : Vec I} (h : ∀ i, |f i| ≤ C) : |∑ i, f i| ≤ B*C := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : I, C := sum_le_sum (fun i _ => h i)
    _ = Fintype.card I * C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hd hc

theorem moment_cutoffs {B : ℝ} (hb : 16 ≤ B) (hd : (Fintype.card I : ℝ) ≤ B)
    {g m : Vec I} {S : Mat I} (hg : ∀ i, |g i| ≤ 1) (hs : Sym S) (hp : PSD S)
    (hm : nrm m ^ 2 + trace S ≤ 16 * (Fintype.card I : ℝ)) :
    nrm m ≤ B^20 ∧ frob S ≤ B^20 ∧
      ∀ v, Queried g (1/B^65) v → u m (KOf m S) v ≤ B^90 - 1 := by
  have hb0 : 0 < B := by linarith
  have hb1 : 1 ≤ B := by linarith
  have htr : 0 ≤ trace S := sum_nonneg (fun i _ => diag_nonneg hs hp i)
  have hsum : nrm m ^ 2 + trace S ≤ B^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hb hb0.le]
  have hmB : nrm m ≤ B := by nlinarith
  have hm' (i : I) := (coord_le m i).trans hmB
  have hS (i j : I) : |S i j| ≤ B^2 :=
    (abs_entry_le_trace hs hp i j).trans (by linarith [sq_nonneg (nrm m)])
  refine ⟨hmB.trans ?_, ?_, ?_⟩
  · simpa using (pow_le_pow_right₀ hb1 (show 1 ≤ 20 by decide))
  · refine (frob_upper (sq_nonneg B) hS).trans ?_
    calc
      _ ≤ B^2 * B^2 := by gcongr
      _ = B^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ hb1 (by decide)
  intro v hv
  have hv' := query_abs hb hg hv
  have hK (i j : I) : |KOf m S i j| ≤ 2 * B^2 := by
    unfold KOf
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    nlinarith [hS i j, mul_le_mul (hm' i) (hm' j) (abs_nonneg _) hb0.le]
  have hlin : |∑ i, v i * m i| ≤ B*(3*B) := by
    refine sum_abs_bound hd (by positivity) (fun i => ?_)
    rw [abs_mul]
    exact mul_le_mul (hv' i) (hm' i) (abs_nonneg _) (by norm_num)
  have hrow (i : I) : |row (KOf m S) v i| ≤ B*(2*B^2*3) := by
    unfold row
    refine sum_abs_bound hd (by positivity) (fun j => ?_)
    rw [abs_mul]
    exact mul_le_mul (hK i j) (hv' j) (abs_nonneg _) (by positivity)
  have hbil : |bil (KOf m S) v v| ≤ B*(3*(B*(2*B^2*3))) := by
    unfold bil
    refine sum_abs_bound hd (by positivity) (fun i => ?_)
    rw [abs_mul]
    exact mul_le_mul (hv' i) (hrow i) (abs_nonneg _) (by norm_num)
  have h4 : 1 ≤ B^4 := one_le_pow₀ hb1
  have h2 : B^2 ≤ B^4 := pow_le_pow_right₀ hb1 (by decide)
  unfold u
  calc
    _ ≤ 30 * B^4 - 1 := by linarith [(abs_le.mp hlin).2, (abs_le.mp hbil).2]
    _ ≤ B^2 * B^4 - 1 := by
      have h30 : 30 ≤ B^2 := by nlinarith
      gcongr
    _ = B^6 - 1 := by ring
    _ ≤ _ := sub_le_sub (pow_le_pow_right₀ hb1 (by decide)) le_rfl

/-- A finite query set. The mixed directions are represented twice,
which affects only the elementary cardinality upper bound. -/
def directions (g : Vec I) (s : ℝ) : Finset (Vec I) := by
  classical
  exact (({g} ∪ univ.image (fun i => shift g i s)) ∪
    univ.image (fun i => shift g i (-s))) ∪
    ((univ.filter (fun ij : I × I => ij.1 ≠ ij.2)).image
      (fun ij => shift (shift g ij.1 s) ij.2 s))

omit [Fintype I] in
theorem shift_swap (g : Vec I) (i j : I) (s : ℝ) :
    shift (shift g i s) j s = shift (shift g j s) i s := by
  funext k
  simp only [shift]
  ring

theorem queried_mem {g v : Vec I} {s : ℝ} (hv : Queried g s v) : v ∈ directions g s := by
  classical
  unfold directions
  rcases hv with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_singleton_self _)))
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨i, mem_univ _, rfl⟩)))
  · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩))
  · exact mem_union_right _ (mem_image.mpr
      ⟨(i,j), mem_filter.mpr ⟨mem_univ _, hij⟩, rfl⟩)

theorem directions_card (g : Vec I) (s : ℝ) :
    (directions g s).card ≤ 1 + 2*Fintype.card I + (Fintype.card I)^2 := by
  classical
  unfold directions
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add (card_union_le _ _) (card_image_le.trans (card_filter_le _ _))).trans ?_
  refine (Nat.add_le_add (Nat.add_le_add (card_union_le _ _) card_image_le) le_rfl).trans ?_
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl card_image_le) le_rfl)
    le_rfl).trans ?_
  simp only [card_singleton, card_univ, Fintype.card_prod]
  nlinarith

theorem cell_bound {g : Vec I} {s : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hd : 1 ≤ Fintype.card I) :
    1 + k*(directions g s).card ≤ 10*k*(Fintype.card I)^2 := by
  have h₁ : Fintype.card I ≤ (Fintype.card I)^2 := by
    nlinarith
  have h₂ : (directions g s).card ≤ 4*(Fintype.card I)^2 := by
    linarith [directions_card g s]
  nlinarith [Nat.mul_le_mul_left k h₂,
    Nat.mul_le_mul hk (hd.trans h₁)]

/-- Coverage after filtering from the actual second-moment assumption,
conditional on the finite cell decomposition and its overlap errors. -/
theorem crude_coverage {J : Type*} [Fintype J]
    {B w ℓ : ℝ} (hb : 16 ≤ B) (hd : (Fintype.card I : ℝ) ≤ B)
    {g m : Vec I} {S : Mat I} (hg : ∀ i, |g i| ≤ 1) (hs : Sym S) (hp : PSD S)
    (hm : nrm m ^ 2 + trace S ≤ 16 * (Fintype.card I : ℝ))
    {f : J → Vec I → ℝ} {good len : J → ℝ} {bad mass : ℝ}
    (hℓ : 0 < ℓ) (hcount : Fintype.card J * ℓ ≤ w / 20)
    (hheavy : w / 2 ≤ mass) (hw : 0 < w) (hbad : bad ≤ w / 100)
    (htot : mass = (∑ j, good j) + bad) (hlen : ∀ j, good j ≤ len j)
    (hfit : ∀ j, 0 < good j → ∀ v, Queried g (1/B^65) v →
      |f j v - min (B^100) (u m (KOf m S) v)| ≤ 1 / B^550) :
    ∃ j, kept B ℓ g (len j) (f j) ∧
      D (estimateM (f j) g (1/B^65)) (estimateS (f j) g (1/B^65)) m S ≤ 1 / B^370 := by
  obtain ⟨h1,h2,h3⟩ := moment_cutoffs hb hd hg hs hp hm
  have ht : frob (cov (KOf m S) m) ≤ B^20 := by rwa [cov_KOf]
  simpa only [cov_KOf] using retained_coverage hb hd hg (KOf_sym m hs)
    h1 ht h3 hℓ hcount hheavy hw hbad htot hlen hfit

#print axioms crude_coverage
#print axioms query_norm
#print axioms directions_card
#print axioms cell_bound

end GMM.Lift
end
end PartCrude


/-! ## Tree -/
section PartTree











/-!
# Deterministic invariants for the search and majority pruning

A path is a list of cluster identifiers. Each extension records a cluster of
the node at its prefix. This file reasons about a transcript. The hypotheses
specify the local observations and the geometric estimates separately from the
combinatorial conclusions. All cardinal bounds apply to arbitrary finite sets
of distinct paths.
-/

namespace GMM.Tree

noncomputable section
open Finset
variable {X I R C : Type*} [PseudoMetricSpace X] [Fintype I]

/-- Two strict majorities in a finite population intersect. -/
theorem intersect_majorities [Fintype R] (s t : Finset R)
    (hs : Fintype.card R < 2 * s.card) (ht : Fintype.card R < 2 * t.card) :
    ∃ r ∈ s, r ∈ t := by
  classical
  have hc := card_union_add_card_inter s t
  have hu := card_le_univ (s ∪ t)
  have h : 0 < (s ∩ t).card := by omega
  obtain ⟨r, hr⟩ := card_pos.mp h
  exact ⟨r, mem_inter.mp hr⟩

section Majority
variable [Fintype R]

/-- Votes for a point, one vote per run. -/
def votes (L : R → Finset X) (ν : ℝ) (x : X) : Finset R := by
  classical
  exact univ.filter (fun r => ∃ y ∈ L r, dist x y ≤ 2 * ν)

/-- Candidate pool formed by the strict majority test. -/
def pool (L : R → Finset X) (ν : ℝ) : Finset X := by
  classical
  exact (univ.biUnion L).filter (fun x => Fintype.card R < 2 * (votes L ν x).card)

/-- A greedy separated subset, computed in a supplied order. -/
def prune (r : ℝ) : List X → Finset X := by
  classical
  exact List.foldr (fun x S => if ∀ y ∈ S, r < dist x y then insert x S else S) ∅

theorem prune_spec (r : ℝ) (hr : 0 ≤ r) (l : List X) :
    (∀ x ∈ prune r l, x ∈ l) ∧
    (∀ x ∈ l, ∃ y ∈ prune r l, dist x y ≤ r) ∧
    (∀ x ∈ prune r l, ∀ y ∈ prune r l, x ≠ y → r < dist x y) := by
  classical
  induction l with
  | nil => simp [prune]
  | cons a l ih =>
    obtain ⟨hmem, hcov, hsep⟩ := ih
    have heq : prune r (a :: l) =
        if ∀ y ∈ prune r l, r < dist a y then insert a (prune r l) else prune r l := rfl
    rw [heq]
    split
    next h =>
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact List.mem_cons.mpr (Or.inl rfl)
        · exact List.mem_cons.mpr (Or.inr (hmem x hx))
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, mem_insert_self .., by simpa using hr⟩
        · obtain ⟨y, hy, hd⟩ := hcov x hx
          exact ⟨y, mem_insert.mpr (Or.inr hy), hd⟩
      · intro x hx y hy hne
        rcases mem_insert.mp hx with rfl | hxm <;> rcases mem_insert.mp hy with rfl | hym
        · exact False.elim (hne rfl)
        · exact h y hym
        · rw [dist_comm]; exact h x hxm
        · exact hsep x hxm y hym hne
    next h =>
      refine ⟨fun x hx => List.mem_cons.mpr (Or.inr (hmem x hx)), ?_, hsep⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · by_contra hn
        apply h
        intro y hy
        exact lt_of_not_ge (fun hd => hn ⟨y, hy, hd⟩)
      · exact hcov x hx

/-- The majority and separation steps of LocalList, assuming the successful
runs satisfy the soundness and coverage conclusions after inversion. -/
theorem local_pruning (L : R → Finset X) (ν : ℝ) (hν : 0 ≤ ν)
    (z : I → X) (wanted : I → Prop) (good : Finset R)
    (hgood : Fintype.card R < 2 * good.card)
    (hsound : ∀ r ∈ good, ∀ x ∈ L r, ∃ i, dist x (z i) ≤ ν)
    (hcover : ∀ i, wanted i → ∀ r ∈ good, ∃ x ∈ L r, dist x (z i) ≤ ν) :
    let S := prune (6 * ν) (pool L ν).toList
    S.card ≤ Fintype.card I ∧
    (∀ x ∈ S, ∃ i, dist x (z i) ≤ 3 * ν) ∧
    (∀ i, wanted i → ∃ x ∈ S, dist x (z i) ≤ 7 * ν) := by
  classical
  let S := prune (6 * ν) (pool L ν).toList
  obtain ⟨hmem, hcov, hsep⟩ := prune_spec (6 * ν) (by positivity) (pool L ν).toList
  have sound : ∀ x ∈ S, ∃ i, dist x (z i) ≤ 3 * ν := by
    intro x hx
    have hp := mem_toList.mp (hmem x hx)
    unfold pool at hp
    obtain ⟨r, hr, hv⟩ := intersect_majorities good (votes L ν x) hgood (mem_filter.mp hp).2
    unfold votes at hv
    obtain ⟨y, hy, d⟩ := (mem_filter.mp hv).2
    obtain ⟨i, hi⟩ := hsound r hr y hy
    exact ⟨i, (dist_triangle x y (z i)).trans (by linarith)⟩
  refine ⟨?_, sound, ?_⟩
  · let f : ↥S → I := fun x => Classical.choose (sound x x.property)
    have hf : ∀ x : ↥S, dist (x : X) (z (f x)) ≤ 3 * ν := fun x =>
      Classical.choose_spec (sound x x.property)
    have inj : Function.Injective f := by
      intro x y he
      apply Subtype.ext
      by_contra h
      have d := hsep x x.property y y.property h
      have hx := hf x
      rw [he] at hx
      have hy := hf y
      have tri := dist_triangle (x : X) (z (f y)) (y : X)
      rw [dist_comm (z (f y)) (y : X)] at tri
      linarith
    simpa using Fintype.card_le_of_injective f inj
  · intro i hi
    obtain ⟨r, hr⟩ := card_pos.mp (show 0 < good.card by omega)
    obtain ⟨x, hx, d⟩ := hcover i hi r hr
    have sub : good ⊆ votes L ν x := by
      intro t ht
      obtain ⟨y, hy, dy⟩ := hcover i hi t ht
      unfold votes
      exact mem_filter.mpr ⟨mem_univ _, y, hy,
        (dist_triangle x (z i) y).trans (by rw [dist_comm (z i) y]; linarith)⟩
    have hp : x ∈ pool L ν := by
      unfold pool
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨r, mem_univ _, hx⟩, by
        have := card_le_card sub
        omega⟩
    obtain ⟨y, hy, dxy⟩ := hcov x (mem_toList.mpr hp)
    exact ⟨y, hy, (dist_triangle y x (z i)).trans (by
      rw [dist_comm y x]; linarith)⟩
end Majority

private theorem snoc_induction {motive : List C → Prop} (p : List C)
    (nil : motive []) (snoc : ∀ q a, motive q → motive (q ++ [a])) : motive p := by
  suffices h : ∀ l : List C, motive l.reverse by simpa using h p.reverse
  intro l
  induction l with
  | nil => exact nil
  | cons a l ih => simpa using snoc l.reverse a ih

private theorem snoc_inj {p q : List C} {a b : C} (h : p ++ [a] = q ++ [b]) :
    p = q ∧ a = b := by
  have h' : a :: p.reverse = b :: q.reverse := by simpa using congrArg List.reverse h
  obtain ⟨hab, hrev⟩ := List.cons.inj h'
  exact ⟨by simpa using congrArg List.reverse hrev, hab⟩

/-- An edge at prefix q traversed by path p. -/
def Edge (q : List C) (a : C) (p : List C) : Prop := ∃ t, p = q ++ (a :: t)

theorem edge_last (p : List C) (a : C) : Edge p a (p ++ [a]) := ⟨[], rfl⟩

theorem Edge.extend {p q : List C} {a : C} (h : Edge q a p) (s : List C) :
    Edge q a (p ++ s) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t ++ s, by simp⟩

theorem edge_snoc {p q : List C} {a b : C} (h : Edge q a (p ++ [b])) :
    Edge q a p ∨ q = p ∧ a = b := by
  obtain ⟨t, ht⟩ := h
  induction t using snoc_induction with
  | nil =>
    obtain ⟨hp, ha⟩ := snoc_inj ht
    exact Or.inr ⟨hp.symm, ha.symm⟩
  | snoc t c =>
    left
    refine ⟨t, ?_⟩
    have ht' : p ++ [b] = (q ++ a :: t) ++ [c] := by simpa using ht
    exact (snoc_inj ht').1

def PrefixOf (p q : List C) : Prop := ∃ t, p ++ t = q

/-- Incomparable paths diverge at two distinct edges with a common prefix. -/
theorem split_paths (p q : List C) :
    PrefixOf p q ∨ PrefixOf q p ∨ ∃ r a b, Edge r a p ∧ Edge r b q ∧ a ≠ b := by
  induction p generalizing q with
  | nil => exact Or.inl ⟨q, rfl⟩
  | cons a p ih =>
    cases q with
    | nil => exact Or.inr (Or.inl ⟨a :: p, rfl⟩)
    | cons b q =>
      by_cases h : a = b
      · subst b
        rcases ih q with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨r, c, d, ⟨s, hs⟩, ⟨t, ht⟩, hne⟩
        · exact Or.inl ⟨s, by simp [hs]⟩
        · exact Or.inr (Or.inl ⟨s, by simp [hs]⟩)
        · exact Or.inr (Or.inr ⟨a :: r, c, d, ⟨s, by simp [hs]⟩, ⟨t, by simp [ht]⟩, hne⟩)
      · exact Or.inr (Or.inr ⟨[], a, b, ⟨p, rfl⟩, ⟨q, rfl⟩, h⟩)

/-- Search transcript. Local lists may be empty at discarded nodes. -/
structure Search (I C X : Type*) where
  truth : List C → I → X
  localList : List C → Finset X
  transfer : List C → List C → X → X
  active : List C → C → Prop
  cluster : List C → C → Finset X
  rep : List C → C → X
  terminal : List C → Prop
  central : List C → I → Prop
  heavy : I → Prop
  err : List C → I → ℝ
  vol : List C → I → ℝ

namespace Search
variable {s : Search I C X} {g ν A M v ε θ : ℝ}

def Valid (s : Search I C X) (p : List C) : Prop :=
  ∀ q a, Edge q a p → ¬s.terminal q ∧ s.active q a

def Output (s : Search I C X) (p : List C) : Prop := s.Valid p ∧ s.terminal p

def Close (s : Search I C X) (i : I) (r : ℝ) (q : List C) (a : C) : Prop :=
  ∃ x ∈ s.cluster q a, dist x (s.truth q i) ≤ r

def Tracks (s : Search I C X) (p : List C) (i : I) (r : ℝ) : Prop :=
  ∀ q a, Edge q a p → s.Close i r q a

def Pass (s : Search I C X) (p : List C) (x : X) (g : ℝ) : Prop :=
  ∀ q a, Edge q a p → ∃ y ∈ s.cluster q a, dist (s.transfer p q x) y ≤ g/4

/-- Local hypotheses only. The geometric clauses concern individual nodes,
without any bound on the number of paths, levels, or outputs. -/
structure Local (s : Search I C X) (g ν A θ ε : ℝ) : Prop where
  root : ¬ s.terminal []
  central_root : ∀ i, s.central [] i
  sound : ∀ p, s.Valid p → ¬s.terminal p → ∀ x ∈ s.localList p,
    ∃ i, dist x (s.truth p i) ≤ 3 * ν
  cover : ∀ p, s.Valid p → ¬s.terminal p → ∀ i, s.heavy i → s.central p i →
    ∃ x ∈ s.localList p, dist x (s.truth p i) ≤ 7 * ν
  coord : ∀ p, s.Valid p → ¬s.terminal p → ∀ q a, Edge q a p →
    ∀ x ∈ s.localList p, ∀ i,
      dist (s.transfer p q x) (s.truth q i) ≤ A * dist x (s.truth p i)
  members : ∀ p a, s.active p a → ∀ x ∈ s.cluster p a, x ∈ s.localList p ∧ s.Pass p x g
  kept : ∀ p, s.Valid p → ¬s.terminal p → ∀ x ∈ s.localList p, s.Pass p x g →
    ∃ a, s.active p a ∧ x ∈ s.cluster p a
  rep_mem : ∀ p a, s.active p a → s.rep p a ∈ s.cluster p a
  diam : ∀ p a, s.active p a → ∀ x ∈ s.cluster p a,
    dist (s.rep p a) x ≤ Fintype.card I * g
  sep : ∀ p a b, s.active p a → s.active p b → a ≠ b →
    ∀ x ∈ s.cluster p a, ∀ y ∈ s.cluster p b, g < dist x y
  keep_central : ∀ p a, s.Valid p → s.active p a → ¬s.terminal (p ++ [a]) →
    ∀ i, s.heavy i → s.central p i → dist (s.rep p a) (s.truth p i) ≤ θ →
      s.central (p ++ [a]) i
  accuracy : ∀ p a, s.Valid p → s.active p a → s.terminal (p ++ [a]) →
    ∀ i, dist (s.rep p a) (s.truth p i) ≤ θ → s.err (p ++ [a]) i ≤ ε
  nu_nonneg : 0 ≤ ν
  lip_nonneg : 0 ≤ A
  tolerance : 7 * (A + 1) * ν ≤ g / 4
  witness_budget : 3 * A * ν ≤ g / 12
  diameter_budget : 7 * ν + Fintype.card I * g ≤ θ

omit [PseudoMetricSpace X] [Fintype I] in
theorem valid_root (s : Search I C X) : s.Valid [] := by
  rintro q a ⟨t, ht⟩
  have := congrArg List.length ht
  simp at this

omit [PseudoMetricSpace X] [Fintype I] in
theorem Valid.pre {p : List C} {a : C} (h : s.Valid (p ++ [a])) : s.Valid p :=
  fun q b he => h q b (he.extend [a])

omit [PseudoMetricSpace X] [Fintype I] in
theorem Valid.extend {p : List C} {a : C} (h : s.Valid p)
    (ht : ¬s.terminal p) (ha : s.active p a) : s.Valid (p ++ [a]) := by
  intro q b he
  rcases edge_snoc he with h' | ⟨rfl, rfl⟩
  · exact h q b h'
  · exact ⟨ht, ha⟩

theorem Local.witness (h : s.Local g ν A θ ε) (p : List C)
    (hv : s.Valid p) (hp : p ≠ []) :
    ∃ i, s.Tracks p i (g/3) ∧ (s.terminal p → s.err p i ≤ ε) := by
  induction p using snoc_induction with
  | nil => exact False.elim (hp rfl)
  | snoc q a =>
    obtain ⟨ht, ha⟩ := hv q a (edge_last q a)
    obtain ⟨hx, hpass⟩ := h.members q a ha _ (h.rep_mem q a ha)
    obtain ⟨i, hi⟩ := h.sound q hv.pre ht _ hx
    have hn := h.nu_nonneg
    have hA := h.lip_nonneg
    have htol := h.tolerance
    have hAν := mul_nonneg hA hn
    refine ⟨i, ?_, fun ho => h.accuracy q a hv.pre ha ho i ?_⟩
    · intro r b he
      rcases edge_snoc he with he' | ⟨rfl, rfl⟩
      · obtain ⟨y, hy, d⟩ := hpass r b he'
        have dm := (h.coord q hv.pre ht r b he' _ hx i).trans
          (mul_le_mul_of_nonneg_left hi hA)
        rw [dist_comm] at d
        exact ⟨y, hy, (dist_triangle y (s.transfer q r (s.rep q a)) (s.truth r i)).trans
          (by linarith [h.witness_budget])⟩
      · exact ⟨_, h.rep_mem _ _ ha, by linarith⟩
    · have hg : 0 ≤ g := by linarith
      have hk : 0 ≤ (Fintype.card I : ℝ) * g := by positivity
      linarith [h.diameter_budget]

/-- Distinct paths in an antichain have distinct witnesses. -/
theorem Local.width (h : s.Local g ν A θ ε)
    (P : Finset (List C)) (hv : ∀ p ∈ P, s.Valid p ∧ p ≠ [])
    (hanti : ∀ p ∈ P, ∀ q ∈ P, PrefixOf p q → p = q) : P.card ≤ Fintype.card I := by
  classical
  let f : ↥P → I := fun p =>
    Classical.choose (h.witness p (hv p p.property).1 (hv p p.property).2)
  have hf : ∀ p : ↥P, s.Tracks p (f p) (g/3) := fun p =>
    (Classical.choose_spec (h.witness p (hv p p.property).1 (hv p p.property).2)).1
  have inj : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    rcases split_paths p.val q.val with hpre | hpre | ⟨r, a, b, hpa, hqb, hne⟩
    · exact hanti _ p.property _ q.property hpre
    · exact (hanti _ q.property _ p.property hpre).symm
    · obtain ⟨x, hx, dx⟩ := hf p r a hpa
      obtain ⟨y, hy, dy⟩ := hf q r b hqb
      rw [he] at dx
      have d := h.sep r a b ((hv _ p.property).1 r a hpa).2
        ((hv _ q.property).1 r b hqb).2 hne x hx y hy
      exfalso
      have tri := dist_triangle x (s.truth r (f q)) y
      rw [dist_comm (s.truth r (f q)) y] at tri
      linarith [show 0 ≤ dist x (s.truth r (f q)) from dist_nonneg]
  simpa using Fintype.card_le_of_injective f inj

theorem Local.level_width (h : s.Local g ν A θ ε) (P : Finset (List C)) (n : ℕ)
    (hv : ∀ p ∈ P, s.Valid p ∧ p.length = n + 1) : P.card ≤ Fintype.card I := by
  apply h.width P
  · intro p hp
    refine ⟨(hv _ hp).1, ?_⟩
    intro he
    have hh := (hv _ hp).2
    simp [he] at hh
  · intro p hp q hq hpre
    obtain ⟨t, ht⟩ := hpre
    have hl := congrArg List.length ht
    rw [List.length_append, (hv p hp).2, (hv q hq).2] at hl
    have hzero : t.length = 0 := by omega
    simpa [List.length_eq_zero_iff.mp hzero] using ht

theorem Local.output_width (h : s.Local g ν A θ ε)
    (P : Finset (List C)) (hv : ∀ p ∈ P, s.Output p) : P.card ≤ Fintype.card I := by
  apply h.width P
  · intro p hp
    exact ⟨(hv _ hp).1, fun he => h.root (he ▸ (hv _ hp).2)⟩
  · rintro p hp q hq ⟨t, ht⟩
    cases t with
    | nil => simpa using ht
    | cons a t => exact False.elim (((hv _ hq).1 p a ⟨t, ht.symm⟩).1 (hv _ hp).2)

theorem Local.output_sound (h : s.Local g ν A θ ε)
    (p : List C) (hv : s.Output p) : ∃ i, s.err p i ≤ ε := by
  obtain ⟨i, _, hi⟩ := h.witness p hv.1 (fun he => h.root (he ▸ hv.2))
  exact ⟨i, hi hv.2⟩

/-- At each refinement all volumes are nonincreasing. One of the labels
starts with volume at least v and loses at least half its current volume. -/
structure Charges (s : Search I C X) (M v : ℝ) : Prop where
  init : ∀ i, s.vol [] i ≤ M
  shrink : ∀ p a, s.Valid (p ++ [a]) → ¬ s.terminal (p ++ [a]) →
    (∀ i, s.vol (p ++ [a]) i ≤ s.vol p i) ∧
    ∃ i, v ≤ s.vol p i ∧ 2 * s.vol (p ++ [a]) i ≤ s.vol p i
  positive : 0 < v

omit [PseudoMetricSpace X] in
theorem Charges.count (h : s.Charges M v) (N : ℕ) (hN : M ≤ 2 ^ N * v)
    (p : List C) (hv : s.Valid p) (ht : ¬s.terminal p) :
    ∃ n : I → ℕ, (∑ i, n i) = p.length ∧
      ∀ i, 2 ^ n i * s.vol p i ≤ M ∧ n i ≤ N + 1 := by
  classical
  induction p using snoc_induction with
  | nil => exact ⟨fun _ => 0, by simp, fun i => by simpa using h.init i⟩
  | snoc q a ih =>
    obtain ⟨n, hn, hi⟩ := ih hv.pre (hv q a (edge_last q a)).1
    obtain ⟨hm, j, hvj, hhalf⟩ := h.shrink q a hv ht
    have hsmall : n j ≤ N := by
      have hs : (2 : ℝ) ^ n j * v ≤ 2 ^ N * v :=
        le_trans (mul_le_mul_of_nonneg_left hvj (by positivity)) ((hi j).1.trans hN)
      exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
        (le_of_mul_le_mul_right hs h.positive)
    refine ⟨fun i => n i + if i = j then 1 else 0, ?_, ?_⟩
    · simp [sum_add_distrib, hn]
    · intro i
      by_cases hij : i = j
      · subst i
        simp only [ite_true]
        refine ⟨?_, Nat.succ_le_succ hsmall⟩
        rw [pow_succ, mul_assoc]
        exact le_trans (mul_le_mul_of_nonneg_left hhalf (by positivity)) (hi j).1
      · simp only [ite_eq_right hij, add_zero]
        exact ⟨le_trans (mul_le_mul_of_nonneg_left (hm i) (by positivity))
          (hi i).1, (hi i).2⟩

omit [PseudoMetricSpace X] in
/-- Every path of nonterminal refinements is below the cap. -/
theorem Charges.depth (h : s.Charges M v) (N : ℕ) (hN : M ≤ 2 ^ N * v)
    (p : List C) (hv : s.Valid p) (ht : ¬s.terminal p) :
    p.length < 1 + Fintype.card I * (1 + N) := by
  obtain ⟨n, hn, hi⟩ := h.count N hN p hv ht
  have hs : (∑ i, n i) ≤ ∑ _i : I, (N+1) := sum_le_sum fun i _ => (hi i).2
  rw [hn] at hs
  simp only [sum_const, card_univ, smul_eq_mul] at hs
  rw [add_comm 1 N]
  omega

omit [PseudoMetricSpace X] in
theorem Charges.log_depth (h : s.Charges M v) (hM : 0 < M)
    (p : List C) (hv : s.Valid p) (ht : ¬s.terminal p) :
    p.length < 1 + Fintype.card I * (1 + ⌈Real.logb 2 (M / v)⌉₊) := by
  refine h.depth _ ?_ p hv ht
  rw [← div_le_iff₀ h.positive, ← Real.rpow_natCast]
  exact (Real.logb_le_iff_le_rpow (by norm_num) (div_pos hM h.positive)).mp (Nat.le_ceil _)

/-- Inductive invariant for one heavy component. -/
def Visible (s : Search I C X) (p : List C) (i : I) (ν : ℝ) : Prop :=
  s.Valid p ∧ ¬ s.terminal p ∧ s.central p i ∧ s.Tracks p i (7 * ν)

theorem Local.preserve (h : s.Local g ν A θ ε) {p : List C} {i : I}
    (hi : s.heavy i) (hp : s.Visible p i ν) :
    ∃ a, (s.Output (p ++ [a]) ∧ s.err (p ++ [a]) i ≤ ε) ∨ s.Visible (p ++ [a]) i ν := by
  obtain ⟨hv, ht, hc, htr⟩ := hp
  obtain ⟨x, hx, dx⟩ := h.cover p hv ht i hi hc
  have pass : s.Pass p x g := by
    intro q a he
    obtain ⟨y, hy, dy⟩ := htr q a he
    have dm := (h.coord p hv ht q a he x hx i).trans
      (mul_le_mul_of_nonneg_left dx h.lip_nonneg)
    rw [dist_comm] at dy
    exact ⟨y, hy, (dist_triangle (s.transfer p q x) (s.truth q i) y).trans
      (by linarith [h.tolerance])⟩
  obtain ⟨a, ha, hxa⟩ := h.kept p hv ht x hx pass
  have valid := hv.extend ht ha
  have close : dist (s.rep p a) (s.truth p i) ≤ θ :=
    (dist_triangle _ x _).trans (by linarith [h.diam p a ha x hxa, h.diameter_budget])
  use a
  by_cases ho : s.terminal (p ++ [a])
  · exact Or.inl ⟨⟨valid, ho⟩, h.accuracy p a hv ha ho i close⟩
  · refine Or.inr ⟨valid, ho, h.keep_central p a hv ha ho i hi hc close, ?_⟩
    intro q b he
    rcases edge_snoc he with he' | ⟨rfl, rfl⟩
    · exact htr _ _ he'
    · exact ⟨x, hxa, dx⟩

/-- The depth and width caps do not remove the required references on
a transcript satisfying the stated local and volume hypotheses. -/
theorem Local.coverage (h : s.Local g ν A θ ε) (hc : s.Charges M v)
    (N : ℕ) (hN : M ≤ 2 ^ N * v) (i : I) (hi : s.heavy i) :
    ∃ p, s.Output p ∧ p.length ≤ 1 + Fintype.card I * (1 + N) ∧ s.err p i ≤ ε := by
  have step : ∀ n : ℕ, (∃ p, s.Output p ∧ p.length ≤ n ∧ s.err p i ≤ ε) ∨
      ∃ p, s.Visible p i ν ∧ p.length = n := by
    intro n
    induction n with
    | zero =>
      right
      refine ⟨[], ⟨s.valid_root, h.root, h.central_root i, ?_⟩, rfl⟩
      rintro q a ⟨t, ht⟩
      have := congrArg List.length ht
      simp at this
    | succ n ih =>
      rcases ih with ⟨p, ho, hl, he⟩ | ⟨p, hp, hl⟩
      · exact Or.inl ⟨p, ho, Nat.le_succ_of_le hl, he⟩
      obtain ⟨a, ⟨ho, he⟩ | hv⟩ := h.preserve hi hp
      · exact Or.inl ⟨_, ho, by simp [hl], he⟩
      · exact Or.inr ⟨_, hv, by simp [hl]⟩
  rcases step (1 + Fintype.card I * (1 + N)) with done' | ⟨p, hp, hl⟩
  · exact done'
  · have hd := hc.depth N hN p hp.1 hp.2.1
    exact False.elim ((ne_of_lt hd) hl)

/-- The paper's choices meet all three local tolerances needed here.
The lower bound on B is a fixed numerical sufficient condition. -/
theorem parameter_bounds (B : ℝ) (k : ℕ) (hB : 8 ≤ B) (hk : (k : ℝ) ≤ B) :
    7 * (B^12 + 1) * (B^300)⁻¹ ≤ (B^120)⁻¹ / 4 ∧
    3 * B^12 * (B^300)⁻¹ ≤ (B^120)⁻¹ / 12 ∧
    7 * (B^300)⁻¹ + k * (B^120)⁻¹ ≤ (B^115)⁻¹ := by
  have hb : 0 < B := by linarith
  have hb₁ : 1 ≤ B := by linarith
  have h12 : (1:ℝ) ≤ B^12 := one_le_pow₀ hb₁
  have h168 : (72:ℝ) ≤ B^168 := by
    calc
      _ ≤ (8:ℝ)^3 := by norm_num
      _ ≤ B^3 := pow_le_pow_left₀ (by norm_num) hB _
      _ ≤ B^168 := pow_le_pow_right₀ hb₁ (by norm_num)
  have h180 : 36 * (B^12 + 1) ≤ B^180 := by
    calc
      _ ≤ 72 * B^12 := by linarith
      _ ≤ B^168 * B^12 := mul_le_mul_of_nonneg_right h168 (by positivity)
      _ = _ := by ring
  have htol : 9 * (B^12 + 1) * (B^300)⁻¹ ≤ (B^120)⁻¹ / 4 := by
    calc
      _ = 36 * (B^12 + 1) / (4 * B^300) := by field_simp; ring
      _ ≤ B^180 / (4 * B^300) := div_le_div_of_nonneg_right h180 (by positivity)
      _ = _ := by field_simp
  have hν : 0 ≤ (B^300)⁻¹ := by positivity
  have hν' : 0 ≤ B^12 * (B^300)⁻¹ := by positivity
  refine ⟨by linarith, by linarith, ?_⟩
  have hi : (B^300)⁻¹ ≤ (B^120)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ hb₁ (by norm_num))
  have h5 : 7 + (k:ℝ) ≤ B^5 := by
    calc
      _ ≤ B^2 := by nlinarith
      _ ≤ B^5 := pow_le_pow_right₀ hb₁ (by norm_num)
  calc
    _ ≤ (7 + (k:ℝ)) * (B^120)⁻¹ := by linarith
    _ ≤ B^5 * (B^120)⁻¹ := mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = _ := by field_simp

end Search
end
end GMM.Tree
end PartTree


/-! ## TreeCover -/
section PartTreeCover





/-!
# Connected components of consistency-filtered lists and final search outputs
-/
namespace GMM.Tree
noncomputable section
open Finset
variable {X : Type*} [PseudoMetricSpace X]

/-- A collection of vertices that no edge from the collection can leave. -/
def ClosedUnder (S : Finset X) (g : ℝ) (U : Finset X) : Prop :=
  ∀ x ∈ U, ∀ y ∈ S, dist x y ≤ g → y ∈ U

/-- Two vertices belong to the same connected component when no
edge-closed set of vertices distinguishes them. -/
def Together (S : Finset X) (g : ℝ) (x y : X) : Prop :=
  ∀ U, ClosedUnder S g U → (x ∈ U ↔ y ∈ U)

def component (S : Finset X) (g : ℝ) (x : X) : Finset X := by
  classical
  exact S.filter (Together S g x)

def components (S : Finset X) (g : ℝ) : Finset (Finset X) := by
  classical
  exact S.image (component S g)

theorem mem_component {S : Finset X} {g : ℝ} {x y : X} :
    y ∈ component S g x ↔ y ∈ S ∧ Together S g x y := by
  classical
  exact mem_filter

private theorem bounded_closed_set (S : Finset X) (g : ℝ) (hg : 0 ≤ g) (x : X) (hx : x ∈ S) :
    ∃ U, ClosedUnder S g U ∧ x ∈ U ∧ ∀ y ∈ U, dist x y ≤ S.card * g := by
  classical
  let A := S.powerset.filter (fun U => x ∈ U ∧ ∀ y ∈ U, dist x y ≤ U.card * g)
  have ha : A.Nonempty := by
    refine ⟨{x}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx), ?_⟩⟩
    simp [hg]
  obtain ⟨U, hU, hmax⟩ := exists_max_image A Finset.card ha
  obtain ⟨hu, xu, hb⟩ := mem_filter.mp hU
  have hus := mem_powerset.mp hu
  refine ⟨U, ?_, xu, fun y hy => (hb y hy).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hus) hg)⟩
  intro a hA b hB hd
  by_contra hbu
  have hbig : insert b U ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hB hus), mem_insert_of_mem xu, ?_⟩
    intro y hy
    rw [card_insert_of_notMem hbu, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rcases mem_insert.mp hy with rfl | hy
    · exact (dist_triangle _ a _).trans (add_le_add (hb a hA) hd)
    · exact (hb y hy).trans (le_add_of_nonneg_right hg)
  have hi := hmax _ hbig
  rw [card_insert_of_notMem hbu] at hi
  omega

/-- Connected-component clustering at distance g. The sets partition the
vertices, single out at least one representative per cluster, and have
diameter at most k g. -/
theorem clustering (S : Finset X) (g : ℝ) (hg : 0 ≤ g) (k : ℕ) (hk : S.card ≤ k) :
    (∀ U ∈ components S g, U.Nonempty ∧ U ⊆ S) ∧
    (∀ x ∈ S, ∃ U ∈ components S g, x ∈ U) ∧
    (∀ U ∈ components S g, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ k * g) ∧
    (∀ U ∈ components S g, ∀ V ∈ components S g, U ≠ V →
      ∀ x ∈ U, ∀ y ∈ V, g < dist x y) := by
  classical
  have self : ∀ x ∈ S, x ∈ component S g x :=
    fun x hx => mem_component.mpr ⟨hx, fun _ _ => Iff.rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hU
    exact ⟨⟨x, self x hx⟩, fun _ hy => (mem_component.mp hy).1⟩
  · exact fun x hx => ⟨_, mem_image_of_mem _ hx, self x hx⟩
  · intro U hU x hx y hy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hU
    obtain ⟨hxs, ax⟩ := mem_component.mp hx
    obtain ⟨_, ay⟩ := mem_component.mp hy
    obtain ⟨W, hw, xw, hb⟩ := bounded_closed_set S g hg x hxs
    have yw := (ay W hw).mp ((ax W hw).mpr xw)
    exact (hb y yw).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hg)
  · intro U hU V hV hne x hx y hy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hU
    obtain ⟨b, _, rfl⟩ := mem_image.mp hV
    obtain ⟨hxs, ax⟩ := mem_component.mp hx
    obtain ⟨hys, by_mem⟩ := mem_component.mp hy
    apply lt_of_not_ge
    intro hd
    have hab : Together S g a b := by
      intro W hw
      have eq : x ∈ W ↔ y ∈ W :=
        ⟨fun h => hw x h y hys hd, fun h => hw y h x hxs (by rwa [dist_comm])⟩
      exact (ax W hw).trans (eq.trans (by_mem W hw).symm)
    apply hne
    ext z
    rw [mem_component, mem_component]
    exact and_congr_right fun _ =>
      ⟨fun az W hw => (hab W hw).symm.trans (az W hw),
       fun bz W hw => (hab W hw).trans (bz W hw)⟩


namespace Search
variable {I C : Type*} [Fintype I] {s : Search I C X} {g ν A θ ε M v : ℝ}

omit [PseudoMetricSpace X] in
/-- Every terminal branch is reached within the prescribed depth.
Its proper parent was nonterminal, so the final cluster costs one level. -/
theorem Charges.terminal_depth (hc : s.Charges M v) (hM : 0 < M)
    (p : List C) (hp : s.Output p) :
    p.length ≤ 1 + Fintype.card I * (1 + ⌈Real.logb 2 (M / v)⌉₊) := by
  have hr := List.reverse_reverse p
  cases he : p.reverse with
  | nil =>
    rw [he, List.reverse_nil] at hr
    rw [← hr]
    simp
  | cons a q =>
    rw [he, List.reverse_cons] at hr
    subst p
    let p := q.reverse
    have hd := hc.log_depth hM p hp.1.pre (hp.1 p a (edge_last p a)).1
    rw [List.length_append, List.length_singleton]
    exact hd

/-- Collect every terminal path. Neither cap truncates the search, every
output has a witness and every heavy label is covered. -/
theorem Local.log_search (h : s.Local g ν A θ ε) (hc : s.Charges M v) (hM : 0 < M) :
    ∃ H : Finset (List C), (∀ p, p ∈ H ↔ s.Output p) ∧ H.card ≤ Fintype.card I ∧
      (∀ p ∈ H, p.length ≤ 1 + Fintype.card I * (1 + ⌈Real.logb 2 (M / v)⌉₊) ∧
        ∃ i, s.err p i ≤ ε) ∧
      (∀ i, s.heavy i → ∃ p ∈ H, s.err p i ≤ ε) := by
  classical
  have hfin : {p | s.Output p}.Finite := by
    by_contra hi
    obtain ⟨P, hsub, hsize⟩ :=
      Set.Infinite.exists_subset_card_eq (show {p | s.Output p}.Infinite from hi)
        (Fintype.card I + 1)
    have hbound := h.output_width P (fun _ hp => hsub hp)
    omega
  have hmem : ∀ p, p ∈ hfin.toFinset ↔ s.Output p := fun _ => hfin.mem_toFinset
  refine ⟨hfin.toFinset, hmem, h.output_width _ (fun p hp => (hmem p).mp hp), ?_, ?_⟩
  · intro p hp
    have ho := (hmem p).mp hp
    exact ⟨hc.terminal_depth hM p ho, h.output_sound p ho⟩
  · intro i hi
    have hN : M ≤ 2 ^ ⌈Real.logb 2 (M / v)⌉₊ * v := by
      rw [← div_le_iff₀ hc.positive, ← Real.rpow_natCast]
      exact (Real.logb_le_iff_le_rpow (by norm_num) (div_pos hM hc.positive)).mp (Nat.le_ceil _)
    obtain ⟨p, hp, _, he⟩ := h.coverage hc _ hN i hi
    exact ⟨p, (hmem p).mpr hp, he⟩

/-- Restrict a local list by all consistency tests along its history. -/
def retained (s : Search I C X) (p : List C) (g : ℝ) : Finset X := by
  classical
  exact (s.localList p).filter fun x => s.Pass p x g

/-- The cluster identifiers in this transcript are the actual finite
components. A discarded node can use an empty list in every run. -/
structure Runs (s : Search I (Finset X) X) {R : Type*} [Fintype R]
    (L : List (Finset X) → R → Finset X) (B : ℝ) : Prop where
  root : ¬s.terminal []
  central_root : ∀ i, s.central [] i
  good : ∀ p, s.Valid p → ¬s.terminal p → ∃ G : Finset R,
    Fintype.card R < 2 * G.card ∧
    (∀ r ∈ G, ∀ x ∈ L p r, ∃ i, dist x (s.truth p i) ≤ (B^300)⁻¹) ∧
    (∀ i, s.heavy i ∧ s.central p i → ∀ r ∈ G, ∃ x ∈ L p r,
      dist x (s.truth p i) ≤ (B^300)⁻¹)
  vote : ∀ p, s.Valid p → ¬s.terminal p →
    s.localList p = prune (6 * (B^300)⁻¹) (pool (L p) (B^300)⁻¹).toList
  coord : ∀ p, s.Valid p → ¬s.terminal p → ∀ q a, Edge q a p →
    ∀ x ∈ s.localList p, ∀ i,
      dist (s.transfer p q x) (s.truth q i) ≤ B^12 * dist x (s.truth p i)
  active : ∀ p a, s.active p a ↔ s.Valid p ∧ ¬s.terminal p ∧
    a ∈ components (s.retained p (B^120)⁻¹) (B^120)⁻¹
  cluster : ∀ p a, s.active p a → s.cluster p a = a
  representative : ∀ p a, s.active p a → s.rep p a ∈ a
  refine_central : ∀ p a, s.Valid p → s.active p a → ¬s.terminal (p ++ [a]) →
    ∀ i, s.heavy i → s.central p i → dist (s.rep p a) (s.truth p i) ≤ (B^115)⁻¹ →
      s.central (p ++ [a]) i
  terminate : ∀ p a, s.Valid p → s.active p a → s.terminal (p ++ [a]) →
    ∀ i, dist (s.rep p a) (s.truth p i) ≤ (B^115)⁻¹ → s.err (p ++ [a]) i ≤ (B^5)⁻¹

/-- Majority voting, consistency filtering and clustering together imply
the combinatorial hypotheses used in the width and coverage proofs. -/
theorem Runs.toLocal {s : Search I (Finset X) X} {R : Type*} [Fintype R]
    {L : List (Finset X) → R → Finset X} {B : ℝ} (h : s.Runs L B)
    (hB : 8 ≤ B) (hk : (Fintype.card I : ℝ) ≤ B) :
    s.Local (B^120)⁻¹ (B^300)⁻¹ (B^12) (B^115)⁻¹ (B^5)⁻¹ := by
  classical
  have hb : 0 < B := by linarith
  have hlist (p) (hv : s.Valid p) (ht : ¬s.terminal p) :
      (s.localList p).card ≤ Fintype.card I ∧
      (∀ x ∈ s.localList p, ∃ i, dist x (s.truth p i) ≤ 3 * (B^300)⁻¹) ∧
      (∀ i, s.heavy i ∧ s.central p i → ∃ x ∈ s.localList p,
        dist x (s.truth p i) ≤ 7 * (B^300)⁻¹) := by
    obtain ⟨G, hG, hs, hc⟩ := h.good p hv ht
    rw [h.vote _ hv ht]
    exact local_pruning (L p) (B^300)⁻¹ (by positivity) (s.truth p)
      (fun i => s.heavy i ∧ s.central p i) G hG hs hc
  have hret (p) (hv : s.Valid p) (ht : ¬s.terminal p) :
      (s.retained p (B^120)⁻¹).card ≤ Fintype.card I := by
    unfold retained
    exact (card_filter_le ..).trans (hlist p hv ht).1
  have hcluster := fun p (hv : s.Valid p) (ht : ¬s.terminal p) =>
    clustering (s.retained p (B^120)⁻¹) (B^120)⁻¹ (by positivity) (Fintype.card I)
      (hret p hv ht)
  obtain ⟨htol, hbudget, hdiam⟩ := parameter_bounds _ _ hB hk
  refine ⟨h.root, h.central_root, fun p hv ht => (hlist p hv ht).2.1,
    fun p hv ht i hi hci => (hlist p hv ht).2.2 i ⟨hi, hci⟩, h.coord,
    ?_, ?_, ?_, ?_, ?_, h.refine_central, h.terminate, by positivity, by positivity,
    htol, hbudget, hdiam⟩
  · intro p a ha x hx
    rw [h.cluster p a ha] at hx
    obtain ⟨hv, ht, hac⟩ := (h.active p a).mp ha
    exact mem_filter.mp (((hcluster p hv ht).1 a hac).2 hx)
  · intro p hv ht x hx hp
    obtain ⟨a, hac, hxa⟩ := (hcluster p hv ht).2.1 x (mem_filter.mpr ⟨hx, hp⟩)
    have ha := (h.active p a).mpr ⟨hv, ht, hac⟩
    exact ⟨a, ha, by rwa [h.cluster p a ha]⟩
  · intro p a ha
    rw [h.cluster p a ha]
    exact h.representative p a ha
  · intro p a ha
    rw [h.cluster p a ha]
    obtain ⟨hv, ht, hac⟩ := (h.active p a).mp ha
    exact (hcluster p hv ht).2.2.1 a hac _ (h.representative p a ha)
  · intro p a b ha hb' hne
    rw [h.cluster p a ha, h.cluster p b hb']
    obtain ⟨hv, ht, hac⟩ := (h.active p a).mp ha
    exact (hcluster p hv ht).2.2.2 a hac b ((h.active p b).mp hb').2.2 hne

open Classical in
/-- Enumerate all branches at one depth, extending each nonterminal node
by its actual set of clusters. The root has depth zero. -/
def frontier (s : Search I (Finset X) X) (B : ℝ) : ℕ → Finset (List (Finset X))
  | 0 => {[]}
  | n+1 => (frontier s B n).biUnion fun p =>
      if s.terminal p then ∅ else
        (components (s.retained p (B^120)⁻¹) (B^120)⁻¹).image fun a => p ++ [a]

open Classical in
def outputs (s : Search I (Finset X) X) (B : ℝ) (D : ℕ) : Finset (List (Finset X)) :=
  (range (D+1)).biUnion fun n => (s.frontier B n).filter s.terminal

def depthCap (k : ℕ) (M v : ℝ) : ℕ := 1 + k * (1 + ⌈Real.logb 2 (M / v)⌉₊)

def references {Y : Type*} (s : Search I (Finset X) X) (B M v : ℝ)
    (emit : List (Finset X) → Y) : List Y :=
  (s.outputs B (depthCap (Fintype.card I) M v)).toList.map emit

section Enumeration
variable {s : Search I (Finset X) X} {R : Type*} [Fintype R]
  {L : List (Finset X) → R → Finset X} {B : ℝ}

omit [Fintype I] in
theorem Runs.mem_frontier (h : s.Runs L B) (n : ℕ) (p : List (Finset X)) :
    p ∈ s.frontier B n ↔ s.Valid p ∧ p.length = n := by
  classical
  induction n generalizing p with
  | zero =>
    rw [frontier, mem_singleton]
    constructor
    · rintro rfl
      exact ⟨s.valid_root, rfl⟩
    · exact fun h => List.length_eq_zero_iff.mp h.2
  | succ n ih =>
    rw [frontier, mem_biUnion]
    constructor
    · rintro ⟨q, hq, hp⟩
      obtain ⟨hv, hl⟩ := (ih q).mp hq
      split at hp
      next => exact False.elim (notMem_empty _ hp)
      next ht =>
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
        exact ⟨hv.extend ht ((h.active q a).mpr ⟨hv, ht, ha⟩), by simp [hl]⟩
    · rintro ⟨hv, hl⟩
      have hr := List.reverse_reverse p
      cases he : p.reverse with
      | nil =>
        rw [he, List.reverse_nil] at hr
        rw [← hr] at hl
        simp at hl
      | cons a q =>
        rw [he, List.reverse_cons] at hr
        subst p
        obtain ⟨ht, ha⟩ := hv q.reverse a (edge_last _ _)
        have hq : q.reverse.length = n := by simpa using hl
        refine ⟨q.reverse, (ih _).mpr ⟨hv.pre, hq⟩, ?_⟩
        rw [ite_eq_right ht]
        exact mem_image.mpr ⟨a, ((h.active _ _).mp ha).2.2, rfl⟩

omit [Fintype I] in
theorem Runs.mem_outputs (h : s.Runs L B) (D : ℕ) (p : List (Finset X)) :
    p ∈ s.outputs B D ↔ s.Output p ∧ p.length ≤ D := by
  classical
  rw [outputs, mem_biUnion]
  constructor
  · rintro ⟨n, hn, hp⟩
    obtain ⟨hmem, ht⟩ := mem_filter.mp hp
    obtain ⟨hv, rfl⟩ := (h.mem_frontier _ _).mp hmem
    exact ⟨⟨hv, ht⟩, Nat.lt_succ_iff.mp (mem_range.mp hn)⟩
  · rintro ⟨⟨hv, ht⟩, hl⟩
    exact ⟨p.length, mem_range.mpr (Nat.lt_succ_iff.mpr hl),
      mem_filter.mpr ⟨(h.mem_frontier _ _).mpr ⟨hv, rfl⟩, ht⟩⟩

/-- The explicit finite enumeration meets the single-threshold interface:
each level fits its width cap, the output fits its cardinality cap, each
output has a witness, and every heavy component is represented. -/
theorem Runs.references {Y : Type*} [PseudoMetricSpace Y] (h : s.Runs L B)
    (hc : s.Charges M v) (hM : 0 < M) (hB : 8 ≤ B) (hk : (Fintype.card I : ℝ) ≤ B)
    (truth : I → Y) (w : I → ℝ) (τ : ℝ) (emit : List (Finset X) → Y)
    (hh : ∀ i, s.heavy i ↔ τ ≤ w i)
    (he : ∀ p, s.Output p → ∀ i, s.err p i = dist (truth i) (emit p)) :
    (∀ n, (s.frontier B (n+1)).card ≤ Fintype.card I) ∧
    (s.references B M v emit).length ≤ Fintype.card I ∧
    (∀ y ∈ s.references B M v emit, ∃ i, dist (truth i) y ≤ (B^5)⁻¹) ∧
    (∀ i, τ ≤ w i → ∃ y ∈ s.references B M v emit, dist (truth i) y ≤ (B^5)⁻¹) := by
  classical
  have hl := h.toLocal hB hk
  obtain ⟨P, hm, hp, hs, hcov⟩ := hl.log_search hc hM
  have heq : s.outputs B (depthCap (Fintype.card I) M v) = P := by
    ext p
    rw [h.mem_outputs, hm]
    exact ⟨And.left, fun ho => ⟨ho, hc.terminal_depth hM p ho⟩⟩
  unfold Search.references
  rw [heq]
  refine ⟨fun n => hl.level_width _ n (fun p hv => (h.mem_frontier _ p).mp hv),
    by simpa using hp, ?_, ?_⟩
  · intro y hy
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hy
    have hpm := mem_toList.mp hp'
    obtain ⟨i, hi⟩ := (hs p hpm).2
    exact ⟨i, by rwa [← he p ((hm p).mp hpm) i]⟩
  · intro i hi
    obtain ⟨p, hp', hpi⟩ := hcov i ((hh i).mpr hi)
    exact ⟨emit p, List.mem_map.mpr ⟨p, mem_toList.mpr hp', rfl⟩,
      by rwa [← he p ((hm p).mp hp') i]⟩

open Classical in
/-- Return the empty list if a level or the list itself exceeds k.
This is the extensional specification of the abort checks. -/
def checked {Y : Type*} (s : Search I (Finset X) X) (B M v : ℝ)
    (emit : List (Finset X) → Y) : List Y :=
  if (∀ n ∈ range (depthCap (Fintype.card I) M v),
      (s.frontier B (n+1)).card ≤ Fintype.card I) ∧
      (s.references B M v emit).length ≤ Fintype.card I
  then s.references B M v emit else []

/-- The hard cap holds on arbitrary inputs, including failed trials. -/
theorem checked_length {Y : Type*} (s : Search I (Finset X) X) (B M v : ℝ)
    (emit : List (Finset X) → Y) : (s.checked B M v emit).length ≤ Fintype.card I := by
  unfold checked
  split
  next h => exact h.2
  next => simp

theorem Runs.checked_spec {Y : Type*} [PseudoMetricSpace Y] (h : s.Runs L B)
    (hc : s.Charges M v) (hM : 0 < M) (hB : 8 ≤ B) (hk : (Fintype.card I : ℝ) ≤ B)
    (truth : I → Y) (w : I → ℝ) (τ : ℝ) (emit : List (Finset X) → Y)
    (hh : ∀ i, s.heavy i ↔ τ ≤ w i)
    (he : ∀ p, s.Output p → ∀ i, s.err p i = dist (truth i) (emit p)) :
    (∀ y ∈ s.checked B M v emit, ∃ i, dist (truth i) y ≤ (B^5)⁻¹) ∧
    (∀ i, τ ≤ w i → ∃ y ∈ s.checked B M v emit, dist (truth i) y ≤ (B^5)⁻¹) := by
  obtain ⟨hw, hl, hok⟩ := h.references hc hM hB hk truth w τ emit hh he
  unfold checked
  split
  next => exact hok
  next ht => exact False.elim (ht ⟨fun n _ => hw n, hl⟩)

end Enumeration

end Search
end
end GMM.Tree
end PartTreeCover


/-! ## Slab -/
section PartSlab











/-!
# A slab cut via three homothetic copies

A compact subset of a thin slab cannot contain more than 8/21 of the
volume of a convex compact body that also contains a sufficiently distant
point. The proof uses neither a section density nor a boundary regularity
assumption. A translated affine functional is encoded by shifting α.
-/
namespace GMM.Slab

open MeasureTheory Set Module
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def copyAt (z : E) (S : Set E) (t : ℝ) : Set E :=
  (AffineMap.homothety z (1-t)) '' S

private theorem hom_value (z x : E) (t : ℝ) :
    AffineMap.homothety z (1-t) x = t • z + (1-t) • x := by
  rw [AffineMap.homothety_apply]
  change (1-t) • (x-z) + z = _
  rw [← AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module, sub_sub_cancel]

private theorem compact_copy (z : E) {S : Set E} (hc : IsCompact S) (t : ℝ) :
    IsCompact (copyAt z S t) := by
  unfold copyAt
  apply hc.image
  have he : (AffineMap.homothety z (1-t) : E → E) = fun x => t • z + (1-t) • x :=
    funext fun x => hom_value z x t
  rw [he]
  exact continuous_const.add (continuous_const.smul continuous_id)

private theorem subset_copy {z : E} {K S : Set E} (hK : Convex ℝ K)
    (hz : z ∈ K) (hs : S ⊆ K) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    copyAt z S t ⊆ K := by
  rintro _ ⟨x, hx, rfl⟩
  rw [hom_value]
  exact hK hz (hs hx) ht.1 (sub_nonneg.mpr ht.2) (by ring)

private theorem proj_copy {z : E} {S : Set E} {ℓ : E →ₗ[ℝ] ℝ} {α r t : ℝ}
    (hS : ∀ x ∈ S, |ℓ x - α| ≤ r)
    (ht : t ∈ Icc (0 : ℝ) 1) {y : E} (hy : y ∈ copyAt z S t) :
    |ℓ y - α - t * (ℓ z - α)| ≤ r := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [hom_value, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have he : t * ℓ z + (1 - t) * ℓ x - α - t * (ℓ z - α) =
      (1 - t) * (ℓ x - α) := by ring
  rw [he, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1])).trans (hS x hx)

private theorem copies_disjoint {z : E} {S : Set E} {ℓ : E →ₗ[ℝ] ℝ} {α r a b : ℝ}
    (hS : ∀ x ∈ S, |ℓ x - α| ≤ r)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b)
    (hgap : 2 * r < (b - a) * |ℓ z - α|) :
    Disjoint (copyAt z S a) (copyAt z S b) := by
  rw [Set.disjoint_left]
  intro y hya hyb
  have d1 := proj_copy hS ha hya
  have d2 := proj_copy hS hb hyb
  let x := ℓ y - α - a * (ℓ z - α)
  let w := ℓ y - α - b * (ℓ z - α)
  have h : |x - w| ≤ r + r := (abs_sub x w).trans (add_le_add d1 d2)
  have he : x - w = (b - a) * (ℓ z - α) := by unfold x w; ring
  rw [he, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)] at h
  linarith

section Haar
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem volume_copy (z : E) (S : Set E) (t : ℝ) (ht : t ≤ 1) :
    μ.real (copyAt z S t) = (1 - t) ^ finrank ℝ E * μ.real S := by
  change (μ ((AffineMap.homothety z (1-t)) '' S)).toReal = (1 - t) ^ finrank ℝ E * (μ S).toReal
  rw [μ.addHaar_image_homothety, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht) _)]

private theorem bernoulli (t : ℝ) (ht : t ≤ 1) (d : ℕ) :
    1 - d * t ≤ (1 - t) ^ d := by
  have h := one_add_mul_le_pow (a := -t) (by linarith) d
  simpa [sub_eq_add_neg, mul_neg] using h

/-- At most 8/21 of the volume survives a cut of radius r when a point of
the parent is more than 16 d r from the slab center in projection. -/
theorem volume_of_slab {K S : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hc : IsCompact S) (hsub : S ⊆ K) {z : E} (hz : z ∈ K)
    (ℓ : E →ₗ[ℝ] ℝ) (α r : ℝ) (hslab : ∀ x ∈ S, |ℓ x - α| ≤ r)
    (hd : 0 < finrank ℝ E) (hfar : 16 * (finrank ℝ E : ℝ) * r < |ℓ z - α|) :
    μ.real S ≤ (8/21 : ℝ) * μ.real K := by
  let d : ℝ := finrank ℝ E
  have hd' : 1 ≤ d := by
    unfold d
    exact_mod_cast (show 1 ≤ finrank ℝ E from hd)
  have hd0 : 0 < d := by linarith
  let t : ℝ := 1 / (8*d)
  have ht0 : 0 < t := by unfold t; positivity
  have htd : d*t = 1 / 8 := by unfold t; field_simp
  have h2 : 2*t ≤ 1 := by nlinarith
  have htA : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have htB : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, by linarith⟩
  have htC : 2*t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, h2⟩
  have hgap : 2*r < t * |ℓ z - α| := by
    change 16*d*r < _ at hfar
    refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left hfar ht0)
    linarith [show 16*r*(d*t)=16*r*(1/8) by rw [htd]]
  let A := copyAt z S 0
  let B := copyAt z S t
  let C := copyAt z S (2*t)
  have hab : Disjoint A B := copies_disjoint hslab htA htB ht0.le (by linarith)
  have hac : Disjoint A C := copies_disjoint hslab htA htC htC.1 (by
    linarith [mul_nonneg ht0.le (abs_nonneg (ℓ z - α))])
  have hbc : Disjoint B C := copies_disjoint hslab htB htC (by linarith) (by linarith)
  have hu : Disjoint (A ∪ B) C := by
    rw [Set.disjoint_left] at hac hbc ⊢
    rintro x (hx | hx) hy
    · exact hac hx hy
    · exact hbc hx hy
  have hA := compact_copy z hc 0
  have hB := compact_copy z hc t
  have hC := compact_copy z hc (2*t)
  have hsub' : (A ∪ B) ∪ C ⊆ K :=
    union_subset (union_subset (subset_copy hconv hz hsub htA) (subset_copy hconv hz hsub htB))
      (subset_copy hconv hz hsub htC)
  have hvol : μ.real ((A ∪ B) ∪ C) ≤ μ.real K :=
    measureReal_mono hsub' hK.measure_lt_top.ne
  rw [measureReal_union hu hC.measurableSet (hA.union hB).measure_lt_top.ne hC.measure_lt_top.ne,
    measureReal_union hab hB.measurableSet hA.measure_lt_top.ne hB.measure_lt_top.ne] at hvol
  unfold A B C at hvol
  rw [volume_copy μ z S 0 htA.2, volume_copy μ z S t htB.2, volume_copy μ z S (2*t) htC.2] at hvol
  simp only [sub_zero, one_pow, one_mul] at hvol
  have hb : (7:ℝ)/8 ≤ (1-t)^finrank ℝ E := by
    refine le_trans ?_ (bernoulli t htB.2 (finrank ℝ E))
    change (7:ℝ)/8 ≤ 1 - d*t
    linarith
  have hc' : (3:ℝ)/4 ≤ (1-2*t)^finrank ℝ E := by
    refine le_trans ?_ (bernoulli (2*t) htC.2 (finrank ℝ E))
    change (3:ℝ)/4 ≤ 1 - d*(2*t)
    linarith
  have hS : 0 ≤ μ.real S := measureReal_nonneg
  linarith [mul_le_mul_of_nonneg_right hb hS, mul_le_mul_of_nonneg_right hc' hS]

theorem paper_gap (d : ℕ) (B : ℝ) (hd : 0 < d)
    (hB : 2 ≤ B) (hdb : (d : ℝ) ≤ B) :
    16 * (d : ℝ) * ((B^40)⁻¹ * B^3) < 1 / (2 * Real.sqrt d) := by
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
  have hb : 0 < B := by linarith
  have hd₀ : (0 : ℝ) < d := by linarith
  have hs : Real.sqrt d ≤ B := by
    have hh := Real.sq_sqrt hd₀.le
    nlinarith [Real.sqrt_nonneg d, show (d : ℝ) ≤ (d : ℝ)^2 by nlinarith]
  have h32 : (32 : ℝ) < B^35 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB 35
    exact lt_of_lt_of_le (by norm_num) h
  have h : 32 * (d : ℝ) * Real.sqrt d < B^37 := by
    calc
      _ ≤ 32 * B * B := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hdb (by norm_num)) hs
          (Real.sqrt_nonneg _) (by positivity)
      _ = 32 * B^2 := by ring
      _ < B^35 * B^2 := mul_lt_mul_of_pos_right h32 (by positivity)
      _ = _ := by ring
  rw [lt_div_iff₀ (by positivity)]
  calc
    _ = (32 * (d : ℝ) * Real.sqrt d) / B^37 := by field_simp; ring
    _ < 1 := (div_lt_one (by positivity)).mpr h

theorem paper_halving {K S : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hc : IsCompact S) (hsub : S ⊆ K) {z : E} (hz : z ∈ K)
    (ℓ : E →ₗ[ℝ] ℝ) (α B : ℝ) (hslab : ∀ x ∈ S, |ℓ x - α| ≤ (B^40)⁻¹ * B^3)
    (hd : 0 < finrank ℝ E) (hB : 2 ≤ B) (hdb : (finrank ℝ E : ℝ) ≤ B)
    (hfar : 1 / (2 * Real.sqrt (finrank ℝ E)) ≤ |ℓ z - α|) :
    2 * μ.real S ≤ μ.real K := by
  have hgap := lt_of_lt_of_le (paper_gap _ B hd hB hdb) hfar
  have h := volume_of_slab μ hK hconv hc hsub hz ℓ α _ hslab hd hgap
  linarith [show 0 ≤ μ.real K from measureReal_nonneg]

end Haar

/-- The images 0 and e_j of retained points guarantee a point far
from the splitting plane, without probabilistic assumptions. -/
theorem far_coordinate (d : ℕ) (v : Fin d → ℝ)
    (hunit : ∑ j, (v j)^2 = 1) (α : ℝ) :
    1 / (2 * Real.sqrt d) ≤ |(0:ℝ) - α| ∨
    ∃ j, 1 / (2 * Real.sqrt d) ≤ |v j - α| := by
  have hd : 0 < d := by
    by_contra hn
    have hz : d = 0 := by omega
    subst d
    simp at hunit
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt d := by positivity
  by_contra h
  have h₀ : |(0:ℝ) - α| < 1 / (2 * Real.sqrt d) := lt_of_not_ge (fun he => h (Or.inl he))
  have he : 1 / (2 * Real.sqrt d) + 1 / (2 * Real.sqrt d) = 1 / Real.sqrt d := by
    field_simp; ring
  have hv (j : Fin d) : (v j)^2 < 1 / (d:ℝ) := by
    have hj : |v j - α| < 1 / (2 * Real.sqrt d) :=
      lt_of_not_ge (fun hge => h (Or.inr ⟨j, hge⟩))
    have hlt : |v j| < 1 / Real.sqrt d := by
      calc
        _ = |(v j - α) - (0 - α)| := by ring_nf
        _ ≤ _ := abs_sub _ _
        _ < _ := (add_lt_add hj h₀).trans_eq he
    have hsq : |v j| ^ 2 < (1 / Real.sqrt d) ^ 2 := by nlinarith [abs_nonneg (v j)]
    rwa [sq_abs, div_pow, one_pow, Real.sq_sqrt hd'.le] at hsq
  have hu : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩, Finset.mem_univ _⟩
  have hsum := Finset.sum_lt_sum_of_nonempty hu (fun j _ => hv j)
  rw [hunit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have heq : (d:ℝ) * (1 / (d:ℝ)) = 1 := by field_simp
  linarith

/-- Deterministic ball and slab checks for all latent vectors in the
central ball. The two one-dimensional error hypotheses come from comparing
the true mean and directional variance with their representative. -/
theorem central_image (F : E →L[ℝ] E) (v : E →L[ℝ] ℝ) (m z : E)
    (α B : ℝ) (hB : 8 ≤ B) (hd : (finrank ℝ E : ℝ) ≤ B)
    (hmom : ‖m‖^2 + ‖F‖^2 ≤ 8 * (finrank ℝ E : ℝ))
    (hmean : |v m - α| ≤ (B^115)⁻¹)
    (hvar : ‖v.comp F‖^2 ≤ (B^100)⁻¹ + (B^115)⁻¹) (hz : ‖z‖ ≤ B^2) :
    ‖m + F z‖ ≤ B^5 ∧ |v (m + F z) - α| ≤ (B^40)⁻¹ * B^3 := by
  have hb : 0 < B := by linarith
  have hb₁ : 1 ≤ B := by linarith
  have hm : ‖m‖ ≤ B := by nlinarith [sq_nonneg ‖F‖]
  have hf : ‖F‖ ≤ B := by nlinarith [sq_nonneg ‖m‖]
  constructor
  · calc
      _ ≤ ‖m‖ + ‖F z‖ := norm_add_le _ _
      _ ≤ B + B * B^2 := add_le_add hm
        ((F.le_opNorm z).trans (mul_le_mul hf hz (norm_nonneg _) hb.le))
      _ ≤ 2 * B^3 := by
        have h : B^1 ≤ B^3 := pow_le_pow_right₀ hb₁ (by norm_num)
        rw [pow_one] at h
        linarith
      _ ≤ B^2 * B^3 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = B^5 := by ring
  · have h115 : (B^115)⁻¹ ≤ (B^100)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ hb₁ (by norm_num))
    have h48 : (B^115)⁻¹ ≤ (B^48)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ hb₁ (by norm_num))
    have hsq : (2 * (B^50)⁻¹)^2 = 4 * (B^100)⁻¹ := by field_simp; ring
    have hlin : ‖v.comp F‖ ≤ 2 * (B^50)⁻¹ := by
      have hp : 0 ≤ 2 * (B^50)⁻¹ := by positivity
      have h100 : 0 ≤ (B^100)⁻¹ := by positivity
      nlinarith only [hvar, h115, hsq, hp, h100]
    have hvz : |v (F z)| ≤ 2 * (B^48)⁻¹ := by
      rw [← Real.norm_eq_abs]
      change ‖(v.comp F) z‖ ≤ _
      calc
        _ ≤ ‖v.comp F‖ * ‖z‖ := (v.comp F).le_opNorm z
        _ ≤ 2 * (B^50)⁻¹ * B^2 := mul_le_mul hlin hz (norm_nonneg _) (by positivity)
        _ = _ := by field_simp
    have h11 : 3 ≤ B^11 := by
      have h : B^1 ≤ B^11 := pow_le_pow_right₀ hb₁ (by norm_num)
      rw [pow_one] at h
      linarith
    rw [map_add, add_sub_right_comm]
    calc
      _ ≤ |v m - α| + |v (F z)| := abs_add_le _ _
      _ ≤ 3 * (B^48)⁻¹ := by linarith
      _ ≤ B^11 * (B^48)⁻¹ := mul_le_mul_of_nonneg_right h11 (by positivity)
      _ = _ := by field_simp

end
end GMM.Slab

namespace GMM.Tree.Search

open MeasureTheory Set Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Discharge the charging hypotheses with nested bodies and a retained
pilot point witnessing the slab inequality at each refinement. -/
theorem charges_of_bodies {I C X : Type*} (s : Search I C X)
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : List C → I → Set E) (B M v : ℝ) (hv : 0 < v)
    (hd : 0 < finrank ℝ E) (hB : 2 ≤ B) (hdb : (finrank ℝ E : ℝ) ≤ B)
    (hvol : ∀ p i, s.vol p i = μ.real (K p i))
    (hinit : ∀ i, μ.real (K [] i) ≤ M)
    (hcompact : ∀ p i, IsCompact (K p i)) (hconv : ∀ p i, Convex ℝ (K p i))
    (hchild : ∀ p a, s.Valid (p ++ [a]) → ¬ s.terminal (p ++ [a]) →
      (∀ i, K (p ++ [a]) i ⊆ K p i) ∧
      ∃ i, v ≤ μ.real (K p i) ∧ ∃ z ∈ K p i, ∃ ℓ : E →ₗ[ℝ] ℝ, ∃ α : ℝ,
        (∀ x ∈ K (p ++ [a]) i, |ℓ x - α| ≤ (B^40)⁻¹ * B^3) ∧
        1 / (2 * Real.sqrt (finrank ℝ E)) ≤ |ℓ z - α|) :
    s.Charges M v := by
  refine ⟨fun i => by rw [hvol]; exact hinit i, ?_, hv⟩
  intro p a hpa ht
  obtain ⟨hsub, i, hi, z, hz, ℓ, α, hs, hf⟩ := hchild p a hpa ht
  refine ⟨?_, i, ?_, ?_⟩
  · intro j
    rw [hvol, hvol]
    exact measureReal_mono (hsub j) (hcompact p j).measure_lt_top.ne
  · rw [hvol]
    exact hi
  · rw [hvol, hvol]
    exact GMM.Slab.paper_halving μ (hcompact p i) (hconv p i) (hcompact _ i)
      (hsub i) hz ℓ α B hs hd hB hdb hf

end GMM.Tree.Search
end PartSlab


/-! ## Adaptive -/
section PartAdaptive











/-!
# Weight-adaptive selection of references

The metric argument works in every pseudometric space. The lists supplied to
`run` represent the outputs of single-threshold calls, including arbitrary values
on failure. The theorem `adaptive_references` assumes only the two accuracy
properties of those calls, restricted to the scales actually used. It does
not assume they have bounded length.

The sorting order is reversed because the greedy scan is a right fold.
-/

noncomputable section
open scoped BigOperators
namespace GMM.Adaptive

/-- First omitted scale. The integer indices used are exactly those with
`2 ^ j * τ ≤ 1` when `τ > 0`. -/
def scales (τ : ℝ) : ℕ :=
  Nat.find (pow_unbounded_of_one_lt (1 / τ) (show (1:ℝ) < 2 by norm_num))

theorem mem_scales {τ : ℝ} (hτ : 0 < τ) {j : ℕ} :
    j < scales τ ↔ (2:ℝ)^j * τ ≤ 1 := by
  let ex := pow_unbounded_of_one_lt (1 / τ) (show (1:ℝ) < 2 by norm_num)
  constructor
  · intro hj
    exact (le_div_iff₀ hτ).mp (not_lt.mp (Nat.find_min ex hj))
  · intro hj
    by_contra! hj'
    have h : 1 / τ < (2:ℝ)^scales τ := Nat.find_spec ex
    exact (not_lt.mpr ((le_div_iff₀ hτ).mpr hj))
      (h.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj'))

theorem locate_scale {τ x : ℝ} (hτ : 0 < τ) (hx : τ ≤ x) (hx' : x ≤ 1) :
    ∃ j, j < scales τ ∧ (2:ℝ)^j * τ ≤ x ∧ x < 2 * (2^j * τ) := by
  let H := pow_unbounded_of_one_lt (x / τ) (show (1:ℝ) < 2 by norm_num)
  have h : x / τ < (2:ℝ)^(Nat.find H) := Nat.find_spec H
  have hn : Nat.find H ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at h
    exact (not_lt.mpr hx) (by simpa using (div_lt_iff₀ hτ).mp h)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hj' : (2:ℝ)^j * τ ≤ x :=
    (le_div_iff₀ hτ).mp (not_lt.mp (Nat.find_min H (by omega : j < Nat.find H)))
  refine ⟨j, (mem_scales hτ).mpr (hj'.trans hx'), hj', ?_⟩
  rw [hj,pow_succ] at h
  exact ((div_lt_iff₀ hτ).mp h).trans_eq (by ring)

theorem dyadic_exists (x : ℝ) : ∃ j : ℕ, x ≤ (2:ℝ)^j := by
  obtain ⟨j,h⟩ := pow_unbounded_of_one_lt x (show (1:ℝ) < 2 by norm_num)
  exact ⟨j,h.le⟩

/-- Rounding up to a dyadic precision, restricted to nonnegative powers. -/
def dyadic (x : ℝ) : ℝ := (2:ℝ)^Nat.find (dyadic_exists x)

theorem dyadic_spec {x : ℝ} (hx : 1 ≤ x) : x ≤ dyadic x ∧ dyadic x < 2*x := by
  refine ⟨Nat.find_spec (dyadic_exists x), ?_⟩
  unfold dyadic
  cases he : Nat.find (dyadic_exists x) with
  | zero => rw [pow_zero]; linarith
  | succ j =>
    have h := Nat.find_min (dyadic_exists x) (show j < Nat.find (dyadic_exists x) by omega)
    rw [pow_succ]
    linarith [lt_of_not_ge h]

/-- Exact target precision before rounding, written with natural and real powers. -/
def target (B L : ℝ) (j : ℕ) := B * ((2:ℝ)^j) ^ (1/L)

theorem target_ge {B L : ℝ} (hB : 0 < B) (hL : 0 < L) (j : ℕ) :
    B ≤ target B L j := by
  have h : 1 ≤ ((2:ℝ)^j) ^ (1/L) :=
    Real.one_le_rpow (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (by positivity)
  exact le_mul_of_one_le_right hB.le h

theorem target_dyadic {B L : ℝ} (hB : 1 ≤ B) (hL : 0 < L) (j : ℕ) :
    target B L j ≤ dyadic (target B L j) ∧ dyadic (target B L j) < 2 * target B L j :=
  dyadic_spec (hB.trans (target_ge (by linarith) hL j))

theorem scale_error {B L τ x b : ℝ} {j : ℕ}
    (hB : 0 < B) (hL : 0 < L) (_hτ : 0 < τ) (hx : 0 < x)
    (hi : x < 2 * ((2:ℝ)^j * τ)) (hb : target B L j ≤ b) :
    (b ^ 5)⁻¹ ≤ (B ^ 5)⁻¹ * (2 * τ / x) ^ (5 / L) := by
  have hq : 0 < (2:ℝ)^j := by positivity
  have h1 : ((2:ℝ)^j)⁻¹ ≤ 2 * τ / x := by
    rw [inv_eq_one_div]
    exact (div_le_div_iff₀ hq hx).mpr (by linarith)
  calc
    (b ^ 5)⁻¹ ≤ ((target B L j) ^ 5)⁻¹ :=
      inv_anti₀ (pow_pos (hB.trans_le (target_ge hB hL j)) _) (pow_le_pow_left₀
        (hB.trans_le (target_ge hB hL j)).le hb _)
    _ = (B ^ 5)⁻¹ * (((2:ℝ)^j)⁻¹) ^ (5 / L) := by
      unfold target
      rw [mul_pow, mul_inv, Real.inv_rpow hq.le, ← Real.rpow_mul_natCast hq.le]
      rw [show (1 / L) * ((5 : ℕ) : ℝ) = 5 / L by norm_num; ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) h1 (by positivity)) (by positivity)

variable {X : Type*} [PseudoMetricSpace X] {k : ℕ}

abbrev Tagged (X : Type*) := X × ℝ

open Classical in
/-- The recursion processes the suffix first. Thus the most precise (smallest
radius) entries are considered before any less precise entries. -/
def greedy : List (Tagged X) → List (Tagged X)
  | [] => []
  | p :: ps =>
    let tail := greedy ps
    if ∀ q ∈ tail, 2 * p.2 < dist p.1 q.1 then p :: tail else tail

theorem greedy_subset (ps : List (Tagged X)) : greedy ps ⊆ ps := by
  intro q hq
  induction ps with
  | nil => exact hq
  | cons p ps ih =>
    simp only [greedy] at hq
    split at hq
    · rcases List.mem_cons.mp hq with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons_of_mem _ (ih hq)

theorem greedy_covers {ps : List (Tagged X)} {p : Tagged X} (hp : p ∈ ps)
    (hr : 0 ≤ p.2) : ∃ q ∈ greedy ps, dist p.1 q.1 ≤ 2 * p.2 := by
  induction ps with
  | nil => simp at hp
  | cons a ps ih =>
    simp only [greedy]
    rcases List.mem_cons.mp hp with heq | h
    · subst a
      split
      · exact ⟨p, List.mem_cons_self, by rw [dist_self]; linarith⟩
      · rename_i hskip
        push Not at hskip
        exact hskip
    · obtain ⟨q,hq,hd⟩ := ih h
      exact ⟨q, by split <;> simp [hq], hd⟩

/-- Two retained candidates have disjoint closed balls at their own radii. -/
theorem greedy_disjoint {ps : List (Tagged X)}
    (hps : ps.Pairwise (fun a b => b.2 ≤ a.2)) :
    (greedy ps).Pairwise (fun a b => a.2 + b.2 < dist a.1 b.1) := by
  induction ps with
  | nil => exact List.Pairwise.nil
  | cons p ps ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hps
    simp only [greedy]
    split
    · rename_i hkeep
      refine List.pairwise_cons.mpr ⟨?_, ih htail⟩
      intro q hq
      have ha : q.2 ≤ p.2 := hhead q (greedy_subset _ hq)
      exact lt_of_le_of_lt (by linarith : p.2 + q.2 ≤ 2 * p.2) (hkeep q hq)
    · exact ih htail

/-- Charge each kept list position to one component in its ball.
Disjointness forces this map to be injective even when components repeat. -/
theorem packing_bound (g : Fin k → X) (ps : List (Tagged X))
    (hsep : ps.Pairwise (fun a b => a.2 + b.2 < dist a.1 b.1))
    (hs : ∀ p ∈ ps, ∃ i, dist (g i) p.1 ≤ p.2) : ps.length ≤ k := by
  have H (j : Fin ps.length) := hs (ps.get j) (List.get_mem ps j)
  choose f hf using H
  have hne (j l : Fin ps.length) (hjl : j < l) : f j ≠ f l := by
    intro he
    have h := hf j
    rw [he, dist_comm] at h
    have hd : (ps.get j).2 + (ps.get l).2 < dist (ps.get j).1 (ps.get l).1 :=
      hsep.rel_get_of_lt hjl
    exact hd.not_ge ((dist_triangle _ (g (f l)) _).trans (add_le_add h (hf l)))
  have hinj : Function.Injective f := by
    intro j l he
    rcases lt_trichotomy j l with h | h | h
    · exact False.elim (hne j l h he)
    · exact h
    · exact False.elim (hne l j h he.symm)
  simpa using Fintype.card_le_of_injective f hinj

/-- Concatenate, tagging each reference by its own radius. -/
def pool (τ : ℝ) (b : ℕ → ℝ) (H : ℕ → List X) : List (Tagged X) :=
  (List.range (scales τ)).flatMap (fun j => (H j).map (fun h => (h, (b j ^ 5)⁻¹)))

omit [PseudoMetricSpace X] in
theorem mem_pool {τ : ℝ} {b : ℕ → ℝ} {H : ℕ → List X} {p : Tagged X} :
    p ∈ pool τ b H ↔ ∃ j, j < scales τ ∧ ∃ h ∈ H j, (h, (b j ^ 5)⁻¹) = p := by
  simp only [pool, List.mem_flatMap, List.mem_range, List.mem_map]

def ordered (ps : List (Tagged X)) :=
  ps.mergeSort (fun a b => decide (b.2 ≤ a.2))

omit [PseudoMetricSpace X] in
theorem ordered_spec (ps : List (Tagged X)) :
    (ordered ps).Pairwise (fun a b => b.2 ≤ a.2) := by
  unfold ordered
  have ht : ∀ a b c : Tagged X, decide (b.2 ≤ a.2) = true →
      decide (c.2 ≤ b.2) = true → decide (c.2 ≤ a.2) = true := by
    simp only [decide_eq_true_eq]
    exact fun _ _ _ hab hbc => hbc.trans hab
  have hall : ∀ a b : Tagged X, (decide (b.2 ≤ a.2) || decide (a.2 ≤ b.2)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact fun a b => le_total _ _
  simpa only [decide_eq_true_eq] using (List.pairwise_mergeSort (le := fun a b : Tagged X => decide (b.2 ≤ a.2))
    ht hall ps)

/-- Prune the pooled references and remove their tags, checking the length
even on bad input. -/
def run (k : ℕ) (τ : ℝ) (b : ℕ → ℝ) (H : ℕ → List X) : List X :=
  let ys := greedy (ordered (pool τ b H))
  if ys.length ≤ k then ys.map Prod.fst else []

theorem length_run (k : ℕ) (τ : ℝ) (b : ℕ → ℝ) (H : ℕ → List X) :
    (run k τ b H).length ≤ k := by
  simp only [run]
  split <;> simp_all

theorem exists_heavy (w : Fin k → ℝ) (τ : ℝ)
    (hw : ∑ i, w i = 1) (hτ : (k:ℝ) * τ ≤ 1) :
    ∃ i, τ ≤ w i := by
  by_contra! hb
  have hk : 0 < k := by
    by_contra! hn
    have hk0 : k = 0 := by omega
    subst k
    simp at hw
  let i : Fin k := ⟨0,hk⟩
  have hsum : ∑ i, w i < ∑ _ : Fin k, τ :=
    Finset.sum_lt_sum (fun j _ => (hb j).le) ⟨i, Finset.mem_univ _, hb i⟩
  rw [hw] at hsum
  have : 1 < (k:ℝ) * τ := by simpa using hsum
  exact hτ.not_gt this

/-- Deterministic assertion of the adaptive theorem on simultaneous success
of the single-threshold calls. No statistical or complexity statement is
assumed or concluded. The precision function may in particular be
`fun j => dyadic (target B L j)` for `B ≥ 1`. -/
theorem adaptive_references (g : Fin k → X) (w : Fin k → ℝ) (τ B L : ℝ)
    (b : ℕ → ℝ) (H : ℕ → List X)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hτ : 0 < τ) (hk : (k:ℝ) * τ ≤ 1) (hB : 0 < B) (hL : 0 < L)
    (hb : ∀ j, target B L j ≤ b j)
    (hs : ∀ j, (2:ℝ)^j * τ ≤ 1 → ∀ h ∈ H j, ∃ i, dist (g i) h ≤ (b j ^ 5)⁻¹)
    (hc : ∀ j, (2:ℝ)^j * τ ≤ 1 → ∀ i, (2:ℝ)^j * τ ≤ w i →
      ∃ h ∈ H j, dist (g i) h ≤ (b j ^ 5)⁻¹) :
    (run k τ b H).length ≤ k ∧ run k τ b H ≠ [] ∧
    (∀ h ∈ run k τ b H, ∃ i, dist (g i) h ≤ (B ^ 5)⁻¹) ∧
    (∀ i, τ ≤ w i → ∃ h ∈ run k τ b H,
      dist (g i) h ≤ 3 * (B ^ 5)⁻¹ * (2 * τ / w i) ^ (5 / L)) := by
  let xs := ordered (pool τ b H)
  let ys := greedy xs
  have hmem (p : Tagged X) : p ∈ xs ↔ p ∈ pool τ b H := by
    simp only [xs, ordered, List.mem_mergeSort]
  have htrue (p : Tagged X) (hp : p ∈ ys) :
      (∃ i, dist (g i) p.1 ≤ p.2) ∧ p.2 ≤ (B ^ 5)⁻¹ := by
    have hin := (hmem p).mp (greedy_subset xs hp)
    obtain ⟨j,hj,h,hh,rfl⟩ := mem_pool.mp hin
    have hbj := (target_ge hB hL j).trans (hb j)
    refine ⟨hs j ((mem_scales hτ).mp hj) h hh, ?_⟩
    exact inv_anti₀ (pow_pos hB _) (pow_le_pow_left₀ hB.le hbj _)
  have hlen : ys.length ≤ k := packing_bound g ys
    (greedy_disjoint (ordered_spec _)) (fun p hp => (htrue p hp).1)
  have hrun : run k τ b H = ys.map Prod.fst := by
    change (if ys.length ≤ k then ys.map Prod.fst else []) = _
    rw [ite_eq_left hlen]
  have hcov (i : Fin k) (hi : τ ≤ w i) : ∃ h ∈ run k τ b H,
      dist (g i) h ≤ 3 * (B ^ 5)⁻¹ * (2 * τ / w i) ^ (5 / L) := by
    have hmax : w i ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
    obtain ⟨j,hj,h1,h2⟩ := locate_scale hτ hi hmax
    obtain ⟨h,hh,hd⟩ := hc j ((mem_scales hτ).mp hj) i h1
    have hp : (h,(b j ^ 5)⁻¹) ∈ xs :=
      (hmem _).mpr (mem_pool.mpr ⟨j,hj,h,hh,rfl⟩)
    have hjpos : 0 < b j := hB.trans_le ((target_ge hB hL j).trans (hb j))
    obtain ⟨q,hq,hq'⟩ := greedy_covers hp (show 0 ≤ (b j ^ 5)⁻¹ by positivity)
    change dist h q.1 ≤ 2 * (b j ^ 5)⁻¹ at hq'
    refine ⟨q.1, ?_, ?_⟩
    · rw [hrun]
      exact List.mem_map.mpr ⟨q,hq,rfl⟩
    · have he := scale_error hB hL hτ (hτ.trans_le hi) h2 (hb j)
      linarith [dist_triangle (g i) h q.1]
  refine ⟨length_run k τ b H, ?_, ?_, hcov⟩
  · intro hempty
    obtain ⟨i,hi⟩ := exists_heavy w τ hsum hk
    obtain ⟨h,hh,_⟩ := hcov i hi
    simp [hempty] at hh
  · rw [hrun]
    intro h hh
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hh
    obtain ⟨⟨i,hi⟩,he⟩ := htrue p hp
    exact ⟨i, hi.trans he⟩

end GMM.Adaptive

#print axioms GMM.Adaptive.length_run
#print axioms GMM.Adaptive.target_dyadic
#print axioms GMM.Adaptive.adaptive_references
end
end PartAdaptive


/-! ## Schedule -/
section PartSchedule










/-!
# Accounting for the adaptive schedule

An initial segment of thresholds `2 ^ j * τ ≤ 1` is arbitrary. The single-scale
pilot bound and failure bound are hypotheses. The lemmas charge all the pilots
and the rounded batches to one geometric sum and union-bound the failures.
-/

noncomputable section
open Finset MeasureTheory
namespace GMM.Schedule

def threshold (τ : ℝ) (j : ℕ) := (2:ℝ)^j * τ
def cost (B τ : ℝ) (k : ℕ) := B^(7000*k) / τ^2
def rate (j : ℕ) := (1/2:ℝ)^j
def batch (B τ : ℝ) (k j : ℕ) : ℕ := ⌈cost B τ k * rate j⌉₊

theorem rate_sum (n : ℕ) : ∑ j ∈ range n, rate j ≤ 2 := by
  have he : ∑ j ∈ range n, rate j = 2 - 2 * rate n := by
    induction n with
    | zero => simp [rate]
    | succ n ih => rw [sum_range_succ, ih]; unfold rate; rw [pow_succ]; ring
  have hn : 0 ≤ rate n := by unfold rate; positivity
  linarith

theorem squares_sum (τ : ℝ) (n : ℕ) (ht : 0 < τ)
    (hlast : ∀ j < n, threshold τ j ≤ 1) :
    ∑ j ∈ range n, (threshold τ j)^2 ≤ 4 / 3 := by
  have he (m : ℕ) :
      3 * (∑ j ∈ range m, (threshold τ j)^2) = (threshold τ m)^2 - τ^2 := by
    induction m with
    | zero => simp [threshold]
    | succ m ih =>
      rw [sum_range_succ, mul_add, ih]
      unfold threshold
      rw [pow_succ (2:ℝ) m]
      ring
  cases n with
  | zero => norm_num
  | succ m =>
    have hm := hlast m (Nat.lt_succ_self _)
    have hm' : 0 ≤ threshold τ m := by unfold threshold; positivity
    have h : (threshold τ m)^2 ≤ 1^2 := pow_le_pow_left₀ hm' hm 2
    have h2 : threshold τ (m+1) = 2 * threshold τ m := by
      unfold threshold
      rw [pow_succ (2:ℝ) m]
      ring
    have hh := he (m+1)
    rw [h2] at hh
    linarith [sq_nonneg τ]

/-- The failure events may be dependent. -/
theorem failure_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (bad : ℕ → Set Ω) (n : ℕ) (b : ℕ → ℝ) (τ B C : ℝ)
    (ht : 0 < τ) (hB : 1 ≤ B) (hscale : 100 * C ≤ B)
    (hlast : ∀ j < n, threshold τ j ≤ 1) (hb : ∀ j < n, B ≤ b j)
    (hbad : ∀ j < n, μ.real (bad j) ≤ rate j / 400 +
      C * (threshold τ j)^2 / (b j)^7) :
    μ.real (⋃ j ∈ range n, bad j) < 3 / 100 := by
  apply lt_of_le_of_lt (measureReal_biUnion_finset_le (μ := μ) (range n) bad)
  have hterm (j : ℕ) (hj : j ∈ range n) :
      μ.real (bad j) ≤ rate j / 400 + (threshold τ j)^2 / 100 := by
    have hj' := mem_range.mp hj
    refine (hbad j hj').trans (add_le_add le_rfl ?_)
    have h1 : 1 ≤ b j := hB.trans (hb j hj')
    have h2 : 100 * C ≤ b j ^ 7 := by
      have h3 : b j ^ 1 ≤ b j ^ 7 := pow_le_pow_right₀ h1 (by decide)
      rw [pow_one] at h3
      exact hscale.trans ((hb j hj').trans h3)
    have hbpos : 0 < b j := by linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (threshold τ j))]
  refine lt_of_le_of_lt (sum_le_sum hterm) ?_
  rw [sum_add_distrib, ← sum_div, ← sum_div]
  linarith [rate_sum n, squares_sum τ n ht hlast]

/-- The logarithm can be absorbed directly at a cost of one factor of x. -/
theorem log_sq {x : ℝ} (hx : 1 ≤ x) : (1 + Real.log x)^2 ≤ 4*x := by
  have hp : 0 < x := by linarith
  have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hp)
  rw [Real.log_sqrt hp.le] at hh
  have h1 : 1 + Real.log x ≤ 2 * Real.sqrt x := by linarith
  have h0 : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
  linarith [pow_le_pow_left₀ h0 h1 2, Real.sq_sqrt hp.le]

theorem rate_eq (j : ℕ) : rate j = 1 / (2:ℝ)^j := by
  unfold rate
  rw [div_pow, one_pow]

theorem batch_le {τ B : ℝ} {j k : ℕ} (ht : 0 < τ) (hB : 1 ≤ B)
    (hj : threshold τ j ≤ 1) :
    (batch B τ k j : ℝ) ≤ 2 * cost B τ k * rate j := by
  have ht1 : τ ≤ 1 := by
    apply le_trans _ hj
    exact le_mul_of_one_le_left ht.le (show 1 ≤ (2:ℝ)^j from one_le_pow₀ (by norm_num))
  have hden : τ^2 * 2^j ≤ 1 := by
    calc
      _ = τ * threshold τ j := by unfold threshold; ring
      _ ≤ 1 * 1 := mul_le_mul ht1 hj (by unfold threshold; positivity) (by norm_num)
      _ = 1 := by ring
  have h₁ : 1 ≤ cost B τ k * rate j := by
    unfold cost
    rw [rate_eq, div_mul_div_comm, mul_one]
    exact (le_div_iff₀ (by positivity)).mpr (by
      rw [one_mul]
      exact hden.trans (one_le_pow₀ hB))
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ cost B τ k * rate j by linarith)
  unfold batch
  linarith

/-- Raising each rounded precision to the fifteenth power uses at most
one factor of 2^j in the pilot estimate. -/
theorem precision_bound {B C L b : ℝ} {k j : ℕ} (hB : 2 ≤ B) (hk : 1 ≤ k)
    (hC : 0 ≤ C) (hscale : 100*C ≤ B) (hL : 15 ≤ L)
    (hb₀ : 0 ≤ b) (hb : b ≤ (2*B) * ((2:ℝ)^j) ^ (1 / L)) :
    4*C*b^15 ≤ B^(7000*k) * (2:ℝ)^j := by
  have h1 : 1 ≤ B := by linarith
  have hp : 0 < B := by linarith
  have h15 : 1 / L * ((15 : ℕ) : ℝ) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < L)]
    norm_num; linarith
  have hr : (((2:ℝ)^j) ^ (1 / L)) ^ (15 : ℕ) ≤ (2:ℝ)^j := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (2:ℝ)^j)]
    exact (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (2:ℝ)^j from one_le_pow₀ (by norm_num)) h15).trans_eq
      (Real.rpow_one _)
  have hf : 4 * C * (2 * B)^15 ≤ B^(7000*k) := by
    have hbb : 2 * B ≤ B^2 := by nlinarith
    calc
      _ ≤ B * (B^2)^15 :=
        mul_le_mul (by linarith : 4*C ≤ B)
          (pow_le_pow_left₀ (by positivity) hbb _) (by positivity) hp.le
      _ = B^31 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by omega)
  calc
    _ ≤ 4 * C * ((2*B) * ((2:ℝ)^j) ^ (1 / L))^15 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb₀ hb _) (by positivity)
    _ = (4 * C * (2*B)^15) * (((2:ℝ)^j) ^ (1 / L))^(15:ℕ) := by
      rw [mul_pow, ← mul_assoc]
    _ ≤ _ := mul_le_mul hf hr (by positivity) (by positivity)

theorem pilot_le {B C L τ b p : ℝ} {k j : ℕ} (hB : 2 ≤ B) (hk : 1 ≤ k)
    (hC : 0 ≤ C) (hscale : 100*C ≤ B) (hL : 15 ≤ L) (ht : 0 < τ)
    (hj : threshold τ j ≤ 1) (hb₀ : B ≤ b)
    (hb : b ≤ (2*B) * ((2:ℝ)^j) ^ (1 / L))
    (hp : p ≤ C * b^14 / threshold τ j * (1 + Real.log (b / threshold τ j))^2) :
    p ≤ cost B τ k * rate j := by
  have hpos : 0 < threshold τ j := by unfold threshold; positivity
  have h1 : 1 ≤ b / threshold τ j := (le_div_iff₀ hpos).mpr (by linarith)
  have h0 : 0 < b := by linarith
  have hh := precision_bound hB hk hC hscale hL h0.le hb
  calc
    _ ≤ C * b^14 / threshold τ j * (1 + Real.log (b / threshold τ j))^2 := hp
    _ ≤ C * b^14 / threshold τ j * (4 * (b / threshold τ j)) :=
      mul_le_mul_of_nonneg_left (log_sq h1) (by positivity)
    _ = 4*C*b^15 / (threshold τ j)^2 := by ring
    _ ≤ B^(7000*k) * (2:ℝ)^j / (threshold τ j)^2 :=
      div_le_div_of_nonneg_right hh (by positivity)
    _ = _ := by
      unfold cost threshold
      rw [rate_eq]
      field_simp

/-- Rounded main batches plus pilots, under the explicit per-scale bound. -/
theorem samples {B C L τ : ℝ} {k n : ℕ} (b : ℕ → ℝ) (p : ℕ → ℕ)
    (hB : 6 ≤ B) (hk : 1 ≤ k) (hC : 0 ≤ C) (hscale : 100*C ≤ B)
    (hL : 15 ≤ L) (ht : 0 < τ)
    (hlast : ∀ j < n, threshold τ j ≤ 1)
    (hlo : ∀ j < n, B ≤ b j)
    (hhi : ∀ j < n, b j ≤ (2*B) * ((2:ℝ)^j) ^ (1 / L))
    (hp : ∀ j < n, (p j : ℝ) ≤ C * b j^14 / threshold τ j *
      (1 + Real.log (b j / threshold τ j))^2) :
    (∑ j ∈ range n, ((batch B τ k j : ℝ) + p j)) ≤ B^(7001*k) / τ^2 := by
  have hpos : 0 < B := by linarith
  have hc : 0 < cost B τ k := by unfold cost; positivity
  have hterm (j : ℕ) (hj : j ∈ range n) :
      (batch B τ k j : ℝ) + p j ≤ 3 * cost B τ k * rate j := by
    have hj' := mem_range.mp hj
    have ht1 := hlast j hj'
    have h1 := batch_le (k := k) ht (by linarith : 1 ≤ B) ht1
    have h2 := pilot_le (by linarith : 2 ≤ B) hk hC hscale hL ht ht1
      (hlo j hj') (hhi j hj') (hp j hj')
    linarith
  calc
    _ ≤ ∑ j ∈ range n, 3 * cost B τ k * rate j := sum_le_sum hterm
    _ = 3 * cost B τ k * ∑ j ∈ range n, rate j := (Finset.mul_sum _ _ _).symm
    _ ≤ 3 * cost B τ k * 2 := mul_le_mul_of_nonneg_left (rate_sum n) (by positivity)
    _ ≤ B^k * cost B τ k := by
      have hbk : B^1 ≤ B^k := pow_le_pow_right₀ (by linarith) hk
      rw [pow_one] at hbk
      linarith [mul_le_mul_of_nonneg_right (hB.trans hbk) hc.le]
    _ = _ := by
      unfold cost
      rw [← mul_div_assoc, ← pow_add, show k + 7000*k = 7001*k by omega]

end GMM.Schedule

#print axioms GMM.Schedule.failure_union
#print axioms GMM.Schedule.samples

end


/-!
# Sufficiency of a geometric batch

The factor 2^j in the sample allowance pays for the j-dependent logarithm
and the precision to power 6120 k. Assigning one quarter of the exponent to
the logarithm leaves more than enough slack under L ≥ 10000 k.
-/

noncomputable section
namespace GMM.Schedule

theorem prefactor {B C d a : ℝ}
    (hB : 404 ≤ B) (hC : C ≤ B) (hC0 : 0 ≤ C)
    (hd : d ≤ B) (hd0 : 0 ≤ d) (ha : 1 ≤ a) :
    C * (d^2 + Real.log (400*a)) ≤ B^4 * a^(1/4:ℝ) := by
  have hp : 0 < a := by linarith
  have hb : 0 < B := by linarith
  have hy : 1 ≤ a^(1/4:ℝ) := Real.one_le_rpow ha (by norm_num)
  have hl : Real.log (400*a) ≤ 404 * a^(1/4:ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < a^(1/4:ℝ) by positivity)
    rw [Real.log_rpow hp] at h
    rw [Real.log_mul (by norm_num : (400:ℝ) ≠ 0) hp.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 400)]
  have ht : d^2 + Real.log (400*a) ≤ B^3 * a^(1/4:ℝ) := by
    have h1 : d^2 ≤ B^2 * a^(1/4:ℝ) :=
      (pow_le_pow_left₀ hd0 hd _).trans (le_mul_of_one_le_right (sq_nonneg B) hy)
    have h2 : Real.log (400*a) ≤ B * a^(1/4:ℝ) :=
      hl.trans (mul_le_mul_of_nonneg_right hB (by positivity))
    have h3 : B^2 + B ≤ B^3 := by
      nlinarith [mul_nonneg (sq_nonneg B) (show 0 ≤ B - 2 by linarith)]
    exact (add_le_add h1 h2).trans (by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right h3 (by positivity))
  calc
    _ ≤ C * (B^3 * a^(1/4:ℝ)) := mul_le_mul_of_nonneg_left ht hC0
    _ ≤ B * (B^3 * a^(1/4:ℝ)) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by ring

theorem exponent_slack {L a : ℝ} {k : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k)
    (hL : 10000 * (k:ℝ) ≤ L) :
    a^(1/4:ℝ) * (a ^ (1/L))^(6120*k) ≤ a := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < L := by linarith
  have ha' : 0 < a := by linarith
  have hs : 1/4 + (1 / L) * ((6120*k : ℕ) : ℝ) ≤ 1 := by
    have hs' : (1 / L) * ((6120*k : ℕ) : ℝ) ≤ 3 / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]
      push_cast
      linarith
    linarith
  rw [← Real.rpow_mul_natCast ha'.le, ← Real.rpow_add ha']
  exact (Real.rpow_le_rpow_of_exponent_le ha hs).trans_eq (Real.rpow_one a)

theorem base_slack {B : ℝ} {k : ℕ} (hB : 404 ≤ B) (hk : 1 ≤ k) :
    B^4 * (2*B)^(6120*k) ≤ B^(7000*k) := by
  have hh : 1 ≤ B := by linarith
  have hp : 0 < B := by linarith
  have h₁ : (2:ℝ)^(6120*k) ≤ B^(765*k) := by
    rw [show 6120*k = 8*(765*k) by omega, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num; linarith) _
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ B^(6120*k)))
    (by positivity : 0 ≤ B^4)).trans ?_
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_right₀ hh (by omega)

/-- The explicit single-scale sample requirement is met for every index.
The logarithm log(400 · 2^j) is log(1 / ξ_j) in the paper's schedule. -/
theorem batch_sufficient {B C d τ b L : ℝ} {k j : ℕ}
    (hB : 404 ≤ B) (hk : 1 ≤ k) (hL : 10000 * (k:ℝ) ≤ L)
    (hC : C ≤ B) (hC0 : 0 ≤ C) (hd : d ≤ B) (hd0 : 0 ≤ d)
    (ht : 0 < τ) (hb0 : 0 ≤ b) (hb : b ≤ (2*B) * ((2:ℝ)^j)^(1/L)) :
    C * (d^2 + Real.log (400 * (2:ℝ)^j)) * b^(6120*k) / (threshold τ j)^2
      ≤ (batch B τ k j : ℝ) := by
  let a := (2:ℝ)^j
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  have hp : 0 < B := by linarith
  have ha' : 0 < a := by linarith
  have h₁ := prefactor hB hC hC0 hd hd0 ha
  have h₂ := pow_le_pow_left₀ hb0 hb (6120*k)
  have hh : C * (d^2 + Real.log (400*a)) * b^(6120*k) ≤ B^(7000*k) * a := by
    calc
      _ ≤ (B^4 * a^(1/4:ℝ)) * ((2*B) * a^(1/L))^(6120*k) :=
        mul_le_mul h₁ h₂ (by positivity) (by positivity)
      _ = (B^4 * (2*B)^(6120*k)) * (a^(1/4:ℝ) * (a^(1/L))^(6120*k)) := by
        rw [mul_pow, mul_mul_mul_comm]
      _ ≤ _ := mul_le_mul (base_slack hB hk) (exponent_slack ha hk hL)
        (by positivity) (by positivity)
  calc
    _ ≤ B^(7000*k) * a / (threshold τ j)^2 :=
      div_le_div_of_nonneg_right hh (sq_nonneg _)
    _ = cost B τ k * rate j := by
      unfold cost threshold
      dsimp [a]
      rw [rate_eq]
      field_simp
    _ ≤ _ := Nat.le_ceil _

end GMM.Schedule
#print axioms GMM.Schedule.batch_sufficient

end


/-!
# Adaptive references as a reduction to one-threshold calls

The input to this theorem includes the list-valued random outputs of the
single-scale algorithm. The statistical guarantee is used only if the batch
is sufficiently large. The pilot count bound is deterministic. This module
does not construct the single-scale oracle or give an operation bound.
-/
open Finset MeasureTheory GMM.Schedule
noncomputable section
namespace GMM.Adaptive

variable {X Ω : Type*} [PseudoMetricSpace X] [MeasurableSpace Ω] {k : ℕ}

def precision (B L : ℝ) (j : ℕ) := dyadic (target B L j)

def SingleOK (g : Fin k → X) (w : Fin k → ℝ) (τ B L : ℝ) (j : ℕ)
    (ys : List X) : Prop :=
  (∀ h ∈ ys, ∃ i, dist (g i) h ≤ (precision B L j ^ 5)⁻¹) ∧
  (∀ i, threshold τ j ≤ w i → ∃ h ∈ ys, dist (g i) h ≤ (precision B L j ^ 5)⁻¹)

def AdaptiveOK (g : Fin k → X) (w : Fin k → ℝ) (τ B L : ℝ)
    (ys : List X) : Prop :=
  ys ≠ [] ∧
  (∀ h ∈ ys, ∃ i, dist (g i) h ≤ (B ^ 5)⁻¹) ∧
  (∀ i, τ ≤ w i → ∃ h ∈ ys, dist (g i) h ≤ 3 * (B ^ 5)⁻¹ * (2 * τ / w i) ^ (5 / L))

/-- Select a witness reference for each component for use in the approximation
argument. Light components may be assigned the first available reference. -/
theorem AdaptiveOK.select {g : Fin k → X} {w : Fin k → ℝ} {τ B L : ℝ}
    {ys : List X} (h : AdaptiveOK g w τ B L ys) :
    ∃ r : Fin k → X, (∀ i, r i ∈ ys) ∧
      ∀ i, τ ≤ w i → dist (g i) (r i) ≤ 3 * (B ^ 5)⁻¹ * (2 * τ / w i) ^ (5 / L) := by
  have hn : ∃ x, x ∈ ys := by
    have he := h.1
    cases ys with
    | nil => exact False.elim (he rfl)
    | cons x xs => exact ⟨x,List.mem_cons_self⟩
  obtain ⟨x,hx⟩ := hn
  have hp (i : Fin k) : ∃ y ∈ ys, τ ≤ w i →
      dist (g i) y ≤ 3 * (B ^ 5)⁻¹ * (2 * τ / w i) ^ (5 / L) := by
    by_cases hi : τ ≤ w i
    · obtain ⟨y,hy,hd⟩ := h.2.2 i hi
      exact ⟨y,hy,fun _ => hd⟩
    · exact ⟨x,hx,fun hc => False.elim (hi hc)⟩
  let r := fun i => Classical.choose (hp i)
  exact ⟨r,fun i => (Classical.choose_spec (hp i)).1,
    fun i => (Classical.choose_spec (hp i)).2⟩

/-- The successful event is itself measurable, with no measurability premise
on the list-valued output. The single-scale failure bound uses outer measure.
The sample count and list size hold even outside the successful event. -/
theorem reduction (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Fin k → X) (w : Fin k → ℝ) (τ B L C d : ℝ)
    (H : Ω → ℕ → List X) (pilots : Ω → ℕ → ℕ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (ht : 0 < τ) (hkt : (k:ℝ) * τ ≤ 1) (hk : 1 ≤ k)
    (hL : 10000 * (k:ℝ) ≤ L) (hB : 404 ≤ B)
    (hC : 0 ≤ C) (hscale : 100*C ≤ B) (hd : 0 ≤ d) (hdB : d ≤ B)
    (hone : ∀ j < scales τ,
      C * (d^2 + Real.log (400 * (2:ℝ)^j)) * precision B L j^(6120*k) /
          (threshold τ j)^2 ≤ (batch B τ k j : ℝ) →
      μ.real {ω | ¬ SingleOK g w τ B L j (H ω j)} ≤
        rate j / 400 + C * (threshold τ j)^2 / (precision B L j)^7)
    (hp : ∀ ω, ∀ j < scales τ, (pilots ω j : ℝ) ≤ C * precision B L j^14 /
      threshold τ j * (1 + Real.log (precision B L j / threshold τ j))^2) :
    (∀ ω, (run k τ (precision B L) (H ω)).length ≤ k) ∧
    (∀ ω, (∑ j ∈ range (scales τ), ((batch B τ k j : ℝ) + pilots ω j))
      ≤ B^(7001*k) / τ^2) ∧
    ∃ E : Set Ω, MeasurableSet E ∧ 97/100 ≤ μ.real E ∧
      ∀ ω ∈ E, AdaptiveOK g w τ B L (run k τ (precision B L) (H ω)) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hL0 : 0 < L := by linarith
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have htgt (j : ℕ) : target B L j ≤ precision B L j :=
    (target_dyadic hB1 hL0 j).1
  have hlo (j : ℕ) : B ≤ precision B L j := (target_ge hB0 hL0 j).trans (htgt j)
  have hhi (j : ℕ) : precision B L j ≤ (2*B) * ((2:ℝ)^j) ^ (1 / L) := by
    rw [mul_assoc]
    exact (target_dyadic hB1 hL0 j).2.le
  have hlast (j : ℕ) (hj : j < scales τ) : threshold τ j ≤ 1 := (mem_scales ht).mp hj
  refine ⟨fun ω => length_run _ _ _ _, ?_, ?_⟩
  · intro ω
    exact samples (precision B L) (pilots ω) (by linarith) hk hC hscale (by linarith)
      ht hlast (fun j _ => hlo j) (fun j _ => hhi j) (hp ω)
  · let bad (j : ℕ) := {ω | ¬ SingleOK g w τ B L j (H ω j)}
    let F := ⋃ j ∈ range (scales τ), bad j
    have hfail : μ.real F < 3 / 100 := by
      apply failure_union μ bad (scales τ) (precision B L) τ B C ht hB1 hscale
        hlast (fun j _ => hlo j)
      intro j hj
      exact hone j hj (batch_sufficient hB hk hL (by linarith) hC hdB hd ht
        (hB0.le.trans (hlo j)) (hhi j))
    refine ⟨(toMeasurable μ F)ᶜ, (measurableSet_toMeasurable μ F).compl, ?_, ?_⟩
    · rw [measureReal_compl (measurableSet_toMeasurable μ F)]
      have heq : μ.real (toMeasurable μ F) = μ.real F := by
        change (μ (toMeasurable μ F)).toReal = (μ F).toReal
        rw [measure_toMeasurable]
      have hu : μ.real Set.univ = 1 := by
        change (μ Set.univ).toReal = 1
        simp
      rw [heq, hu]
      linarith
    · intro ω hω
      have hok (j : ℕ) (hj : (2:ℝ)^j * τ ≤ 1) : SingleOK g w τ B L j (H ω j) := by
        by_contra h
        have hF : ω ∈ F := Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr
          ⟨mem_range.mpr ((mem_scales ht).mpr hj), h⟩⟩
        exact hω (subset_toMeasurable μ F hF)
      exact (adaptive_references g w τ B L (precision B L) (H ω) hw hsum ht hkt
        hB0 hL0 htgt (fun j hj => (hok j hj).1) (fun j hj => (hok j hj).2)).2

end GMM.Adaptive
#print axioms GMM.Adaptive.reduction

end
end PartSchedule


/-! ## Fit -/
section PartFit








/-!
# Selecting a bounded number of tests for the TV fit

A test basis is stored by *columns*. The dual tests are the rows of its inverse.
The data enter only through the functions `empirical` and `labels`. All statements
are deterministic. The two empirical process bounds are explicit hypotheses.
-/
noncomputable section
open Matrix MeasureTheory Finset
open scoped BigOperators

namespace GMM.Fit

abbrev V (r : ℕ) := Fin r → ℝ
abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℝ

variable {r n : ℕ}

def sgn (x : ℝ) : ℝ := if x < 0 then -1 else 1

@[simp] theorem abs_sgn (x : ℝ) : |sgn x| = 1 := by
  unfold sgn
  split <;> simp

@[simp] theorem mul_sgn (x : ℝ) : x * sgn x = |x| := by
  unfold sgn
  split
  · rename_i h
    simp [abs_of_neg h]
  · rename_i h
    simp [abs_of_nonneg (le_of_not_gt h)]

def empirical (z : Fin n → V r) (u : V r) : V r :=
  fun j => (∑ t, z t j * sgn (u ⬝ᵥ z t)) / n

def labels (z : Fin n → V r) (u : V r) : ℝ :=
  (∑ t, sgn (u ⬝ᵥ z t)) / n

theorem empirical_dot (z : Fin n → V r) (a u : V r) :
    a ⬝ᵥ empirical z u = (∑ t, (a ⬝ᵥ z t) * sgn (u ⬝ᵥ z t)) / n := by
  simp only [dotProduct, empirical, div_eq_mul_inv, Finset.mul_sum,
    ← mul_assoc, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem empirical_max (z : Fin n → V r) (a u : V r) :
    |a ⬝ᵥ empirical z u| ≤ a ⬝ᵥ empirical z a := by
  rw [empirical_dot, empirical_dot, abs_div, (show |(n : ℝ)| = n from abs_of_nonneg (Nat.cast_nonneg n))]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_mul])

theorem empirical_bounded {z : Fin n → V r} {R : ℝ} (hn : 0 < n)
    (hR : ∀ t j, |z t j| ≤ R) (u : V r) (j : Fin r) :
    |empirical z u j| ≤ R := by
  rw [empirical, abs_div, (show |(n : ℝ)| = n from abs_of_nonneg (Nat.cast_nonneg n)),
    div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _t : Fin n, R := Finset.sum_le_sum fun t _ => by simpa [abs_mul] using hR t j
    _ = R * n := by simp [mul_comm]

structure BasisData (r : ℕ) where
  B : Mat r
  y : V r

namespace BasisData

def start (r : ℕ) (η : ℝ) : BasisData r := ⟨diagonal (fun _ => η), 0⟩

def dual (S : BasisData r) (i : Fin r) : V r := S.B⁻¹ i

def column (S : BasisData r) (i : Fin r) : V r := fun j => S.B j i

def Valid (S : BasisData r) (w : V r → V r) (y : V r → ℝ) (η : ℝ) : Prop :=
  ∀ i, (S.column i = Pi.single i η ∧ S.y i = 0) ∨
       (∃ u, S.column i = w u ∧ S.y i = y u)

def Done (S : BasisData r) (w : V r → V r) : Prop :=
  ∀ i, S.dual i ⬝ᵥ w (S.dual i) ≤ 2

def pivot (S : BasisData r) (w : V r → V r) (y : V r → ℝ) (i : Fin r) :
    BasisData r := ⟨S.B.updateCol i (w (S.dual i)), Function.update S.y i (y (S.dual i))⟩

def violations (S : BasisData r) (w : V r → V r) : Finset (Fin r) :=
  Finset.univ.filter (fun i => 2 < S.dual i ⬝ᵥ w (S.dual i))

/-- If a scan finds a violating index, replace the first such test and rescan. -/
def run (w : V r → V r) (y : V r → ℝ) : ℕ → BasisData r → BasisData r
  | 0, S => S
  | fuel + 1, S =>
    if h : (S.violations w).Nonempty
    then run w y fuel (S.pivot w y ((S.violations w).min' h))
    else S

variable {S : BasisData r} {w : V r → V r} {y : V r → ℝ} {η R : ℝ}

theorem start_valid : (start r η).Valid w y η := by
  intro i
  left
  refine ⟨?_, rfl⟩
  funext j
  by_cases h : j = i
  · subst j
    simp [column, start]
  · simp [column, start, h]

theorem pivot_valid (hv : S.Valid w y η) (i : Fin r) :
    (S.pivot w y i).Valid w y η := by
  intro j
  by_cases h : j = i
  · subst j
    right
    exact ⟨S.dual i, by funext l; simp [pivot, column, Matrix.updateCol_self], by simp [pivot]⟩
  · have hc : (S.pivot w y i).column j = S.column j := by
      funext l
      change S.B.updateCol i (w (S.dual i)) l j = S.B l j
      exact Matrix.updateCol_ne h
    have hy : (S.pivot w y i).y j = S.y j := by
      change Function.update S.y i (y (S.dual i)) j = S.y j
      exact Function.update_of_ne h _ _
    rw [hc, hy]
    exact hv j

/-- Cramer's rule gives the multiplicative change in the determinant. -/
theorem det_pivot (hd : S.B.det ≠ 0) (i : Fin r) :
    (S.pivot w y i).B.det = S.B.det * (S.dual i ⬝ᵥ w (S.dual i)) := by
  change (S.B.updateCol i (w (S.dual i))).det = _
  rw [← Matrix.cramer_apply, ← Matrix.det_smul_inv_mulVec_eq_cramer
    S.B _ (isUnit_iff_ne_zero.mpr hd)]; rfl

theorem pivot_growth (hd : S.B.det ≠ 0) {i : Fin r} (hi : 2 < S.dual i ⬝ᵥ w (S.dual i)) :
    2 * |S.B.det| < |(S.pivot w y i).B.det| := by
  rw [det_pivot hd, abs_mul, mul_comm 2, abs_of_pos (lt_trans (by norm_num : (0 : ℝ) < 2) hi)]
  exact mul_lt_mul_of_pos_left hi (abs_pos.mpr hd)

/-- Coordinate bounds suffice for a slightly looser cap with the same order of
scans when r ≤ R². This avoids assuming Hadamard's bound. -/
theorem det_bound (hv : S.Valid w y η) (hη : 0 < η) (hR : η ≤ R)
    (hw : ∀ u j, |w u j| ≤ R) :
    |S.B.det| ≤ r.factorial * R ^ r := by
  have hx : ∀ i j, |S.B i j| ≤ R := by
    intro i j
    change |S.column j i| ≤ R
    rcases hv j with ⟨h, _⟩ | ⟨u,h,_⟩
    · rw [h]
      by_cases h' : i = j
      · subst i
        simpa [abs_of_pos hη] using hR
      · simpa [h'] using (hη.le.trans hR)
    · rw [h]
      exact hw u i
  simpa [nsmul_eq_mul, AbsoluteValue.abs_apply] using
    (Matrix.det_le (A := S.B) (abv := AbsoluteValue.abs) (x := R) hx)

/-- If the supplied fuel suffices, the selected rows are valid, invertible,
and the terminating inequalities hold for the actual empirical dual tests. -/
theorem run_correct {fuel : ℕ} (hv : S.Valid w y η) (hη : 0 < η) (hR : η ≤ R)
    (hw : ∀ u j, |w u j| ≤ R) (hd : S.B.det ≠ 0)
    (hf : r.factorial * R ^ r < 2 ^ fuel * |S.B.det|) :
    (run w y fuel S).Valid w y η ∧ (run w y fuel S).B.det ≠ 0 ∧
      (run w y fuel S).Done w := by
  induction fuel generalizing S with
  | zero =>
    rw [pow_zero, one_mul] at hf
    exact False.elim ((not_lt.mpr (det_bound hv hη hR hw)) hf)
  | succ n ih =>
    rw [run]
    split
    · rename_i hex
      let i := (S.violations w).min' hex
      have hi : 2 < S.dual i ⬝ᵥ w (S.dual i) :=
        (Finset.mem_filter.mp (Finset.min'_mem (S.violations w) hex)).2
      have hg := pivot_growth (y := y) (i := i) hd hi
      refine ih (pivot_valid hv i) ?_ ?_
      · exact abs_pos.mp ((by positivity : (0 : ℝ) ≤ 2 * |S.B.det|).trans_lt hg)
      · rw [pow_succ, mul_assoc] at hf
        exact hf.trans (mul_lt_mul_of_pos_left hg (by positivity))
    · rename_i h
      refine ⟨hv, hd, fun i => le_of_not_gt (fun hi => h ⟨i, ?_⟩)⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩

def select (z : Fin n → V r) (y : V r → ℝ) (η : ℝ) (fuel : ℕ) : BasisData r :=
  run (empirical z) y fuel (start r η)

theorem select_correct {fuel : ℕ} {z : Fin n → V r}
    (hη : 0 < η) (hR : η ≤ R) (hn : 0 < n) (hz : ∀ t j, |z t j| ≤ R)
    (hf : r.factorial * R ^ r < 2 ^ fuel * η ^ r) :
    (select z y η fuel).Valid (empirical z) y η ∧
    (select z y η fuel).B.det ≠ 0 ∧ (select z y η fuel).Done (empirical z) := by
  have hd : (start r η).B.det = η ^ r := by simp [start]
  refine run_correct (S := start r η) (fuel := fuel) start_valid hη hR
    (empirical_bounded hn hz) ?_ ?_
  · rw [hd]
    positivity
  · rw [hd, abs_of_pos (pow_pos hη _)]
    exact hf

theorem exists_fuel (r : ℕ) (hη : 0 < η) (R : ℝ) :
    ∃ fuel : ℕ, r.factorial * R ^ r < 2 ^ fuel * η ^ r := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((r.factorial : ℝ) * R ^ r / η ^ r)
    (by norm_num : (1 : ℝ) < 2)
  exact ⟨m,(div_lt_iff₀ (pow_pos hη _)).mp hm⟩

/-- If r ≤ R², a·r pivots suffice as soon as 2^a > R³ / η. -/
theorem scan_cap {a : ℕ} (hr : 0 < r) (hR : 0 ≤ R)
    (hdim : (r : ℝ) ≤ R ^ 2) (ha : R ^ 3 < 2 ^ a * η) :
    r.factorial * R ^ r < 2 ^ (a * r) * η ^ r := by
  have hfac : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by
    exact_mod_cast Nat.factorial_le_pow r
  have hbase : (r : ℝ) * R < 2 ^ a * η := by
    calc
      _ ≤ R ^ 2 * R := mul_le_mul_of_nonneg_right hdim hR
      _ = R ^ 3 := by rw [pow_succ R 2]
      _ < _ := ha
  calc
    _ ≤ (r : ℝ) ^ r * R ^ r := mul_le_mul_of_nonneg_right hfac (pow_nonneg hR _)
    _ = ((r : ℝ) * R) ^ r := (mul_pow _ _ _).symm
    _ < ((2 : ℝ) ^ a * η) ^ r := pow_lt_pow_left₀ hbase (by positivity) hr.ne'
    _ = _ := by rw [mul_pow, pow_mul]

theorem expand (hd : S.B.det ≠ 0) (a u : V r) :
    a ⬝ᵥ u = ∑ i, (a ⬝ᵥ S.column i) * (S.dual i ⬝ᵥ u) := by
  have he : S.B *ᵥ (S.B⁻¹ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, S.B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]
  calc
    _ = a ⬝ᵥ (S.B *ᵥ (S.B⁻¹ *ᵥ u)) := by rw [he]
    _ = _ := by rw [Matrix.dotProduct_mulVec]; rfl

theorem expansion_bound {z : Fin n → V r} (hd : S.B.det ≠ 0) (hs : S.Done (empirical z))
    {a : V r} {d : ℝ} (ha : ∀ i, |a ⬝ᵥ S.column i| ≤ d) :
    a ⬝ᵥ empirical z a ≤ 2 * (r : ℝ) * d := by
  rw [expand hd]
  refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  calc
    _ ≤ ∑ _i : Fin r, d * 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (ha i) ((empirical_max z (S.dual i) a).trans (hs i))
        (abs_nonneg _) ((abs_nonneg _).trans (ha i))
    _ = 2 * (r : ℝ) * d := by simp [mul_comm, mul_left_comm]

end BasisData

/-! ## The deterministic TV fit -/

variable {X : Type*} [MeasurableSpace X]

def score (Z : X → V r) (A : V r) (x : X) : ℝ := A ⬝ᵥ Z x

/-- Densities here are with respect to the common measure b. -/
def tv (b : Measure X) (p q : X → ℝ) : ℝ := (∫ x, |p x - q x| ∂b) / 2

variable {b : Measure X} {p q t : X → ℝ} {Z : X → V r}
    {η : ℝ} {A A' : V r} {z : Fin n → V r} {y : V r → ℝ}
    {S : BasisData r}

theorem tv_triangle (hp : Integrable p b) (hq : Integrable q b) (ht : Integrable t b) :
    tv b p t ≤ tv b p q + tv b q t := by
  have h₁ : Integrable (fun x => |p x - q x|) b := (hp.sub hq).abs
  have h₂ : Integrable (fun x => |q x - t x|) b := (hq.sub ht).abs
  have h₃ : Integrable (fun x => |p x - t x|) b := (hp.sub ht).abs
  unfold tv
  rw [← add_div, ← integral_add h₁ h₂]
  refine div_le_div_of_nonneg_right (integral_mono h₃ (h₁.add h₂) ?_) (by norm_num)
  intro x
  change |p x - t x| ≤ |p x - q x| + |q x - t x|
  simpa only [sub_add_sub_cancel] using abs_add_le (p x - q x) (q x - t x)

/-- Integration against a sign test changes by at most twice TV. -/
theorem test_tv (hp : Integrable p b) (hq : Integrable q b)
    {s : X → ℝ} (hs : Measurable s) (hu : ∀ x, |s x| = 1) :
    |(∫ x, p x * s x ∂b) - (∫ x, q x * s x ∂b)| ≤ 2 * tv b p q := by
  have hbs : ∀ᵐ x ∂b, ‖s x‖ ≤ (1 : ℝ) := Filter.Eventually.of_forall fun x => by
    simp [Real.norm_eq_abs, hu]
  rw [← integral_sub (hp.mul_bdd hs.aestronglyMeasurable hbs)
                    (hq.mul_bdd hs.aestronglyMeasurable hbs)]
  refine abs_integral_le_integral_abs.trans ?_
  simp only [← sub_mul, abs_mul, hu, mul_one, tv]
  linarith

theorem measurable_test (hZ : ∀ a, Measurable (score Z a)) (u : V r) :
    Measurable (fun x => sgn (score Z u x)) := by
  unfold sgn
  exact Measurable.ite (measurableSet_lt (hZ u) measurable_const) measurable_const measurable_const

/-- A scalar formulation of both uniform approximation events (1).
The first is the dual characterization of the Euclidean error bound. -/
structure Concentrated (b : Measure X) (p : X → ℝ) (Z : X → V r)
    (w : V r → V r) (y : V r → ℝ) (η : ℝ) : Prop where
  feature : ∀ a : V r, a ⬝ᵥ a ≤ 1 → ∀ u,
    |a ⬝ᵥ w u - ∫ x, score Z a x * sgn (score Z u x) ∂b| ≤ η
  target : ∀ u, |y u - ∫ x, p x * sgn (score Z u x) ∂b| ≤ η

theorem coord_le_one (hA : A ⬝ᵥ A ≤ 1) (i : Fin r) : |A i| ≤ 1 := by
  have h : A i * A i ≤ A ⬝ᵥ A :=
    Finset.single_le_sum (f := fun j => A j * A j) (fun _ _ => mul_self_nonneg _) (mem_univ i)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (A i + 1), sq_nonneg (A i - 1)]

/-- All the selected rows, including any unmodified initial rows, are feasible
at tolerance 4η for the comparison point. -/
theorem comparator_residual (hp : Integrable p b) (hZ : ∀ a, Measurable (score Z a))
    (hInt : Integrable (score Z A) b) (hA : A ⬝ᵥ A ≤ 1) (hη : 0 ≤ η)
    (hc : Concentrated b p Z (empirical z) y η) (hv : S.Valid (empirical z) y η)
    (htv : tv b p (score Z A) ≤ η) (i : Fin r) :
    |A ⬝ᵥ S.column i - S.y i| ≤ 4 * η := by
  rcases hv i with ⟨hcol, hy⟩ | ⟨u,hcol,hy⟩
  · rw [hcol, hy, sub_zero, dotProduct_single, abs_mul, abs_of_nonneg hη]
    nlinarith [coord_le_one hA i]
  · rw [hcol, hy]
    have h := test_tv hp hInt (measurable_test hZ u) (fun x => abs_sgn _)
    have hx := hc.feature A hA u
    have hy' := hc.target u
    rw [abs_le] at h hx hy' ⊢
    constructor <;> linarith

/-- No optimization or probability assumptions are used in this identity. -/
theorem l1_difference (hZ : ∀ a, Measurable (score Z a))
    (hInt : Integrable (score Z A) b) (hInt' : Integrable (score Z A') b) :
    2 * tv b (score Z A) (score Z A') =
      (∫ x, score Z A x * sgn (score Z (A - A') x) ∂b) -
      (∫ x, score Z A' x * sgn (score Z (A - A') x) ∂b) := by
  have hbs : ∀ᵐ x ∂b, ‖sgn (score Z (A - A') x)‖ ≤ (1 : ℝ) :=
    Filter.Eventually.of_forall fun x => by simp [Real.norm_eq_abs]
  have hms : AEStronglyMeasurable (fun x => sgn (score Z (A - A') x)) b :=
    (measurable_test hZ (A - A')).aestronglyMeasurable
  rw [← integral_sub (hInt.mul_bdd hms hbs) (hInt'.mul_bdd hms hbs)]
  simp only [← sub_mul, score, sub_dotProduct, mul_sgn, tv]
  linarith

/-- Inequality (2) with an arbitrary uniform upper bound d on the residual differences. -/
theorem pairwise_tv (hZ : ∀ a, Measurable (score Z a))
    (hInt : Integrable (score Z A) b) (hInt' : Integrable (score Z A') b)
    (hA : A ⬝ᵥ A ≤ 1) (hA' : A' ⬝ᵥ A' ≤ 1)
    (hc : Concentrated b p Z (empirical z) y η)
    (hd : S.B.det ≠ 0) (hs : S.Done (empirical z))
    {d : ℝ} (hres : ∀ i, |(A - A') ⬝ᵥ S.column i| ≤ d) :
    tv b (score Z A) (score Z A') ≤ η + r * d := by
  have h1 := hc.feature A hA (A - A')
  have h2 := hc.feature A' hA' (A - A')
  have h3 := BasisData.expansion_bound hd hs hres
  have h4 := l1_difference hZ hInt hInt'
  rw [sub_dotProduct] at h3
  rw [abs_le] at h1 h2
  linarith

/-- Deterministic part of the fitting lemma. Once the empirical event holds,
fitting the selected rows within η of the comparator's feasible tolerance
gives the claimed error. -/
theorem fit_tv (hr : 1 ≤ r) (hη : 0 < η)
    (hp : Integrable p b) (hZ : ∀ a, Measurable (score Z a))
    (hInt : Integrable (score Z A) b) (hInt' : Integrable (score Z A') b)
    (hA : A ⬝ᵥ A ≤ 1) (hA' : A' ⬝ᵥ A' ≤ 1)
    (hc : Concentrated b p Z (empirical z) y η)
    (htv : tv b p (score Z A) ≤ η)
    (hv : S.Valid (empirical z) y η) (hd : S.B.det ≠ 0)
    (hs : S.Done (empirical z))
    (hfit : ∀ i, |A' ⬝ᵥ S.column i - S.y i| ≤ 5 * η) :
    tv b p (score Z A') ≤ 12 * (r : ℝ) * η := by
  have he : ∀ i, |(A - A') ⬝ᵥ S.column i| ≤ 9 * η := by
    intro i
    have hx := comparator_residual hp hZ hInt hA hη.le hc hv htv i
    have hy := hfit i
    rw [sub_dotProduct]
    rw [abs_le] at hx hy ⊢
    constructor <;> linarith
  have hpair := pairwise_tv hZ hInt hInt' hA hA' hc hd hs he
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have htri := tv_triangle hp hInt hInt'
  nlinarith [mul_le_mul_of_nonneg_right hr' hη.le]

/-- The fitting implication on two fixed samples z and z'. The optimization
hypothesis says that any common residual bound for A can be increased by η
and applied to A'. No constraints on unobserved sign tests are imposed on A'. -/
theorem fit_from_samples {a m : ℕ} {z' : Fin m → V r} {R : ℝ}
    (hr : 1 ≤ r) (hη : 0 < η) (hR : η ≤ R)
    (hdim : (r : ℝ) ≤ R ^ 2) (ha : R ^ 3 < 2 ^ a * η)
    (hn : 0 < n) (hz : ∀ t j, |z t j| ≤ R)
    (hp : Integrable p b) (hZ : ∀ u, Measurable (score Z u))
    (hInt : Integrable (score Z A) b) (hInt' : Integrable (score Z A') b)
    (hA : A ⬝ᵥ A ≤ 1) (hA' : A' ⬝ᵥ A' ≤ 1)
    (hc : Concentrated b p Z (empirical z) (labels z') η)
    (htv : tv b p (score Z A) ≤ η)
    (hopt :
      let T := BasisData.select z (labels z') η (a * r)
      ∀ d : ℝ, (∀ i, |A ⬝ᵥ T.column i - T.y i| ≤ d) →
              ∀ i, |A' ⬝ᵥ T.column i - T.y i| ≤ d + η) :
    tv b p (score Z A') ≤ 12 * (r : ℝ) * η := by
  have hcap := BasisData.scan_cap hr (hη.le.trans hR) hdim ha
  obtain ⟨hv, hd, hs⟩ :=
    BasisData.select_correct (y := labels z') hη hR hn hz hcap
  refine fit_tv hr hη hp hZ hInt hInt' hA hA' hc htv hv hd hs ?_
  intro i
  have hres := comparator_residual hp hZ hInt hA hη.le hc hv htv
  exact (hopt (4 * η) hres i).trans (by linarith)

end GMM.Fit

#print axioms GMM.Fit.BasisData.select_correct
#print axioms GMM.Fit.fit_from_samples
end
end PartFit


/-! ## PGD -/
section PartPGD








/-!
The projected subgradient bound underlying the last paragraph of Lemma fit.
This file does not assume a descent or regret inequality. It derives it for
a sequence of feasible iterates and certified approximate projections.
-/
namespace GMM.PGD
noncomputable section
open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single-step inequality. The exact projection is q and its computed
approximation is y. Only contraction towards the comparator is needed. -/
theorem one_step {x y q g z : E} {α δ R gap : ℝ}
    (ha : 0 ≤ α) (hgy : ‖y‖ ≤ 1) (hgq : ‖q‖ ≤ 1) (hgz : ‖z‖ ≤ 1)
    (hbound : ‖g‖ ≤ R) (hsub : gap ≤ ⟪x - z, g⟫)
    (hproj : ‖q - z‖ ≤ ‖(x - α • g) - z‖)
    (happrox : ‖y - q‖ ≤ δ) :
    2 * α * gap ≤ ‖x - z‖ ^ 2 - ‖y - z‖ ^ 2 + (α ^ 2 * R ^ 2 + 4 * δ) := by
  have hd : 0 ≤ δ := (norm_nonneg _).trans happrox
  have h1 : ‖y - z‖ - ‖q - z‖ ≤ δ := by
    have h' := norm_sub_norm_le (y - z) (q - z)
    rw [show y - z - (q - z) = y - q by abel] at h'
    exact h'.trans happrox
  have h2 : ‖y - z‖ + ‖q - z‖ ≤ 4 := by
    linarith [norm_sub_le y z, norm_sub_le q z]
  have hh := mul_le_mul h1 h2 (by positivity) hd
  have h3 := pow_le_pow_left₀ (norm_nonneg _) hproj 2
  conv_rhs at h3 =>
    rw [show x - α • g - z = (x - z) - α • g by abel,
        norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ha]
  have h4 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hbound 2) (sq_nonneg α)
  linarith [mul_le_mul_of_nonneg_left hsub ha]

/-- This is the arithmetic behind the particular step size, tolerance,
and iteration count in the manuscript. -/
theorem tuning {η R : ℝ} {T : ℕ} (hη : 0 < η) (hR : 0 < R)
    (ht : 16 * R ^ 2 / η ^ 2 ≤ (T : ℝ)) :
    4 + T * ((η / (2 * R ^ 2)) ^ 2 * R ^ 2 + 4 * (η ^ 2 / (16 * R ^ 2)))
    ≤ 2 * (η / (2 * R ^ 2)) * T * η := by
  have ht' := (div_le_iff₀ (by positivity : 0 < η ^ 2)).mp ht
  field_simp
  nlinarith [sq_nonneg R]

/-- Given certified oracle calls, obtain an actual feasible point with
objective within η of the comparator by averaging the pre-step iterates. -/
theorem averaged {K : Set E} {F : E → ℝ} {z : E}
    (hF : ConvexOn ℝ K F) (hz : z ∈ K)
    (hball : ∀ x ∈ K, ‖x‖ ≤ 1)
    {η R : ℝ} {T : ℕ} (hη : 0 < η) (hR : 0 < R)
    (ht : 16 * R ^ 2 / η ^ 2 ≤ (T : ℝ))
    (x g q : ℕ → E) (hx : ∀ t ≤ T, x t ∈ K)
    (hg : ∀ t < T, ‖g t‖ ≤ R)
    (hs : ∀ t < T, F (x t) - F z ≤ ⟪x t - z, g t⟫)
    (hq : ∀ t < T, q t ∈ K)
    (hp : ∀ t < T, ‖q t - z‖ ≤ ‖(x t - (η / (2 * R ^ 2)) • g t) - z‖)
    (hd : ∀ t < T, ‖x (t+1) - q t‖ ≤ η ^ 2 / (16 * R ^ 2)) :
    let y := ∑ t ∈ range T, (T : ℝ)⁻¹ • x t
    y ∈ K ∧ F y ≤ F z + η := by
  let α := η / (2 * R ^ 2)
  let δ := η ^ 2 / (16 * R ^ 2)
  have ha : 0 < α := by unfold α; positivity
  have hT : 0 < (T : ℝ) := lt_of_lt_of_le (by positivity) ht
  have hstep : ∀ t ∈ range T,
      2 * α * (F (x t) - F z) ≤
        (‖x t - z‖ ^ 2 - ‖x (t+1) - z‖ ^ 2) + (α ^ 2 * R ^ 2 + 4 * δ) := by
    intro t h
    have hlt := mem_range.mp h
    exact one_step ha.le (hball _ (hx _ hlt)) (hball _ (hq _ hlt)) (hball _ hz)
      (hg _ hlt) (hs _ hlt) (hp _ hlt) (hd _ hlt)
  have tel (n : ℕ) :
      (∑ t ∈ range n, (‖x t - z‖ ^ 2 - ‖x (t+1) - z‖ ^ 2)) =
        ‖x 0 - z‖ ^ 2 - ‖x n - z‖ ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  have hsum := sum_le_sum hstep
  rw [← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
      sum_add_distrib, tel T,
      sum_const, card_range, nsmul_eq_mul] at hsum
  have hx0 : ‖x 0 - z‖ ≤ 2 := by
    linarith [norm_sub_le (x 0) z, hball _ (hx 0 (Nat.zero_le _)), hball _ hz]
  have htune : 4 + T * (α ^ 2 * R ^ 2 + 4 * δ) ≤ 2 * α * T * η :=
    tuning hη hR ht
  have hreg : (∑ t ∈ range T, F (x t)) ≤ T * (F z + η) := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * α by positivity)
    linarith [pow_le_pow_left₀ (norm_nonneg _) hx0 2, sq_nonneg ‖x T - z‖]
  have hw : ∀ _t ∈ range T, (0 : ℝ) ≤ (T : ℝ)⁻¹ := by intros; positivity
  have ho : (∑ _t ∈ range T, (T : ℝ)⁻¹) = 1 := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ hT.ne']
  have hm : ∀ t ∈ range T, x t ∈ K := fun t h => hx t (mem_range.mp h).le
  refine ⟨hF.1.sum_mem hw ho hm, (hF.map_sum_le hw ho hm).trans ?_⟩
  simp only [smul_eq_mul, ← mul_sum]
  exact (inv_mul_le_iff₀ hT).mpr hreg
end
end GMM.PGD

#print axioms GMM.PGD.averaged
end PartPGD


/-! ## Optimize -/
section PartOptimize






/-!
# The maximum absolute residual in the fitting procedure

The active test and its sign determine the subgradient. The only oracle
conditions on each update are feasibility, contraction of an exact projection
towards feasible points, and the distance of the update from that projection.
-/

namespace GMM.Optimize
noncomputable section
open Matrix Finset GMM.Fit
open scoped RealInnerProductSpace

variable {r : ℕ}

abbrev H (r : ℕ) := EuclideanSpace ℝ (Fin r)

theorem inner_dot (x y : H r) : ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

def row (S : BasisData r) (i : Fin r) : H r := WithLp.toLp 2 (S.column i)

def residual (S : BasisData r) (x : H r) (i : Fin r) : ℝ :=
  ⟪x, row S i⟫ - S.y i

theorem residual_dot (S : BasisData r) (x : H r) (i : Fin r) :
    residual S x i = x.ofLp ⬝ᵥ S.column i - S.y i := by
  rw [residual, inner_dot]
  rfl

theorem active_exists (hr : 0 < r) (S : BasisData r) (x : H r) :
    ∃ i : Fin r, ∀ j : Fin r, |residual S x j| ≤ |residual S x i| := by
  have hn : (univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, mem_univ _⟩
  obtain ⟨i, _, hi⟩ := univ.exists_max_image (fun j => |residual S x j|) hn
  exact ⟨i, fun j => hi j (mem_univ _)⟩

def active (hr : 0 < r) (S : BasisData r) (x : H r) : Fin r :=
  Classical.choose (active_exists hr S x)

def objective (hr : 0 < r) (S : BasisData r) (x : H r) : ℝ :=
  |residual S x (active hr S x)|

theorem residual_le (hr : 0 < r) (S : BasisData r) (x : H r) (i : Fin r) :
    |residual S x i| ≤ objective hr S x :=
  Classical.choose_spec (active_exists hr S x) i

theorem convex_objective (hr : 0 < r) (S : BasisData r)
    {K : Set (H r)} (hK : Convex ℝ K) : ConvexOn ℝ K (objective hr S) := by
  refine ⟨hK, ?_⟩
  intro x _ y _ a b ha hb hab
  let i := active hr S (a • x + b • y)
  have he : residual S (a • x + b • y) i =
      a * residual S x i + b * residual S y i := by
    unfold residual
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hc : (a + b) * S.y i = 1 * S.y i := congrArg (fun c : ℝ => c * S.y i) hab
    linarith only [hc]
  change |residual S (a • x + b • y) i| ≤ a * objective hr S x + b * objective hr S y
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact add_le_add (mul_le_mul_of_nonneg_left (residual_le hr S x i) ha)
    (mul_le_mul_of_nonneg_left (residual_le hr S y i) hb)

def gradient (hr : 0 < r) (S : BasisData r) (x : H r) : H r :=
  let i := active hr S x
  Fit.sgn (residual S x i) • row S i

theorem gradient_bound (hr : 0 < r) (S : BasisData r) (x : H r) {R : ℝ}
    (hrow : ∀ i, ‖row S i‖ ≤ R) : ‖gradient hr S x‖ ≤ R := by
  simp only [gradient, norm_smul, Real.norm_eq_abs, Fit.abs_sgn, one_mul]
  exact hrow _

theorem subgradient (hr : 0 < r) (S : BasisData r) (x z : H r) :
    objective hr S x - objective hr S z ≤ ⟪x - z, gradient hr S x⟫ := by
  let i := active hr S x
  have hdiff : ⟪x - z, row S i⟫ = residual S x i - residual S z i := by
    unfold residual
    rw [inner_sub_left]
    ring
  have hz : residual S z i * Fit.sgn (residual S x i) ≤ objective hr S z := by
    apply (le_abs_self _).trans
    rw [abs_mul, Fit.abs_sgn, mul_one]
    exact residual_le hr S z i
  change |residual S x i| - objective hr S z ≤
    ⟪x - z, Fit.sgn (residual S x i) • row S i⟫
  rw [real_inner_smul_right, hdiff, mul_comm, sub_mul, Fit.mul_sgn]
  exact sub_le_sub_left hz _

/-- The fitting constraint set is specified using ordinary coordinate vectors.
The optimizer uses the Euclidean norm on the same coordinates. -/
def feasible (K : Set (V r)) : Set (H r) := {x | x.ofLp ∈ K}

theorem feasible_convex {K : Set (V r)} (hK : Convex ℝ K) :
    Convex ℝ (feasible K) := by
  intro x hx y hy a b ha hb hab
  change (a • x + b • y).ofLp ∈ K
  rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul]
  exact hK hx hy ha hb hab

theorem feasible_unit {K : Set (V r)} (hu : ∀ u ∈ K, u ⬝ᵥ u ≤ 1) :
    ∀ x ∈ feasible K, ‖x‖ ≤ 1 := by
  intro x hx
  have h := hu x.ofLp hx
  rw [← inner_dot, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg x]

/-- PGD for the selected tests supplies both output feasibility and the
optimization hypothesis used by the sample fit, simultaneously for every
comparator. The comparator does not affect any update. -/
theorem optimal (hr : 0 < r) (S : BasisData r) {K : Set (V r)}
    (hK : Convex ℝ K) (hu : ∀ u ∈ K, u ⬝ᵥ u ≤ 1)
    {η R : ℝ} {T : ℕ} (hη : 0 < η) (hR : 0 < R)
    (hrow : ∀ i, ‖row S i‖ ≤ R)
    (ht : 16 * R ^ 2 / η ^ 2 ≤ (T : ℝ))
    (x q : ℕ → H r) (hx : ∀ t ≤ T, x t ∈ feasible K)
    (hq : ∀ t < T, q t ∈ feasible K)
    (hp : ∀ t < T, ∀ z ∈ feasible K,
      ‖q t - z‖ ≤ ‖(x t - (η / (2 * R ^ 2)) • gradient hr S (x t)) - z‖)
    (hd : ∀ t < T, ‖x (t+1) - q t‖ ≤ η ^ 2 / (16 * R ^ 2)) :
    let y := (∑ t ∈ range T, (T : ℝ)⁻¹ • x t).ofLp
    y ∈ K ∧ ∀ A ∈ K, ∀ d : ℝ, (∀ i, |A ⬝ᵥ S.column i - S.y i| ≤ d) →
      ∀ i, |y ⬝ᵥ S.column i - S.y i| ≤ d + η := by
  let y := ∑ t ∈ range T, (T : ℝ)⁻¹ • x t
  have hall (z : H r) (hz : z ∈ feasible K) :
      y ∈ feasible K ∧ objective hr S y ≤ objective hr S z + η :=
    PGD.averaged (convex_objective hr S (feasible_convex hK)) hz (feasible_unit hu)
      hη hR ht x (fun t => gradient hr S (x t)) q hx
      (fun t _ => gradient_bound hr S (x t) hrow)
      (fun t _ => subgradient hr S (x t) z) hq (fun t h => hp t h z hz) hd
  refine ⟨(hall (x 0) (hx 0 (Nat.zero_le _))).1, ?_⟩
  intro A hA d hres i
  let z : H r := WithLp.toLp 2 A
  have hz : objective hr S z ≤ d := by
    rw [objective, residual_dot]
    exact hres _
  change |y.ofLp ⬝ᵥ S.column i - S.y i| ≤ d + η
  rw [← residual_dot]
  exact (residual_le hr S y i).trans ((hall z hA).2.trans (add_le_add hz le_rfl))

theorem sample_coord {v : V r} {R : ℝ}
    (hv : ‖(WithLp.toLp 2 v : H r)‖ ≤ R) (i : Fin r) : |v i| ≤ R := by
  have h : v i * v i ≤ v ⬝ᵥ v :=
    Finset.single_le_sum (f := fun j => v j * v j) (fun _ _ => mul_self_nonneg _) (mem_univ i)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [← real_inner_self_eq_norm_sq, inner_dot, WithLp.ofLp_toLp] at hsq
  have hR := (norm_nonneg _).trans hv
  nlinarith [sq_abs (v i)]

/-- The signed empirical mean stays in the same Euclidean ball as the samples. -/
theorem empirical_norm {n : ℕ} {z : Fin n → V r} {R : ℝ} (hn : 0 < n)
    (hz : ∀ t, ‖(WithLp.toLp 2 (z t) : H r)‖ ≤ R) (u : V r) :
    ‖(WithLp.toLp 2 (empirical z u) : H r)‖ ≤ R := by
  let w : Fin n → H r := fun t => Fit.sgn (u ⬝ᵥ z t) • (WithLp.toLp 2 (z t) : H r)
  have he : (WithLp.toLp 2 (empirical z u) : H r) = (n : ℝ)⁻¹ • ∑ t, w t := by
    apply WithLp.ofLp_injective
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, w]
    funext j
    simp [empirical, Finset.sum_apply, div_eq_mul_inv, mul_comm]
  have hw (t : Fin n) : ‖w t‖ ≤ R := by
    simp only [w, norm_smul, Real.norm_eq_abs, Fit.abs_sgn, one_mul]
    exact hz t
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn'), inv_mul_le_iff₀ hn']
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _t : Fin n, R := Finset.sum_le_sum (fun t _ => hw t)
    _ = (n : ℝ) * R := by simp

/-- A selected row is either an original coordinate test or a signed
empirical average, so the radius in the PGD step requires no enlargement. -/
theorem selected_bound {n a : ℕ} {z : Fin n → V r} {y : V r → ℝ} {η R : ℝ}
    (hr : 0 < r) (hη : 0 < η) (hR : η ≤ R)
    (hdim : (r : ℝ) ≤ R ^ 2) (ha : R ^ 3 < 2 ^ a * η)
    (hn : 0 < n) (hz : ∀ t, ‖(WithLp.toLp 2 (z t) : H r)‖ ≤ R) :
    ∀ i, ‖row (BasisData.select z y η (a * r)) i‖ ≤ R := by
  have hcap := BasisData.scan_cap hr (hη.le.trans hR) hdim ha
  have hv := (BasisData.select_correct (y := y) hη hR hn
    (fun t => sample_coord (hz t)) hcap).1
  intro i
  unfold row
  rcases hv i with ⟨hcol, _⟩ | ⟨u, hcol, _⟩
  · rw [hcol]
    have he : ‖(WithLp.toLp 2 (Pi.single i η) : H r)‖ ^ 2 = η ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_dot, WithLp.ofLp_toLp, dotProduct_single]
      simp [pow_two]
    nlinarith
  · rw [hcol]
    exact empirical_norm hn hz u

/-- Closedness and convexity ensure that the reference projection used in
the error criterion exists, without making a claim about its running time. -/
theorem project_exists {K : Set (H r)} (hK : Convex ℝ K) (hclosed : IsClosed K)
    (hne : K.Nonempty) (u : H r) :
    ∃ q ∈ K, ∀ v ∈ K, ‖u - q‖ ≤ ‖u - v‖ := by
  obtain ⟨q, hq, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hK u
  refine ⟨q, hq, ?_⟩
  intro v hv
  rw [hmin]
  exact ciInf_le (f := fun w : K => ‖u - (w : H r)‖)
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ ⟨v, hv⟩

theorem project_inner {K : Set (H r)} {u q : H r}
    (hK : Convex ℝ K) (hq : q ∈ K) (hmin : ∀ v ∈ K, ‖u - q‖ ≤ ‖u - v‖) :
    ∀ z ∈ K, ⟪u - q, z - q⟫ ≤ 0 := by
  have : Nonempty K := ⟨q, hq⟩
  have he : ‖u - q‖ = ⨅ w : K, ‖u - (w : H r)‖ := by
    refine le_antisymm (le_ciInf fun w => hmin _ w.property) ?_
    exact ciInf_le (f := fun w : K => ‖u - (w : H r)‖)
      ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ ⟨q, hq⟩
  exact (norm_eq_iInf_iff_real_inner_le_zero hK hq).mp he

/-- The variational inequality for a closest feasible point gives precisely
the comparison with each feasible vector required by the PGD estimate. -/
theorem project_contract {K : Set (H r)} {u q : H r}
    (hK : Convex ℝ K) (hq : q ∈ K) (hmin : ∀ v ∈ K, ‖u - q‖ ≤ ‖u - v‖) :
    ∀ z ∈ K, ‖q - z‖ ≤ ‖u - z‖ := by
  intro z hz
  have hh := project_inner hK hq hmin z hz
  have hi : ‖z - q‖ ^ 2 ≤ ‖u - z‖ ^ 2 := by
    rw [show u - z = (u - q) - (z - q) by abel]
    conv_rhs => rw [norm_sub_sq_real]
    linarith [sq_nonneg ‖u - q‖]
  rw [norm_sub_rev q z]
  nlinarith [norm_nonneg (u - z)]

section Perturbation

/-- Nonexpansiveness of nearest-point projection on a convex set. -/
theorem project_nonexpansive {K : Set (H r)} {u v q p : H r} (hK : Convex ℝ K)
    (hq : q ∈ K) (hqu : ∀ w ∈ K, ‖u - q‖ ≤ ‖u - w‖)
    (hp : p ∈ K) (hpv : ∀ w ∈ K, ‖v - p‖ ≤ ‖v - w‖) :
    ‖q - p‖ ≤ ‖u - v‖ := by
  by_cases h : q - p = 0
  · rw [h, norm_zero]
    exact norm_nonneg _
  have h₁ := project_inner hK hq hqu p hp
  have h₂ := project_inner hK hp hpv q hq
  rw [show p - q = -(q - p) by abel, inner_neg_right] at h₁
  have h₃ : 0 ≤ ⟪(u - q) - (v - p), q - p⟫ := by
    rw [inner_sub_left]
    linarith
  rw [show (u - q) - (v - p) = (u - v) - (q - p) by abel,
    inner_sub_left, real_inner_self_eq_norm_sq] at h₃
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  rw [← pow_two]
  exact (sub_nonneg.mp h₃).trans (real_inner_le_norm _ _)

/-- If dropping off-diagonal terms perturbs an input by at most δ, an
exact projection for the perturbed input meets the required output tolerance. -/
theorem perturbed_projection {K : Set (H r)} {u v p : H r} {δ : ℝ}
    (hK : Convex ℝ K) (hclosed : IsClosed K)
    (hp : p ∈ K) (hpv : ∀ w ∈ K, ‖v - p‖ ≤ ‖v - w‖) (hd : ‖v - u‖ ≤ δ) :
    ∃ q ∈ K, (∀ w ∈ K, ‖u - q‖ ≤ ‖u - w‖) ∧ ‖p - q‖ ≤ δ := by
  obtain ⟨q, hq, hqu⟩ := project_exists hK hclosed ⟨p, hp⟩ u
  exact ⟨q, hq, hqu, (project_nonexpansive hK hp hpv hq hqu).trans hd⟩

end Perturbation

end
end GMM.Optimize

#print axioms GMM.Optimize.optimal
#print axioms GMM.Optimize.selected_bound
#print axioms GMM.Optimize.project_exists
#print axioms GMM.Optimize.project_contract
#print axioms GMM.Optimize.perturbed_projection
end PartOptimize


/-! ## Composition -/
section PartComposition








/-!
Deterministic composition in the appendix. We work relative to any dominating
measure, including the envelope measure b. All integrability hypotheses are
explicit because Lean's totalized integral alone does not imply integrability.
-/
namespace GMM.Composition
noncomputable section
open MeasureTheory Finset

theorem heavy {wi τ B C ρ : ℝ} {L : ℕ}
    (hτ : 0 < τ) (hwgt : τ ≤ wi) (hB : 0 < B) (hC : 0 ≤ C)
    (hscale : 6 * C ≤ B ^ 5) (hL : 5 ≤ L) (hρ : 0 ≤ ρ)
    (hnear : ρ ≤ 3 * (B ^ 5)⁻¹ * (2 * τ / wi) ^ (5 / (L : ℝ))) :
    wi * (C * ρ) ^ L ≤ τ := by
  have hp := hτ.trans_le hwgt
  have hl : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  let t := 2 * τ / wi
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 2 := by unfold t; rw [div_le_iff₀ hp]; linarith
  have hb : C * (3 * (B ^ 5)⁻¹) ≤ 1 / 2 := by
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < B ^ 5)]
    linarith
  have hb' : C * ρ ≤ (1 / 2) * t ^ (5 / (L : ℝ)) := by
    apply (mul_le_mul_of_nonneg_left hnear hC).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  have hid : (t ^ (5 / (L : ℝ))) ^ L = t ^ (5 : ℕ) := by
    calc
      _ = (t ^ (5 / (L : ℝ))) ^ (L : ℝ) := (Real.rpow_natCast _ _).symm
      _ = t ^ ((5 / (L : ℝ)) * L) := (Real.rpow_mul ht.le _ _).symm
      _ = t ^ (5 : ℕ) := by rw [div_mul_cancel₀ _ hl.ne']; norm_cast
  have hhalf : (1 / 2 : ℝ) ^ L ≤ 1 / 32 := by
    have h := pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1:ℝ)/2 ≤ 1 by norm_num) hL
    norm_num at h
    exact h
  have hfour : t ^ 4 ≤ 16 := by
    have h := pow_le_pow_left₀ ht.le ht' 4
    norm_num at h
    exact h
  calc
    _ ≤ wi * ((1/2 * t ^ (5 / (L : ℝ))) ^ L) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb' L) hp.le
    _ = wi * ((1/2)^L * t^5) := by rw [mul_pow, hid]
    _ ≤ wi * ((1/32) * (16 * t)) := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      apply mul_le_mul hhalf _ (by positivity) (by positivity)
      rw [pow_succ t 4]
      exact mul_le_mul_of_nonneg_right hfour ht.le
    _ = τ := by unfold t; field_simp; ring

/-- A component's TV budget, including light components with no useful
reference. The resulting sum bound is kτ, gaining a factor of two of slack. -/
theorem weighted_error {k L : ℕ} (w ρ err : Fin k → ℝ) {τ B C : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ ρ i)
    (hτ : 0 < τ) (hB : 0 < B) (hC : 0 ≤ C)
    (hscale : 6 * C ≤ B ^ 5) (hL : 5 ≤ L)
    (hnear : ∀ i, τ ≤ w i →
      ρ i ≤ 3 * (B ^ 5)⁻¹ * (2 * τ / w i) ^ (5 / (L : ℝ)))
    (herr : ∀ i, err i ≤ min 1 ((C * ρ i) ^ L)) :
    ∑ i, w i * err i ≤ k * τ := by
  calc
    _ ≤ ∑ _i : Fin k, τ := by
      refine sum_le_sum fun i _ => ?_
      by_cases h : τ ≤ w i
      · exact (mul_le_mul_of_nonneg_left ((herr i).trans (min_le_right _ _)) (hw i)).trans
          (heavy hτ h hB hC hscale hL (hp i) (hnear i h))
      · have hu := mul_le_mul_of_nonneg_left ((herr i).trans (min_le_left _ _)) (hw i)
        rw [mul_one] at hu
        exact hu.trans ((lt_of_not_ge h).le)
    _ = _ := by simp

variable {X : Type*} [MeasurableSpace X] {k : ℕ}

def tv (μ : Measure X) (p q : X → ℝ) := (∫ x, |p x - q x| ∂μ) / 2

def mix (w : Fin k → ℝ) (p : Fin k → X → ℝ) (x : X) := ∑ i, w i * p i x

theorem mix_integrable (μ : Measure X) (w : Fin k → ℝ) (p : Fin k → X → ℝ)
    (hi : ∀ i, Integrable (p i) μ) : Integrable (mix w p) μ := by
  unfold mix
  exact integrable_finsetSum _ fun i _ => (hi i).const_mul _

theorem mix_density (μ : Measure X) (w : Fin k → ℝ) (p : Fin k → X → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hi : ∀ i, Integrable (p i) μ) (hp : ∀ i x, 0 ≤ p i x)
    (hm : ∀ i, ∫ x, p i x ∂μ = 1) :
    (∀ x, 0 ≤ mix w p x) ∧ Integrable (mix w p) μ ∧ (∫ x, mix w p x ∂μ) = 1 := by
  refine ⟨fun x => sum_nonneg (fun i _ => mul_nonneg (hw i) (hp i x)),
    mix_integrable μ w p hi, ?_⟩
  unfold mix
  rw [integral_finsetSum _ fun i _ => (hi i).const_mul _]
  simp only [integral_const_mul, hm, mul_one]
  exact hs

theorem mix_tv_le (μ : Measure X) (w : Fin k → ℝ) (p q : Fin k → X → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hi : ∀ i, Integrable (p i) μ)
    (hj : ∀ i, Integrable (q i) μ) :
    tv μ (mix w p) (mix w q) ≤ ∑ i, w i * tv μ (p i) (q i) := by
  have hI : ∀ i, Integrable (fun x => w i * |p i x - q i x|) μ :=
    fun i => ((hi i).sub (hj i)).abs.const_mul (w i)
  have hsum : Integrable (fun x => ∑ i, w i * |p i x - q i x|) μ :=
    integrable_finsetSum _ (fun i _ => hI i)
  have hmono : (∫ x, |mix w p x - mix w q x| ∂μ) ≤
      ∫ x, ∑ i, w i * |p i x - q i x| ∂μ := by
    refine integral_mono ((mix_integrable μ w p hi).sub
      (mix_integrable μ w q hj)).abs hsum (fun x => ?_)
    change |(∑ i, w i * p i x) - ∑ i, w i * q i x| ≤ ∑ i, w i * |p i x - q i x|
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun i _ => by rw [← mul_sub, abs_mul, abs_of_nonneg (hw i)]
  rw [integral_finsetSum _ fun i _ => hI i] at hmono
  unfold tv
  refine (div_le_div_of_nonneg_right hmono (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Finset.sum_div]
  exact sum_le_sum fun i _ => by rw [integral_const_mul, mul_div_assoc]


theorem comparator_bound (μ : Measure X) (w ρ : Fin k → ℝ)
    (p q : Fin k → X → ℝ) {L : ℕ} {τ η B C : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ ρ i)
    (hi : ∀ i, Integrable (p i) μ) (hj : ∀ i, Integrable (q i) μ)
    (hk : 0 < k) (heta : 0 < η) (hτ : τ = η / (2 * k))
    (hB : 0 < B) (hC : 0 ≤ C)
    (hscale : 6 * C ≤ B ^ 5) (hL : 5 ≤ L)
    (hnear : ∀ i, τ ≤ w i →
      ρ i ≤ 3 * (B ^ 5)⁻¹ * (2 * τ / w i) ^ (5 / (L : ℝ)))
    (happrox : ∀ i, tv μ (p i) (q i) ≤ min 1 ((C * ρ i) ^ L)) :
    tv μ (mix w p) (mix w q) ≤ η / 2 := by
  have htau : 0 < τ := by rw [hτ]; positivity
  refine (mix_tv_le μ w p q hw hi hj).trans ?_
  refine (weighted_error w ρ (fun i => tv μ (p i) (q i)) hw hp htau hB hC
    hscale hL hnear happrox).trans ?_
  rw [hτ]
  exact le_of_eq (by field_simp)

end
end GMM.Composition

#print axioms GMM.Composition.comparator_bound
#print axioms GMM.Composition.mix_density
end PartComposition


/-! ## Blocks -/
section PartBlocks


/-! Trace-normalized PSD blocks in real coordinates. Each component can
choose a different correction, including when it shares a reference.
Positivity is expressed directly as nonnegativity of every quadratic form.
-/
namespace GMM.Blocks
noncomputable section
open Finset MeasureTheory GMM.Composition
variable {k J m : ℕ} {X : Type*}

abbrev Vec (m : ℕ) := Fin m → ℝ
abbrev Block (m : ℕ) := Fin m → Fin m → ℝ

def form (A : Block m) (v : Vec m) : ℝ :=
  ∑ a, ∑ b, v a * A a b * v b

def trace (A : Block m) : ℝ := ∑ a, A a a

def feasible (A : Fin J → Block m) : Prop :=
  (∀ j a b, A j a b = A j b a) ∧ (∀ j v, 0 ≤ form (A j) v) ∧
  (∑ j, trace (A j)) = 1

def assign (w : Fin k → ℝ) (σ : Fin k → Fin J)
    (c : Fin k → Vec m) (j : Fin J) : Block m :=
  fun a b => ∑ i, if σ i = j then w i * (c i a * c i b) else 0

def dot (c v : Vec m) := ∑ a, c a * v a

theorem gram_form (w : Fin k → ℝ) (σ : Fin k → Fin J)
    (c : Fin k → Vec m) (j : Fin J) (v : Vec m) :
    form (assign w σ c j) v =
    ∑ i, if σ i = j then w i * (dot (c i) v)^2 else 0 := by
  unfold form assign
  simp only [mul_sum, sum_mul]
  conv_lhs =>
    arg 2
    ext a
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases h : σ i = j
  · simp only [h, ite_true, dot, sq, sum_mul, mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  · simp [h]

theorem feasible_assign (w : Fin k → ℝ) (σ : Fin k → Fin J)
    (c : Fin k → Vec m) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hc : ∀ i, ∑ a, c i a ^ 2 = 1) : feasible (assign w σ c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j a b
    unfold assign
    exact sum_congr rfl fun i _ => by rw [mul_comm (c i a) (c i b)]
  · intro j v
    rw [gram_form]
    refine sum_nonneg fun i _ => ?_
    split
    · exact mul_nonneg (hw i) (sq_nonneg _)
    · exact le_rfl
  · unfold trace assign
    conv_lhs =>
      arg 2
      ext j
      rw [sum_comm]
    rw [sum_comm]
    refine Eq.trans ?_ hs
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ite_true, ← sq, ← mul_sum, hc, mul_one]

def model (h : Fin J → X → ℝ) (v : Fin J → X → Vec m)
    (A : Fin J → Block m) (x : X) :=
  ∑ j, h j x * form (A j) (v j x)

def correction (h : Fin J → X → ℝ) (v : Fin J → X → Vec m)
    (σ : Fin k → Fin J) (c : Fin k → Vec m) (i : Fin k) (x : X) :=
  h (σ i) x * (dot (c i) (v (σ i) x)) ^ 2

theorem model_assign (h : Fin J → X → ℝ) (v : Fin J → X → Vec m)
    (w : Fin k → ℝ) (σ : Fin k → Fin J) (c : Fin k → Vec m) :
    model h v (assign w σ c) = mix w (correction h v σ c) := by
  funext x
  unfold model mix correction
  simp only [gram_form, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (σ i)]
  · simp only [ite_true]
    ring
  · intro j _ hne
    simp [Ne.symm hne]
  · simp

/-- Orthonormality of the features under their references entails
normalization of the whole family, including non-rank-one blocks. -/
theorem model_density [MeasurableSpace X] (μ : Measure X)
    (h : Fin J → X → ℝ) (v : Fin J → X → Vec m)
    (hh : ∀ j x, 0 ≤ h j x)
    (hi : ∀ j a b, Integrable (fun x => h j x * v j x a * v j x b) μ)
    (ho : ∀ j a b, (∫ x, h j x * v j x a * v j x b ∂μ) = if a = b then 1 else 0)
    {A : Fin J → Block m} (ha : feasible A) :
    (∀ x, 0 ≤ model h v A x) ∧ Integrable (model h v A) μ ∧
    (∫ x, model h v A x ∂μ) = 1 := by
  refine ⟨fun x => sum_nonneg fun j _ => mul_nonneg (hh j x) (ha.2.1 j _), ?_⟩
  let f := fun j a b x => A j a b * (h j x * v j x a * v j x b)
  have hf (j a b) : Integrable (f j a b) μ := (hi j a b).const_mul _
  have hf1 (j a) : Integrable (fun x => ∑ b, f j a b x) μ :=
    integrable_finsetSum _ (fun b _ => hf j a b)
  have hf2 (j) : Integrable (fun x => ∑ a, ∑ b, f j a b x) μ :=
    integrable_finsetSum _ (fun a _ => hf1 j a)
  have he : model h v A = (fun x => ∑ j, ∑ a, ∑ b, f j a b x) := by
    funext x
    unfold model form
    simp only [mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    unfold f
    ring
  rw [he]
  refine ⟨integrable_finsetSum _ (fun j _ => hf2 j), ?_⟩
  rw [integral_finsetSum _ fun j _ => hf2 j]
  refine Eq.trans ?_ ha.2.2
  refine sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun a _ => hf1 j a]
  unfold trace
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hf j a b]
  simp [f, integral_const_mul, ho]

end
end GMM.Blocks

#print axioms GMM.Blocks.feasible_assign
#print axioms GMM.Blocks.model_assign
#print axioms GMM.Blocks.model_density
end PartBlocks


/-! ## BlockNorm -/
section PartBlockNorm





/-! The Frobenius ball, convexity and linear scores for the trace-normalized
family. Entries on both sides of the diagonal are included in every sum. -/
namespace GMM.Blocks
noncomputable section
open Finset

set_option maxHeartbeats 800000

variable {J m : ℕ}

private def axis (a : Fin m) (x : ℝ) : Vec m := fun i => if a = i then x else 0

theorem diag_nonneg {A : Block m} (hp : ∀ v, 0 ≤ form A v) (a : Fin m) :
    0 ≤ A a a := by
  simpa [form, axis, ite_mul, mul_ite] using hp (axis a 1)

private theorem two_coords {A : Block m} (hs : ∀ a b, A a b = A b a)
    (hp : ∀ v, 0 ≤ form A v) (a b : Fin m) (x y : ℝ) :
    0 ≤ A a a * x^2 + 2 * A a b * x * y + A b b * y^2 := by
  have h := hp (axis a x + axis b y)
  simp only [form, Pi.add_apply, add_mul, mul_add, sum_add_distrib] at h
  simp [axis, ite_mul, mul_ite] at h
  rw [hs b a] at h
  linarith

/-- The degenerate case uses a second test vector and never divides
by a diagonal entry. -/
theorem entry_sq {A : Block m} (hs : ∀ a b, A a b = A b a)
    (hp : ∀ v, 0 ≤ form A v) (a b : Fin m) :
    A a b ^ 2 ≤ A a a * A b b := by
  rcases (diag_nonneg hp a).eq_or_lt with ha | ha
  · have h := two_coords hs hp a b (-(A b b + 1)) (A a b)
    rw [← ha] at h ⊢
    linarith [mul_nonneg (diag_nonneg hp b) (sq_nonneg (A a b))]
  · apply le_of_mul_le_mul_left _ ha
    linarith [two_coords hs hp a b (A a b) (-(A a a))]

def frobSq (A : Fin J → Block m) : ℝ := ∑ j, ∑ a, ∑ b, A j a b ^ 2
def frobenius (A : Fin J → Block m) : ℝ := Real.sqrt (frobSq A)

theorem frobSq_le_trace_sq {A : Fin J → Block m}
    (hs : ∀ j a b, A j a b = A j b a) (hp : ∀ j v, 0 ≤ form (A j) v) :
    frobSq A ≤ (∑ j, trace (A j)) ^ 2 := by
  have ht (j) : 0 ≤ trace (A j) := sum_nonneg fun a _ => diag_nonneg (hp j) a
  calc
    _ ≤ ∑ j, ∑ a, ∑ b, A j a a * A j b b :=
      sum_le_sum fun j _ => sum_le_sum fun a _ => sum_le_sum fun b _ =>
        entry_sq (hs j) (hp j) a b
    _ = ∑ j, trace (A j) * trace (A j) := by
      simp only [trace, ← mul_sum, ← sum_mul]
    _ ≤ ∑ j, trace (A j) * (∑ k, trace (A k)) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun k => trace (A k)) (fun k _ => ht k) (mem_univ j)) (ht j)
    _ = _ := by rw [← sum_mul, sq]

theorem unit_ball_sq {A : Fin J → Block m} (ha : feasible A) : frobSq A ≤ 1 := by
  simpa only [ha.2.2, one_pow] using frobSq_le_trace_sq ha.1 ha.2.1

theorem unit_ball {A : Fin J → Block m} (ha : feasible A) : frobenius A ≤ 1 := by
  simpa only [frobenius, Real.sqrt_one] using Real.sqrt_le_sqrt (unit_ball_sq ha)

theorem form_linear (A B : Block m) (x : Vec m) (s t : ℝ) :
    form (s • A + t • B) x = s * form A x + t * form B x := by
  simp only [form, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

theorem feasible_convex : Convex ℝ {A : Fin J → Block m | feasible A} := by
  intro A ha B hb s t hs ht hst
  change feasible A at ha
  change feasible B at hb
  refine ⟨?_, ?_, ?_⟩
  · intro j a b
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha.1 j a b, hb.1 j a b]
  · intro j v
    change 0 ≤ form (s • A j + t • B j) v
    rw [form_linear]
    exact add_nonneg (mul_nonneg hs (ha.2.1 j v)) (mul_nonneg ht (hb.2.1 j v))
  · have h (j) : trace ((s • A + t • B) j) = s * trace (A j) + t * trace (B j) := by
      simp only [trace, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, mul_sum]
    simp only [h, sum_add_distrib, ← mul_sum, ha.2.2, hb.2.2, mul_one, hst]

theorem feasible_closed : IsClosed {A : Fin J → Block m | feasible A} := by
  simp only [feasible, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · refine isClosed_iInter fun j => isClosed_iInter fun a => isClosed_iInter fun b => ?_
    exact isClosed_eq (by fun_prop) (by fun_prop)
  · refine isClosed_iInter fun j => isClosed_iInter fun v => ?_
    unfold form
    exact isClosed_le continuous_const (by fun_prop)
  · unfold trace
    exact isClosed_eq (by fun_prop) continuous_const

def score (A Z : Fin J → Block m) : ℝ :=
  ∑ j, ∑ a, ∑ b, A j a b * Z j a b

/-- The direction A here need not be PSD. This includes the signed tests. -/
theorem score_bound {A Z : Fin J → Block m} {R : ℝ} (hR : 0 ≤ R)
    (ha : frobSq A ≤ 1) (hz : frobSq Z ≤ R^2) : |score A Z| ≤ R := by
  have h (s : ℝ) : 0 ≤ s^2 * frobSq A - 2*s*score A Z + frobSq Z := by
    simp only [frobSq, score, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_nonneg fun j _ => sum_nonneg fun a _ => sum_nonneg fun b _ => ?_
    linarith [sq_nonneg (s * A j a b - Z j a b)]
  have hs : (score A Z)^2 ≤ R^2 := by
    linarith [h (score A Z), mul_le_mul_of_nonneg_left ha (sq_nonneg (score A Z))]
  exact (sq_le_sq₀ (abs_nonneg _) hR).mp (by rwa [sq_abs])

def envelope (h : Fin J → ℝ) (v : Fin J → Vec m) (R : ℝ) : ℝ :=
  (∑ j, h j * ∑ a, v j a ^ 2) / R

def feature (h : Fin J → ℝ) (v : Fin J → Vec m) (b : ℝ) : Fin J → Block m :=
  fun j a c => h j * v j a * v j c / b

theorem feature_form (h : Fin J → ℝ) (v : Fin J → Vec m) (b : ℝ)
    (j : Fin J) (z : Vec m) :
    form (feature h v b j) z = h j / b * (dot (v j) z)^2 := by
  simp only [form, feature, dot, sq, sum_mul, mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  ring

theorem feature_trace (h : Fin J → ℝ) (v : Fin J → Vec m) {R : ℝ}
    (hR : 0 < R) (hb : 0 < envelope h v R) :
    (∑ j, trace (feature h v (envelope h v R) j)) = R := by
  have he : (∑ j, trace (feature h v (envelope h v R) j)) =
      (∑ j, h j * ∑ a, v j a ^ 2) / envelope h v R := by
    simp only [trace, feature, mul_sum, sum_div, sq, mul_assoc]
  rw [he, div_eq_iff hb.ne', envelope, mul_div_cancel₀ _ hR.ne']

theorem feature_ball_sq {h : Fin J → ℝ} (hh : ∀ j, 0 ≤ h j)
    (v : Fin J → Vec m) {R : ℝ} (hR : 0 < R) (hb : 0 < envelope h v R) :
    frobSq (feature h v (envelope h v R)) ≤ R^2 := by
  refine (frobSq_le_trace_sq ?_ ?_).trans_eq (congrArg (fun t : ℝ => t^2)
    (feature_trace h v hR hb))
  · intro j a c
    unfold feature
    ring
  · intro j z
    rw [feature_form]
    exact mul_nonneg (div_nonneg (hh j) hb.le) (sq_nonneg _)

theorem score_envelope {h : Fin J → ℝ} (hh : ∀ j, 0 ≤ h j)
    (v : Fin J → Vec m) {R : ℝ} (hR : 0 < R) (hb : 0 < envelope h v R)
    {A : Fin J → Block m} (ha : frobSq A ≤ 1) :
    |score A (feature h v (envelope h v R))| ≤ R :=
  score_bound hR.le ha (feature_ball_sq hh v hR hb)

theorem model_score {X : Type*} (h : Fin J → X → ℝ) (v : Fin J → X → Vec m)
    (A : Fin J → Block m) (x : X) (b : ℝ) :
    model h v A x / b = score A (feature (fun j => h j x) (fun j => v j x) b) := by
  simp only [model, form, score, feature, mul_sum, sum_div]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  ring

#print axioms score_envelope
#print axioms model_score
#print axioms unit_ball
#print axioms feasible_convex
#print axioms feasible_closed

end
end GMM.Blocks
end PartBlockNorm


/-! ## Symmetric -/
section PartSymmetric




/-! Orthonormal coordinates on the product of symmetric matrix spaces.
Diagonal entries have weight one and off-diagonal entries have weight
√2, which accounts for both entries in the Frobenius product. -/

namespace GMM.Blocks
noncomputable section
open Finset Matrix
open scoped RealInnerProductSpace
set_option maxHeartbeats 800000

variable {J m r : ℕ}

abbrev Upper (m : ℕ) := {p : Fin m × Fin m // p.1 ≤ p.2}
abbrev Coord (J m : ℕ) := Fin J × Upper m

def mult (a b : Fin m) : ℝ := if a = b then 1 else 2

theorem mult_pos (a b : Fin m) : 0 < mult a b := by
  unfold mult
  split <;> norm_num

theorem sum_upper (f : Fin m → Fin m → ℝ) (hs : ∀ a b, f a b = f b a) :
    (∑ p : Upper m, mult p.1.1 p.1.2 * f p.1.1 p.1.2) = ∑ a, ∑ b, f a b := by
  let F (p : Fin m × Fin m) := mult p.1 p.2 * f p.1 p.2
  let g (a b : Fin m) := if a ≤ b then F (a,b) else 0
  have hsub : (∑ p ∈ univ.filter (fun p : Fin m × Fin m => p.1 ≤ p.2), F p) =
      ∑ p : Upper m, F p.1 := by
    exact sum_subtype _ (by simp) _
  have hpair (a b : Fin m) : g a b + g b a = 2 * f a b := by
    rcases lt_trichotomy a b with h | h | h
    · simp [g, F, mult, h.le, h.not_ge, h.ne]
    · subst b
      simp [g, F, mult, two_mul]
    · simp [g, F, mult, h.le, h.not_ge, h.ne, hs b a]
  have h : (∑ a, ∑ b, (g a b + g b a)) = 2 * (∑ a, ∑ b, f a b) := by
    simp only [hpair, mul_sum]
  simp only [sum_add_distrib] at h
  have hswap : (∑ a, ∑ b, g b a) = ∑ a, ∑ b, g a b := sum_comm
  rw [hswap] at h
  change (∑ p : Upper m, F p.1) = _
  rw [← hsub, sum_filter, Fintype.sum_prod_type]
  change (∑ a, ∑ b, g a b) = _
  linarith

theorem upper_card : 2 * Fintype.card (Upper m) = m * (m + 1) := by
  have hone := sum_upper (m := m) (fun _ _ => 1) (fun _ _ => rfl)
  have hdiag := sum_upper (m := m) (fun a b => if a = b then 1 else 0)
    (by
      intro a b
      by_cases h : a = b
      · subst b; rfl
      · simp [h, Ne.symm h])
  have h : (∑ _ : Upper m, (2 : ℝ)) =
      (∑ p : Upper m, mult p.1.1 p.1.2 * 1) +
      ∑ p : Upper m, mult p.1.1 p.1.2 * (if p.1.1 = p.1.2 then 1 else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold mult
    split <;> norm_num
  rw [hone, hdiag] at h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sum_ite_eq,
    mem_univ, ite_true] at h
  have hr : 2 * (Fintype.card (Upper m) : ℝ) = (m : ℝ) * (m + 1) := by linarith
  exact_mod_cast hr

theorem coord_card : Fintype.card (Coord J m) = J * m * (m+1) / 2 := by
  have h : J * m * (m+1) = 2 * Fintype.card (Coord J m) := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_assoc, ← upper_card]
    ring
  rw [h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

def numbering (J m : ℕ) : Fin (J * m * (m+1) / 2) ≃ Coord J m :=
  (Fintype.equivFinOfCardEq coord_card).symm

def scaled (A : Fin J → Block m) (p : Coord J m) : ℝ :=
  Real.sqrt (mult p.2.1.1 p.2.1.2) * A p.1 p.2.1.1 p.2.1.2

def compress (e : Fin r ≃ Coord J m) (A : Fin J → Block m) : Fit.V r :=
  fun i => scaled A (e i)

theorem compress_dot (e : Fin r ≃ Coord J m) {A B : Fin J → Block m}
    (hA : ∀ j a b, A j a b = A j b a) (hB : ∀ j a b, B j a b = B j b a) :
    compress e A ⬝ᵥ compress e B = score A B := by
  unfold dotProduct compress
  rw [Equiv.sum_comp e (fun p => scaled A p * scaled B p), Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  have h := sum_upper (fun a b => A j a b * B j a b)
    (fun a b => by rw [hA j a b, hB j a b])
  refine Eq.trans ?_ h
  refine sum_congr rfl fun p _ => ?_
  unfold scaled
  dsimp only
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (mult_pos _ _).le]

theorem compress_norm_sq (e : Fin r ≃ Coord J m) {A : Fin J → Block m}
    (hA : ∀ j a b, A j a b = A j b a) :
    compress e A ⬝ᵥ compress e A = frobSq A := by
  rw [compress_dot e hA hA]
  simp only [score, frobSq, sq]

theorem compress_inner (e : Fin r ≃ Coord J m) {A B : Fin J → Block m}
    (hA : ∀ j a b, A j a b = A j b a) (hB : ∀ j a b, B j a b = B j b a) :
    ⟪(WithLp.toLp 2 (compress e A) : Optimize.H r), WithLp.toLp 2 (compress e B)⟫ =
      score A B := by
  rw [Optimize.inner_dot]
  exact compress_dot e hA hB

theorem compress_norm (e : Fin r ≃ Coord J m) {A : Fin J → Block m}
    (hA : ∀ j a b, A j a b = A j b a) :
    ‖(WithLp.toLp 2 (compress e A) : Optimize.H r)‖ = frobenius A := by
  have h := compress_inner e hA hA
  rw [real_inner_self_eq_norm_sq] at h
  have hs : score A A = frobSq A := by simp only [score, frobSq, sq]
  rw [frobenius, ← hs, ← h, Real.sqrt_sq (norm_nonneg _)]

def upperIndex (a b : Fin m) : Upper m :=
  ⟨(min a b, max a b), (min_le_left _ _).trans (le_max_left _ _)⟩

def expand (e : Fin r ≃ Coord J m) (x : Fit.V r) : Fin J → Block m :=
  fun j a b => x (e.symm (j, upperIndex a b)) / Real.sqrt (mult a b)

theorem compress_expand (e : Fin r ≃ Coord J m) (x : Fit.V r) :
    compress e (expand e x) = x := by
  funext i
  obtain ⟨⟨j, ⟨⟨a,b⟩, h⟩⟩, rfl⟩ := e.symm.surjective i
  change a ≤ b at h
  simp only [compress, e.apply_symm_apply, scaled, expand, upperIndex, min_eq_left h,
    max_eq_right h]
  exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (mult_pos _ _)).ne'

theorem expand_compress (e : Fin r ≃ Coord J m) {A : Fin J → Block m}
    (hA : ∀ j a b, A j a b = A j b a) : expand e (compress e A) = A := by
  funext j a b
  rw [expand, div_eq_iff (Real.sqrt_pos.mpr (mult_pos _ _)).ne']
  rcases le_total a b with h | h
  · simp only [compress, e.apply_symm_apply, scaled, upperIndex, min_eq_left h,
      max_eq_right h, mul_comm]
  · simp only [compress, e.apply_symm_apply, scaled, upperIndex, min_eq_right h,
      max_eq_left h]
    have hmult : mult b a = mult a b := by
      by_cases he : a = b
      · subst b; rfl
      · simp [mult, he, Ne.symm he]
    rw [hA j b a, hmult, mul_comm]

/-- The actual constraint set in the optimizer's coordinate space. -/
def region (e : Fin r ≃ Coord J m) : Set (Fit.V r) := {x | feasible (expand e x)}

theorem compress_mem (e : Fin r ≃ Coord J m) {A : Fin J → Block m} (ha : feasible A) :
    compress e A ∈ region e := by
  change feasible (expand e (compress e A))
  rwa [expand_compress e ha.1]

theorem region_unit (e : Fin r ≃ Coord J m) :
    ∀ x ∈ region e, x ⬝ᵥ x ≤ 1 := by
  intro x hx
  change feasible (expand e x) at hx
  simpa only [compress_expand] using
    (compress_norm_sq e hx.1).trans_le (unit_ball_sq hx)

theorem region_convex (e : Fin r ≃ Coord J m) : Convex ℝ (region e) := by
  intro x hx y hy s t hs ht hst
  have he : expand e (s • x + t • y) = s • expand e x + t • expand e y := by
    funext j a b
    simp only [expand, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change feasible (expand e (s • x + t • y))
  rw [he]
  exact feasible_convex (show feasible (expand e x) from hx)
    (show feasible (expand e y) from hy) hs ht hst

theorem region_closed (e : Fin r ≃ Coord J m) :
    IsClosed (Optimize.feasible (region e)) := by
  change IsClosed ((fun x : Optimize.H r => expand e x.ofLp) ⁻¹'
    {A : Fin J → Block m | feasible A})
  apply feasible_closed.preimage
  unfold expand
  fun_prop

theorem feature_symm (h : Fin J → ℝ) (v : Fin J → Vec m) (b : ℝ) :
    ∀ j a c, feature h v b j a c = feature h v b j c a := by
  intro j a c
  unfold feature
  ring

theorem feature_norm (e : Fin r ≃ Coord J m) {h : Fin J → ℝ} (hh : ∀ j, 0 ≤ h j)
    (v : Fin J → Vec m) {R : ℝ} (hR : 0 < R) (hb : 0 < envelope h v R) :
    ‖(WithLp.toLp 2 (compress e (feature h v (envelope h v R))) : Optimize.H r)‖ ≤ R := by
  rw [compress_norm e (feature_symm _ _ _)]
  exact (Real.sqrt_le_sqrt (feature_ball_sq hh v hR hb)).trans_eq (Real.sqrt_sq hR.le)

theorem model_dot (e : Fin r ≃ Coord J m) {X : Type*} (h : Fin J → X → ℝ)
    (v : Fin J → X → Vec m) {A : Fin J → Block m} (ha : feasible A) (x : X) (b : ℝ) :
    model h v A x / b =
      compress e A ⬝ᵥ compress e (feature (fun j => h j x) (fun j => v j x) b) := by
  rw [model_score, compress_dot e ha.1 (feature_symm _ _ _)]

/-- The scaled identity blocks realize the sampling envelope. -/
def center (J m : ℕ) : Fin J → Block m :=
  fun _ a b => if a = b then 1 / ((J : ℝ) * m) else 0

theorem center_form (j : Fin J) (v : Vec m) :
    form (center J m j) v = (∑ a, v a ^ 2) / ((J : ℝ) * m) := by
  simp only [form, center, ite_mul, mul_ite, mul_zero, zero_mul, sum_ite_eq, mem_univ,
    ite_true, sum_div]
  refine sum_congr rfl fun a _ => ?_
  ring

theorem center_feasible (hR : 0 < (J : ℝ) * m) : feasible (center J m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j a b
    unfold center
    by_cases he : a = b
    · subst b; rfl
    · simp [he, Ne.symm he]
  · intro j v
    rw [center_form]
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hR.le
  · simp only [trace, center, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_div_cancel₀ _ hR.ne']

theorem region_nonempty (e : Fin r ≃ Coord J m) (hR : 0 < (J : ℝ) * m) :
    (region e).Nonempty :=
  ⟨compress e (center J m), compress_mem e (center_feasible hR)⟩

open MeasureTheory in
theorem envelope_density {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (h : Fin J → X → ℝ) (v : Fin J → X → Vec m) (hR : 0 < (J : ℝ) * m)
    (hh : ∀ j x, 0 ≤ h j x)
    (hi : ∀ j a b, Integrable (fun x => h j x * v j x a * v j x b) μ)
    (ho : ∀ j a b, (∫ x, h j x * v j x a * v j x b ∂μ) = if a = b then 1 else 0) :
    let b := fun x => envelope (fun j => h j x) (fun j => v j x) ((J : ℝ) * m)
    (∀ x, 0 ≤ b x) ∧ Integrable b μ ∧ (∫ x, b x ∂μ) = 1 := by
  have he : model h v (center J m) =
      fun x => envelope (fun j => h j x) (fun j => v j x) ((J : ℝ) * m) := by
    funext x
    simp only [model, center_form, envelope, sum_div, mul_div_assoc]
  have hd := model_density μ h v hh hi ho (center_feasible hR)
  rw [he] at hd
  exact hd

#print axioms envelope_density
#print axioms region_nonempty
#print axioms region_unit
#print axioms region_convex
#print axioms region_closed
#print axioms feature_norm
#print axioms model_dot
#print axioms coord_card
#print axioms compress_inner
#print axioms compress_norm

end
end GMM.Blocks
end PartSymmetric


/-! ## Reduction -/
section PartReduction





/-!
The deterministic link between the two stages. The estimator is Aout, supplied
on two fixed samples. Density coordinates are taken relative to the same b.
No randomness, cost bound, or existence of a Gaussian correction is inferred
by this theorem. See in particular hsingle, hcover, hcorr, hevent, and hopt.
-/

namespace GMM.Reduction
noncomputable section
open MeasureTheory Finset Matrix GMM.Fit GMM.Adaptive
open GMM.Composition (mix comparator_bound mix_integrable)
variable {X Y : Type*} [MeasurableSpace X] [PseudoMetricSpace Y]
variable {k r : ℕ}

omit [MeasurableSpace X] in
theorem score_barycenter (Z : X → V r) (a : Fin k → V r) (w : Fin k → ℝ) :
    score Z (∑ i, w i • a i) = mix w (fun i => score Z (a i)) := by
  funext x
  simp only [score, dotProduct, mix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-- A list of successful single-scale outputs plus a convex linear density
family with per-component correction bounds gives a comparator in that family.
Neither a component matching nor knowledge of the weights is needed by the fit. -/
theorem comparator_from_scales {L : ℕ}
    (b : Measure X) (g : Fin k → Y) (p : Fin k → X → ℝ) (w : Fin k → ℝ)
    (B C τ η : ℝ) (precision : ℕ → ℝ) (H : ℕ → List Y) (Z : X → V r) (K : Set (V r))
    (hk : 0 < k) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hip : ∀ i, Integrable (p i) b)
    (heta : 0 < η) (ht : τ = η / (2 * k)) (hkt : (k : ℝ) * τ ≤ 1)
    (hB : 0 < B) (hC : 0 ≤ C) (hscale : 6 * C ≤ B^5) (hL : 5 ≤ L)
    (hprec : ∀ j, target B (L : ℝ) j ≤ precision j)
    (hsingle : ∀ j, (2:ℝ)^j * τ ≤ 1 → ∀ h ∈ H j,
      ∃ i, dist (g i) h ≤ (precision j ^ 5)⁻¹)
    (hcover : ∀ j, (2:ℝ)^j * τ ≤ 1 → ∀ i, (2:ℝ)^j * τ ≤ w i →
      ∃ h ∈ H j, dist (g i) h ≤ (precision j ^ 5)⁻¹)
    (hK : Convex ℝ K) (hI : ∀ a ∈ K, Integrable (score Z a) b)
    (hcorr : ∀ i, ∀ h ∈ run k τ precision H, ∃ a ∈ K,
      tv b (p i) (score Z a) ≤ min 1 ((C * dist (g i) h)^L)) :
    ∃ A ∈ K, tv b (mix w p) (score Z A) ≤ η / 2 := by
  have htau : 0 < τ := by rw [ht]; positivity
  have hl : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  obtain ⟨_, hne, _, hnear⟩ := adaptive_references g w τ B (L : ℝ)
    precision H hw hsum htau hkt hB hl hprec hsingle hcover
  have hall (i : Fin k) : ∃ h ∈ run k τ precision H, τ ≤ w i →
      dist (g i) h ≤ 3 * (B^5)⁻¹ * (2 * τ / w i) ^ (5 / (L : ℝ)) := by
    by_cases hi : τ ≤ w i
    · obtain ⟨h, hh, he⟩ := hnear i hi
      exact ⟨h, hh, fun _ => he⟩
    · cases he : run k τ precision H with
      | nil => exact (hne he).elim
      | cons h hs => exact ⟨h, by simp, fun t => (hi t).elim⟩
  choose h hmem hdist using hall
  choose a ha herror using fun i => hcorr i (h i) (hmem i)
  refine ⟨∑ i, w i • a i, hK.sum_mem (fun i _ => hw i) hsum (fun i _ => ha i), ?_⟩
  rw [score_barycenter]
  exact comparator_bound b w (fun i => dist (g i) (h i)) p
    (fun i => score Z (a i)) hw (fun _ => dist_nonneg) hip (fun i => hI _ (ha i))
    hk heta ht hB hC hscale hL hdist herror

/-- Conditional TV guarantee for the fitted density, using the output of
comparator_from_scales. The comparator is not an algorithm input. -/
theorem accuracy_on_empirical_event {n m a r₀ : ℕ} {R ε η : ℝ}
    (b : Measure X) (p : X → ℝ) (Z : X → V r) (K : Set (V r))
    (z : Fin n → V r) (z' : Fin m → V r) (Aout : V r)
    (hr : 1 ≤ r) (hr' : r ≤ r₀) (he : 0 < ε) (heta : η = ε / (12 * r₀))
    (hR : η ≤ R) (hdim : (r : ℝ) ≤ R ^ 2) (ha : R ^ 3 < 2 ^ a * η)
    (hn : 0 < n) (hz : ∀ t j, |z t j| ≤ R)
    (hp : Integrable p b) (hZ : ∀ u, Measurable (score Z u))
    (hI : ∀ u ∈ K, Integrable (score Z u) b) (hunit : ∀ u ∈ K, u ⬝ᵥ u ≤ 1)
    (hpos : ∀ u ∈ K, ∀ x, 0 ≤ score Z u x)
    (hmass : ∀ u ∈ K, (∫ x, score Z u x ∂b) = 1)
    (hevent : Concentrated b p Z (empirical z) (labels z') η)
    (hcomp : ∃ A ∈ K, tv b p (score Z A) ≤ η / 2)
    (hout : Aout ∈ K)
    (hopt : let T := BasisData.select z (labels z') η (a * r)
            ∀ A ∈ K, ∀ d : ℝ, (∀ i, |A ⬝ᵥ T.column i - T.y i| ≤ d) →
              ∀ i, |Aout ⬝ᵥ T.column i - T.y i| ≤ d + η) :
    (∀ x, 0 ≤ score Z Aout x) ∧ Integrable (score Z Aout) b ∧
    (∫ x, score Z Aout x ∂b) = 1 ∧ tv b p (score Z Aout) ≤ ε := by
  obtain ⟨A,hA,hgood⟩ := hcomp
  have hr₀ : 0 < r₀ := by omega
  have hη : 0 < η := by rw [heta]; positivity
  have hc : tv b p (score Z A) ≤ η := by linarith
  refine ⟨hpos _ hout, hI _ hout, hmass _ hout, ?_⟩
  have hf := fit_from_samples hr hη hR hdim ha hn hz hp hZ (hI _ hA) (hI _ hout)
    (hunit _ hA) (hunit _ hout) hevent hc (hopt A hA)
  calc
    _ ≤ 12 * (r : ℝ) * η := hf
    _ ≤ 12 * (r₀ : ℝ) * η :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr') (by norm_num)) hη.le
    _ = ε := by rw [heta]; field_simp

end
end GMM.Reduction

#print axioms GMM.Reduction.comparator_from_scales
#print axioms GMM.Reduction.accuracy_on_empirical_event
end PartReduction


/-! ## Pipeline -/
section PartPipeline





/-!
The probabilistic and resource reduction. These are *conditional* results.
The input contains fixed empirical events and quantitative obligations on the two
stages. Neither the law of the observations nor the generation of the lists,
features, and fits is inferred by these reductions.
-/
namespace GMM.Pipeline
noncomputable section
open MeasureTheory Matrix GMM.Fit GMM.Adaptive GMM.Reduction
open GMM.Composition (mix mix_integrable)
open GMM.Dimension

variable {k d n m r a L : ℕ} {X Y Ω Ξ : Type*}
  [MeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- An instance of the two empirical arrays. The second array is used only
to produce the labels. The inputs may depend on the output of stage one. -/
structure Trial (X Y : Type*) [MeasurableSpace X] (Ξ : Type*) (k n m r : ℕ) where
  base : Measure X
  p : Fin k → X → ℝ
  H : ℕ → List Y
  Z : X → V r
  K : Set (V r)
  z : Ξ → Fin n → V r
  z' : Ξ → Fin m → V r
  output : Ξ → V r
  R : ℝ

/-- Deterministic requirements for a supplied trial, spelled out at the
level of single thresholds, componentwise corrections and empirical tests. -/
structure Conditions (T : Trial X Y Ξ k n m r)
    (g : Fin k → Y) (w : Fin k → ℝ) (prec : ℕ → ℝ) (τ η C : ℝ)
    (L a : ℕ) (F : Set Ξ) : Prop where
  intP : ∀ i, Integrable (T.p i) T.base
  sound : ∀ j, (2:ℝ)^j * τ ≤ 1 → ∀ h ∈ T.H j, ∃ i, dist (g i) h ≤ (prec j^5)⁻¹
  cover : ∀ j, (2:ℝ)^j * τ ≤ 1 → ∀ i, (2:ℝ)^j * τ ≤ w i →
    ∃ h ∈ T.H j, dist (g i) h ≤ (prec j^5)⁻¹
  convex : Convex ℝ T.K
  integrable : ∀ A ∈ T.K, Integrable (score T.Z A) T.base
  unitBall : ∀ A ∈ T.K, A ⬝ᵥ A ≤ 1
  nonnegative : ∀ A ∈ T.K, ∀ x, 0 ≤ score T.Z A x
  normalized : ∀ A ∈ T.K, (∫ x, score T.Z A x ∂T.base) = 1
  correction : ∀ i, ∀ h ∈ run k τ prec T.H, ∃ A ∈ T.K,
    tv T.base (T.p i) (score T.Z A) ≤ min 1 ((C * dist (g i) h)^L)
  measurable : ∀ u, Measurable (score T.Z u)
  radius : η ≤ T.R
  dimension : (r : ℝ) ≤ T.R^2
  budget : T.R^3 < 2^a * η
  bounded : ∀ t ∉ F, ∀ i j, |T.z t i j| ≤ T.R
  event : ∀ t ∉ F, Concentrated T.base (mix w T.p) T.Z
    (empirical (T.z t)) (labels (T.z' t)) η
  feasible : ∀ t ∉ F, T.output t ∈ T.K
  optimal : ∀ t ∉ F,
    let S := BasisData.select (T.z t) (labels (T.z' t)) η (a*r)
    ∀ A ∈ T.K, ∀ b : ℝ, (∀ i, |A ⬝ᵥ S.column i - S.y i| ≤ b) →
      ∀ i, |T.output t ⬝ᵥ S.column i - S.y i| ≤ b + η

def loss (T : Trial X Y Ξ k n m r) (w : Fin k → ℝ) (t : Ξ) : ℝ :=
  tv T.base (mix w T.p) (score T.Z (T.output t))

/-- TV accuracy on a product space with fresh second-stage randomness.
This reduction allows the dominating measure and linear model to vary with
the first stage. The conditions must be established separately. -/
theorem probability_reduction
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : Ω → Trial X Y Ξ k n m r) (g : Fin k → Y) (w : Fin k → ℝ)
    (prec : ℕ → ℝ) (S : Set Ω) (F : Ω → Set Ξ)
    {ε η τ B C : ℝ} {r₀ : ℕ}
    (he : 0 < ε) (he' : ε ≤ 1) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hr : 1 ≤ r) (hr' : r ≤ r₀) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hη : η = ε / (12*r₀)) (hτ : τ = η / (2*k))
    (hB : 0 < B) (hC : 0 ≤ C) (hscale : 6 * C ≤ B^5) (hL : 5 ≤ L)
    (hprec : ∀ j, target B (L : ℝ) j ≤ prec j)
    (hs : MeasurableSet S)
    (hmeas : MeasurableSet {p : Ω × Ξ | ε < loss (T p.1) w p.2})
    (h₁ : μ.real S ≤ 3/100) (h₂ : ∀ ω ∉ S, ν.real (F ω) ≤ 5/100)
    (hc : ∀ ω ∉ S, Conditions (T ω) g w prec τ η C L a (F ω)) :
    9/10 ≤ (μ.prod ν).real {p : Ω × Ξ | loss (T p.1) w p.2 ≤ ε} := by
  have hr₀ : (1:ℝ) ≤ r₀ := by exact_mod_cast (le_trans hr hr')
  have hkp : (0:ℝ) < k := by exact_mod_cast hk
  have hηp : 0 < η := by rw [hη]; positivity
  have hηu : η ≤ 1 := by rw [hη, div_le_iff₀ (by linarith)]; linarith
  have hkt : (k:ℝ) * τ ≤ 1 := by
    rw [hτ, show (k:ℝ) * (η/(2*k)) = η/2 by field_simp]
    linarith
  refine Success.accuracy μ ν (fun ω => loss (T ω) w) S F hs hmeas h₁ h₂ ?_
  intro ω hω t ht
  have h := hc ω hω
  have hcomp := comparator_from_scales (T ω).base g (T ω).p w B C τ η prec
    (T ω).H (T ω).Z (T ω).K hk hw hsum h.intP hηp hτ hkt hB hC hscale hL
    hprec h.sound h.cover h.convex h.integrable h.correction
  have hfit := accuracy_on_empirical_event (T ω).base (mix w (T ω).p) (T ω).Z
    (T ω).K ((T ω).z t) ((T ω).z' t) ((T ω).output t) hr hr' he hη h.radius
    h.dimension h.budget hn (h.bounded t ht) (mix_integrable _ _ _ h.intP)
    h.measurable h.integrable h.unitBall h.nonnegative h.normalized
    (h.event t ht) hcomp (h.feasible t ht) (h.optimal t ht)
  exact hfit.2.2.2

/-- Substitute the actual feature count and accuracy choices into the two
stage bounds. Choosing B = C₁ d k makes the displayed exponents linear in k
for an absolute h. This is not an operation count for either subroutine. -/
theorem cost_reduction {B h : ℕ} {ε η τ n₁ n₂ t₁ t₂ : ℝ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hb : 20001*d*k ≤ B)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hη : η = ε / (12 * coordinates d k)) (hτ : τ = η / (2 * k))
    (s₁ : n₁ ≤ ((B:ℝ)^k)^h * (1/τ)^2)
    (s₂ : n₂ ≤ ((B:ℝ)^k)^h * (1/η)^2)
    (op₁ : t₁ ≤ ((B:ℝ)^k)^h * (1/τ)^2 * Real.log (2/τ))
    (op₂ : t₂ ≤ ((B:ℝ)^k)^h * (1/η)^2 * Real.log (2/η)) :
    n₁ + n₂ ≤ (B:ℝ)^(k*(h+80007)) * (1/ε)^2 ∧
    t₁ + t₂ ≤ (B:ℝ)^(k*(h+120010)) * (1/ε)^2 * Real.log (2/ε) := by
  have hprod : 20001*k ≤ B := by
    have hh : 20001*1*k ≤ 20001*d*k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left _ hd)
    exact hh.trans hb
  have hB : 1 ≤ B := by omega
  have hpk : B ≤ B^k := by simpa using Nat.pow_le_pow_right hB hk
  have hu : 24 ≤ (B:ℝ)^k := by exact_mod_cast (show 24 ≤ B^k by omega)
  have hk' : (k:ℝ) ≤ (B:ℝ)^k := by exact_mod_cast (show k ≤ B^k by omega)
  have hcoords : (coordinates d k:ℝ) ≤ ((B:ℝ)^k)^40001 := by
    exact_mod_cast coords_le hd hk hb
  have hc := Cost.two_stage (p := 40001) (h := h) he he' hu
    (by exact_mod_cast hk) hk' (by exact_mod_cast coords_pos (d := d) hk)
    hcoords hη hτ s₁ s₂ op₁ op₂
  rw [pow_mul (B:ℝ) k (h+80007), pow_mul (B:ℝ) k (h+120010)]
  exact hc

end
end GMM.Pipeline
#print axioms GMM.Pipeline.probability_reduction
#print axioms GMM.Pipeline.cost_reduction
end PartPipeline


/-! ## StageCost -/
section PartStageCost



/-!
# Charging single-threshold operations to the adaptive schedule

The natural numbers q and D represent the fixed overhead exponent and the
fixed power of the logarithm in the single-threshold estimate. Each ordered
pair of candidates may also be charged B^(q*k) operations. We bound both
costs, with no probability assumptions, even when some calls fail.
-/

noncomputable section
open Finset GMM.Adaptive
namespace GMM.Schedule

/-- A fixed power of a logarithm can be absorbed by one power of x. -/
theorem log_pow_linear {x B : ℝ} {D : ℕ} (hx : 1 ≤ x) (hB : (D:ℝ) + 1 ≤ B) :
    (1 + Real.log x)^D ≤ B^D * x := by
  by_cases hD : D = 0
  · simpa [hD] using hx
  have hd : 0 < (D:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hD)
  have hp : 0 < x := by linarith
  have hy : 1 ≤ x^(1/(D:ℝ)) := Real.one_le_rpow hx (by positivity)
  have hlog := Real.log_le_sub_one_of_pos (show 0 < x^(1/(D:ℝ)) by positivity)
  rw [Real.log_rpow hp] at hlog
  have hlin := mul_le_mul_of_nonneg_left hlog hd.le
  rw [← mul_assoc, show (D:ℝ) * (1/(D:ℝ)) = 1 by field_simp, one_mul] at hlin
  have hh : 1 + Real.log x ≤ B * x^(1/(D:ℝ)) := by
    linarith [mul_le_mul_of_nonneg_right hB (by linarith : 0 ≤ x^(1/(D:ℝ)))]
  refine (pow_le_pow_left₀ (by linarith [Real.log_nonneg hx]) hh D).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hp.le, div_mul_cancel₀ _ hd.ne', Real.rpow_one]

theorem log_ratio {τ B b L : ℝ} {j : ℕ}
    (ht : 0 < τ) (ht' : τ ≤ 1) (hB : 1 ≤ B) (hL : 1 ≤ L)
    (hb₀ : 0 < b) (hb : b ≤ (2*B) * ((2:ℝ)^j) ^ (1/L)) :
    1 + Real.log (b / threshold τ j) ≤ 3 * B * Real.log (2/τ) := by
  have hp : 0 < B := by linarith
  have hj : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have hr : ((2:ℝ)^j) ^ (1/L) ≤ (2:ℝ)^j :=
    (Real.rpow_le_rpow_of_exponent_le hj
      (show 1/L ≤ 1 by rw [div_le_iff₀ (by linarith : 0 < L)]; linarith)).trans_eq
      (Real.rpow_one _)
  have hdiv : b / threshold τ j ≤ B * (2/τ) := by
    apply (div_le_iff₀ (by unfold threshold; positivity)).mpr
    refine (hb.trans (mul_le_mul_of_nonneg_left hr (by positivity))).trans_eq ?_
    unfold threshold
    field_simp
  have hm := Real.log_le_log (by unfold threshold; positivity) hdiv
  rw [Real.log_mul hp.ne' (by positivity)] at hm
  have hl := GMM.Cost.log_lower ht ht'
  linarith [Real.log_le_sub_one_of_pos hp, mul_le_mul_of_nonneg_left hl hp.le,
    mul_le_mul_of_nonneg_right hB (by linarith : 0 ≤ Real.log (2/τ))]

/-- The pilot/search term can be charged directly to the rounded batch. -/
theorem search_le {τ B b L : ℝ} {j k D : ℕ}
    (ht : 0 < τ) (hj : threshold τ j ≤ 1) (hB : 404 ≤ B)
    (hD : (D:ℝ)+1 ≤ B) (hk : 1 ≤ k) (hL : 15 ≤ L) (hb₀ : B ≤ b)
    (hb : b ≤ (2*B) * ((2:ℝ)^j) ^ (1/L)) :
    b^12 / threshold τ j * (1 + Real.log (b / threshold τ j))^D ≤
      B^D * (batch B τ k j : ℝ) := by
  have hw : 0 < threshold τ j := by unfold threshold; positivity
  have hx : 1 ≤ b / threshold τ j := (le_div_iff₀ hw).mpr (by linarith)
  have hb' : 0 < b := by linarith
  have hB' : 0 < B := by linarith
  have hpow : b^13 ≤ B^(7000*k) * (2:ℝ)^j := by
    have hh := precision_bound (C := 1) (by linarith : 2 ≤ B) hk
      (by norm_num) (by linarith) hL hb'.le hb
    linarith [pow_le_pow_right₀ (by linarith : 1 ≤ b) (by decide : 13 ≤ 15),
      pow_nonneg hb'.le 15]
  calc
    _ ≤ b^12 / threshold τ j * (B^D * (b / threshold τ j)) :=
      mul_le_mul_of_nonneg_left (log_pow_linear hx hD) (by positivity)
    _ = B^D * (b^13 / (threshold τ j)^2) := by ring
    _ ≤ B^D * ((B^(7000*k) * (2:ℝ)^j) / (threshold τ j)^2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow (sq_nonneg _)) (by positivity)
    _ = B^D * (cost B τ k * rate j) := by
      unfold cost threshold
      rw [rate_eq]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)

/-- A deliberately coarse bound suffices for quadratic pair comparisons. -/
theorem pairs_le {τ B : ℝ} {k : ℕ} (ht : 0 < τ) (hk : 1 ≤ k)
    (hkB : (k:ℝ) ≤ B) :
    ((k:ℝ) * scales τ)^2 ≤ B^(7001*k) / τ^2 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hB : 1 ≤ B := hk'.trans hkB
  have hcount : (scales τ:ℝ) ≤ 1 / τ := by
    cases h : scales τ with
    | zero => rw [Nat.cast_zero]; positivity
    | succ n =>
      have hj : n < scales τ := by omega
      have hh : (2:ℝ)^n ≤ 1/τ := (le_div_iff₀ ht).mpr ((mem_scales ht).mp hj)
      have hn : (n:ℝ) + 1 ≤ (2:ℝ)^n := by
        clear hh hj h
        induction n with
        | zero => norm_num
        | succ m ih =>
          rw [pow_succ]
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) m]
      simpa using hn.trans hh
  rw [mul_pow]
  have h₁ : (k:ℝ)^2 ≤ B^(7001*k) :=
    (pow_le_pow_left₀ (by positivity) hkB 2).trans (pow_le_pow_right₀ hB (by omega))
  exact (mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) hcount 2)
    (sq_nonneg _) (by positivity)).trans_eq (by rw [div_pow, one_pow, ← mul_div_assoc, mul_one])

theorem pool_size {X : Type*} {τ : ℝ} {b : ℕ → ℝ} {H : ℕ → List X} {k : ℕ}
    (h : ∀ j < scales τ, (H j).length ≤ k) :
    (pool τ b H).length ≤ k * scales τ := by
  let f := fun j => (H j).map (fun x => (x, (b j ^ 5)⁻¹))
  suffices ∀ m : ℕ, m ≤ scales τ → ((List.range m).flatMap f).length ≤ k * m from
    this _ le_rfl
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.flatMap_append, List.length_append, Nat.mul_succ]
    exact Nat.add_le_add (ih (by omega)) (by simpa [f] using h m hm)

/-- The cost formula for one call specialized to the actual schedule. -/
def singleWork (B τ L : ℝ) (k q D j : ℕ) : ℝ :=
  let b := precision B L j
  let w := threshold τ j
  let ℓ := 1 + Real.log (b/w)
  B^(q*k) * ((batch B τ k j : ℝ) * ℓ + b^12 / w * ℓ^D)

theorem scan_le {τ B L : ℝ} {k q D j : ℕ}
    (ht : 0 < τ) (ht' : τ ≤ 1) (hB : 404 ≤ B) (hD : (D:ℝ)+1 ≤ B)
    (hk : 1 ≤ k) (hL : 15 ≤ L) (hj : threshold τ j ≤ 1) :
    singleWork B τ L k q D j ≤
      (B^(q*k) * (3 * B * Real.log (2/τ) + B^D)) * (batch B τ k j : ℝ) := by
  have hB' : 0 < B := by linarith
  have hL' : 0 < L := by linarith
  have hs := target_dyadic (by linarith : 1 ≤ B) hL' j
  have hlo : B ≤ precision B L j := (target_ge hB' hL' j).trans hs.1
  have hhi : precision B L j ≤ (2*B) * ((2:ℝ)^j) ^ (1 / L) := by
    rw [mul_assoc]
    exact hs.2.le
  have ha := log_ratio ht ht' (by linarith : 1 ≤ B) (by linarith : 1 ≤ L)
    (hB'.trans_le hlo) hhi
  have hb := search_le ht hj hB hD hk hL hlo hhi
  rw [mul_assoc, add_mul, mul_comm (3 * B * Real.log (2/τ))]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)) hb) (by positivity)

theorem factor_le {B ℓ : ℝ} {D : ℕ} (hB : 404 ≤ B) (hl : 1/2 ≤ ℓ) :
    3 * B * ℓ + B^D + 1 ≤ B^(D+2) * ℓ := by
  have hB' : 1 ≤ B := by linarith
  have hD : 1 ≤ B^D := one_le_pow₀ hB'
  have hd : B ≤ B^(D+1) := by rw [pow_succ]; exact le_mul_of_one_le_left (by linarith) hD
  have he : B^D ≤ B^(D+1) := pow_le_pow_right₀ hB' (by omega)
  have hl' : 0 ≤ ℓ := by linarith
  have hpos : 0 ≤ B^(D+1) * ℓ := mul_nonneg (by linarith) hl'
  rw [pow_succ B (D+1)]
  linarith [mul_le_mul_of_nonneg_right hd hl',
    mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ B^(D+1)),
    mul_le_mul_of_nonneg_right hB hpos]

/-- The aggregate schedule cost includes the squared size of the actual pool.
The hypotheses on pilots, operations and output lengths are per call. -/
theorem stage_resources {X : Type*} {τ B L C t : ℝ} {k q D : ℕ}
    (H : ℕ → List X) (p : ℕ → ℕ) (op : ℕ → ℝ)
    (ht : 0 < τ) (ht' : τ ≤ 1) (hB : 404 ≤ B) (hD : (D:ℝ)+1 ≤ B)
    (hk : 1 ≤ k) (hkB : (k:ℝ) ≤ B) (hL : 15 ≤ L) (hC : 0 ≤ C) (hCB : 100*C ≤ B)
    (hsize : ∀ j < scales τ, (H j).length ≤ k)
    (hp : ∀ j < scales τ, (p j : ℝ) ≤ C * precision B L j^14 /
      threshold τ j * (1 + Real.log (precision B L j / threshold τ j))^2)
    (hop : ∀ j < scales τ, op j ≤ singleWork B τ L k q D j)
    (hpr : t ≤ B^(q*k) * ((pool τ (precision B L) H).length : ℝ)^2) :
    (∑ j ∈ range (scales τ), ((batch B τ k j : ℝ) + p j)) ≤
      (B^k)^(q+D+7003) * (1/τ)^2 ∧
    (∑ j ∈ range (scales τ), op j) + t ≤
      (B^k)^(q+D+7003) * (1/τ)^2 * Real.log (2/τ) := by
  have hB' : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hL' : 0 < L := by linarith
  have hlast (j : ℕ) (hj : j < scales τ) : threshold τ j ≤ 1 := (mem_scales ht).mp hj
  let N := B^(7001*k) / τ^2
  have hn : (∑ j ∈ range (scales τ), ((batch B τ k j : ℝ) + p j)) ≤ N := by
    refine samples (precision B L) p (by linarith) hk hC hCB hL ht hlast ?_ ?_ hp
    · intro j _
      exact (target_ge hB' hL' j).trans (target_dyadic hB1 hL' j).1
    · intro j _
      rw [mul_assoc]
      exact (target_dyadic hB1 hL' j).2.le
  have hN : 0 ≤ N := by unfold N; positivity
  have he : B^(q*k) * B^(D+2) * N ≤ (B^k)^(q+D+7003) * (1/τ)^2 := by
    unfold N
    rw [← mul_div_assoc, ← pow_add, ← pow_add, ← pow_mul, div_pow, one_pow,
        ← mul_div_assoc, mul_one]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_right₀ hB1
    have hdk : D ≤ k*D := by simpa using Nat.mul_le_mul_right D hk
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm k q]
    omega
  constructor
  · exact hn.trans ((le_mul_of_one_le_left hN
      (show 1 ≤ B^(q*k) * B^(D+2) by rw [← pow_add]; exact one_le_pow₀ hB1)).trans he)
  let ℓ := Real.log (2/τ)
  have hl : 1/2 ≤ ℓ := GMM.Cost.log_lower ht ht'
  have hl' : 0 ≤ ℓ := by linarith
  let A := B^(q*k) * (3 * B * ℓ + B^D)
  have hA : 0 ≤ A := by unfold A; positivity
  have hs : (∑ j ∈ range (scales τ), op j) ≤ A * N := by
    have hh (j : ℕ) (hj : j ∈ range (scales τ)) :
        op j ≤ A * ((batch B τ k j : ℝ) + p j) := by
      have hj' := mem_range.mp hj
      exact ((hop j hj').trans (scan_le ht ht' hB hD hk hL (hlast j hj'))).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg _)) hA)
    exact (sum_le_sum hh).trans (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hn hA)
  have hpairs : t ≤ B^(q*k) * N := by
    have hlen : ((pool τ (precision B L) H).length : ℝ) ≤ (k:ℝ) * scales τ := by
      exact_mod_cast pool_size (b := precision B L) hsize
    exact hpr.trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) hlen 2).trans (pairs_le ht hk hkB)) (by positivity))
  calc
    _ ≤ A * N + B^(q*k) * N := add_le_add hs hpairs
    _ = B^(q*k) * (3 * B * ℓ + B^D + 1) * N := by unfold A; ring
    _ ≤ B^(q*k) * (B^(D+2) * ℓ) * N := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (factor_le hB hl) (by positivity)) hN
    _ = B^(q*k) * B^(D+2) * N * ℓ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he hl'

end GMM.Schedule
#print axioms GMM.Schedule.stage_resources
end

noncomputable section
namespace GMM.Pipeline
open GMM.Schedule GMM.Adaptive GMM.Dimension Finset

/-- The adaptive-stage assumptions in cost_reduction are discharged by
single-threshold estimates and the cost of pairwise pruning. The fitting
stage still supplies its own sample and operation bounds. -/
theorem cost_from_thresholds {X : Type*} {d k B q D : ℕ} {ε η τ C n₂ t t₂ : ℝ}
    (H : ℕ → List X) (p : ℕ → ℕ) (op : ℕ → ℝ)
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hb : 20001*d*k ≤ B) (hD : D+1 ≤ B)
    (he : 0 < ε) (he' : ε ≤ 1) (hC : 0 ≤ C) (hCB : 100*C ≤ B)
    (hη : η = ε / (12 * coordinates d k)) (hτ : τ = η / (2 * k))
    (hsize : ∀ j < scales τ, (H j).length ≤ k)
    (hp : ∀ j < scales τ, (p j : ℝ) ≤ C * precision B (10000*k) j^14 /
      threshold τ j * (1 + Real.log (precision B (10000*k) j / threshold τ j))^2)
    (hop : ∀ j < scales τ, op j ≤ singleWork B τ (10000*k) k q D j)
    (hpr : t ≤ (B:ℝ)^(q*k) * ((pool τ (precision B (10000*k)) H).length : ℝ)^2)
    (s₂ : n₂ ≤ ((B:ℝ)^k)^(q+D+7003) * (1/η)^2)
    (op₂ : t₂ ≤ ((B:ℝ)^k)^(q+D+7003) * (1/η)^2 * Real.log (2/η)) :
    (∑ j ∈ range (scales τ), ((batch B τ k j : ℝ) + p j)) + n₂ ≤
      (B:ℝ)^(k*(q+D+7003+80007)) * (1/ε)^2 ∧
    ((∑ j ∈ range (scales τ), op j) + t) + t₂ ≤
      (B:ℝ)^(k*(q+D+7003+120010)) * (1/ε)^2 * Real.log (2/ε) := by
  have hprod : 20001*1*k ≤ B := (Nat.mul_le_mul_right k (Nat.mul_le_mul_left _ hd)).trans hb
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hr : (1:ℝ) ≤ coordinates d k := by exact_mod_cast coords_pos (d := d) hk
  have hηp : 0 < η := by rw [hη]; positivity
  have hηu : η ≤ 1 := by rw [hη, div_le_iff₀ (by linarith)]; linarith
  have ht : 0 < τ := by rw [hτ]; positivity
  have ht' : τ ≤ 1 := by rw [hτ, div_le_iff₀ (by linarith)]; linarith
  have ha := stage_resources (B := B) (D := D) (L := 10000*(k:ℝ)) (q := q)
    H p op ht ht' (by exact_mod_cast (show 404 ≤ B by omega)) (by exact_mod_cast hD)
    hk (by exact_mod_cast (show k ≤ B by omega)) (by linarith) hC hCB hsize hp hop hpr
  exact cost_reduction (h := q+D+7003) hd hk hb he he' hη hτ ha.1 s₂ ha.2 op₂

end GMM.Pipeline
#print axioms GMM.Pipeline.cost_from_thresholds
end
end PartStageCost


/-! ## TreeCost -/
section PartTreeCost



/-!
# From node counts to single-threshold bounds

The paper's depth cap and pilot batch are rounded up exactly. A bound
for a single node suffices to account for every level, including a failed
search. B denotes the precision of this call. A is the base precision.
-/

noncomputable section
namespace GMM.TreeCost

def ratio (B w : ℝ) (d : ℕ) := (2 * (B^3/w))^d / (w^5/B^40)
def depth (B w : ℝ) (d k : ℕ) := 1 + k * (1 + ⌈Real.logb 2 (ratio B w d)⌉₊)
def nodes (B w : ℝ) (d k : ℕ) := k * depth B w d k
def pilots (B w : ℝ) := ⌈B^12 * (1 + (⌈Real.logb 2 (1/w)⌉₊ : ℝ)) / w⌉₊
def factor (B w : ℝ) := 1 + Real.log (B/w)

theorem factor_one {B w : ℝ} (hB : 1 ≤ B) (hw : 0 < w) (hu : w ≤ 1) :
    1 ≤ factor B w := by
  have hx : 1 ≤ B/w := (le_div_iff₀ hw).mpr (by linarith)
  exact le_add_of_nonneg_right (Real.log_nonneg hx)

theorem ceil_log {x : ℝ} (hx : 0 ≤ Real.log x) :
    (⌈Real.logb 2 x⌉₊ : ℝ) ≤ 2 * Real.log x + 1 := by
  have htwo : 1/2 ≤ Real.log 2 := by
    simpa using GMM.Cost.log_lower (by norm_num : (0:ℝ) < 1) le_rfl
  have hp : 0 < Real.log 2 := by linarith
  have hn : 0 ≤ Real.logb 2 x := div_nonneg hx hp.le
  have hl : Real.logb 2 x ≤ 2 * Real.log x := by
    change Real.log x / Real.log 2 ≤ _
    rw [div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_right htwo hx]
  exact (Nat.ceil_lt_add_one hn).le.trans (by linarith)

theorem log_ratio {B w : ℝ} {d : ℕ}
    (hB : 1 ≤ B) (hw : 0 < w) (hu : w ≤ 1) (hd : 1 ≤ d) :
    0 ≤ Real.log (ratio B w d) ∧ Real.log (ratio B w d) ≤ 43 * d * factor B w := by
  have hp : 0 < B := by linarith
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hl := Real.log_nonneg hB
  have hw' := Real.log_nonpos hw.le hu
  have h₂ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have h₂' := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have ha := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) d)
  have hb := mul_le_mul_of_nonneg_right hd' hl
  have hc := mul_le_mul_of_nonneg_right hd' (neg_nonneg.mpr hw')
  have hx := mul_le_mul_of_nonneg_left h₂' (Nat.cast_nonneg (α := ℝ) d)
  unfold ratio factor
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) hw.ne',
    Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_div hp.ne' hw.ne']
  push_cast
  constructor <;> linarith

theorem nodes_le {B w : ℝ} {d k : ℕ}
    (hB : 1 ≤ B) (hw : 0 < w) (hu : w ≤ 1) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    (nodes B w d k : ℝ) ≤ 89 * k^2 * d * factor B w := by
  obtain ⟨h₀,h₁⟩ := log_ratio hB hw hu hd
  have hf := factor_one hB hw hu
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hdf : 1 ≤ (d:ℝ) * factor B w :=
    hd'.trans (le_mul_of_one_le_right (by positivity) hf)
  have hlog : 1 + (⌈Real.logb 2 (ratio B w d)⌉₊ : ℝ) ≤ 88 * (d:ℝ) * factor B w := by
    linarith [ceil_log h₀]
  have hdep : (depth B w d k : ℝ) ≤ 89 * k * d * factor B w := by
    unfold depth
    push_cast
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left hdf (Nat.cast_nonneg (α := ℝ) k)]
  unfold nodes
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left hdep (by positivity : 0 ≤ (k:ℝ))).trans_eq (by ring)

theorem pilots_le {B w : ℝ} (hB : 1 ≤ B) (hw : 0 < w) (hu : w ≤ 1) :
    (pilots B w : ℝ) ≤ 3 * (B^12 / w) * factor B w := by
  have hp : 0 < B := by linarith
  have hf := factor_one hB hw hu
  have hg : 0 ≤ Real.log (1/w) := Real.log_nonneg ((le_div_iff₀ hw).mpr (by linarith))
  have hlog : 1 + (⌈Real.logb 2 (1/w)⌉₊ : ℝ) ≤ 2 * factor B w := by
    have hh := Real.log_le_log (by positivity : 0 < 1/w)
      (div_le_div_of_nonneg_right hB hw.le)
    unfold factor
    linarith [ceil_log hg]
  have hdiv : 1 ≤ B^12 / w := (le_div_iff₀ hw).mpr (by
    rw [one_mul]
    exact hu.trans (one_le_pow₀ hB))
  have hscale := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ B^12 / w)
  unfold pilots
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  rw [mul_div_right_comm]
  linarith [mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ B^12 / w)]

/-- The cap protects the sample count on every outcome of the calls. -/
theorem total_pilots {B w : ℝ} {d k : ℕ}
    (hB : 1 ≤ B) (hw : 0 < w) (hu : w ≤ 1) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hdk : (d:ℝ) * k ≤ B) :
    (nodes B w d k : ℝ) * pilots B w ≤ 267 * B^14 / w * (1 + Real.log (B/w))^2 := by
  have hp : 0 < B := by linarith
  have hf : 0 < factor B w := zero_lt_one.trans_le (factor_one hB hw hu)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hkB : (k:ℝ) ≤ B := (le_mul_of_one_le_left (by positivity) hd').trans hdk
  have hh : (k:ℝ)^2 * d ≤ B^2 := by
    calc
      _ = k * ((d:ℝ) * k) := by ring
      _ ≤ B * B := mul_le_mul hkB hdk (by positivity) hp.le
      _ = _ := by ring
  calc
    _ ≤ (89 * k^2 * d * factor B w) * (3 * (B^12 / w) * factor B w) :=
      mul_le_mul (nodes_le hB hw hu hd hk) (pilots_le hB hw hu) (by positivity) (by positivity)
    _ = ((k:ℝ)^2 * d) * (267 * B^12 / w * (factor B w)^2) := by ring
    _ ≤ B^2 * (267 * B^12 / w * (factor B w)^2) :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by unfold factor; ring

end GMM.TreeCost
#print axioms GMM.TreeCost.total_pilots
end

noncomputable section
namespace GMM.TreeCost

theorem nodes_base {A B w : ℝ} {d k : ℕ}
    (hB : 1 ≤ B) (hw : 0 < w) (hu : w ≤ 1) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hdk : (d:ℝ) * k ≤ A) :
    (nodes B w d k : ℝ) ≤ 89 * A^2 * factor B w := by
  have hf : 0 < factor B w := zero_lt_one.trans_le (factor_one hB hw hu)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hkA : (k:ℝ) ≤ A := (le_mul_of_one_le_left (by positivity) hd').trans hdk
  have hh : (k:ℝ)^2 * d ≤ A^2 := by
    calc
      _ = (k:ℝ) * ((d:ℝ) * k) := by ring
      _ ≤ A * A := mul_le_mul hkA hdk (by positivity) ((Nat.cast_nonneg _).trans hkA)
      _ = _ := by ring
  apply (nodes_le hB hw hu hd hk).trans
  rw [mul_assoc 89]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) hf.le

/-- The additive failure allowance for the shared batch is handled separately.
Here C controls only the pilot failure at a visited node. -/
theorem failure {B w C : ℝ} {d k : ℕ}
    (hB : 1 ≤ B) (hw : 0 < w) (hu : w ≤ 1) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hdk : (d:ℝ) * k ≤ B) (hC : 0 ≤ C) :
    (nodes B w d k : ℝ) * (C * w^3 / B^14 + w^3 / B^15) ≤ 89 * (C+1) * w^2 / B^7 := by
  have hp : 0 < B := by linarith
  have hf : factor B w ≤ B / w := by
    unfold factor
    linarith [Real.log_le_sub_one_of_pos (show 0 < B/w by positivity)]
  have hn := (nodes_base hB hw hu hd hk hdk).trans
    (mul_le_mul_of_nonneg_left hf (by positivity))
  have he : C * w^3 / B^14 + w^3 / B^15 ≤ (C+1) * w^3 / B^14 := by
    rw [add_mul, one_mul, add_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hB (by decide)))
  calc
    _ ≤ 89 * B^2 * (B/w) * ((C+1) * w^3 / B^14) :=
      mul_le_mul hn he (by positivity) (by positivity)
    _ = 89 * (C+1) * w^2 / B^11 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hB (by decide))

end GMM.TreeCost
#print axioms GMM.TreeCost.failure
end

noncomputable section
namespace GMM.TreeCost
open GMM.Schedule GMM.Adaptive

/-- The batch is scanned once at each node. Additional calls and checks
are charged a fixed power of the logarithm. -/
def nodeWork (A B w : ℝ) (k n s D : ℕ) :=
  A^(s*k) * ((n:ℝ) + pilots B w + (factor B w)^D)

theorem node_factor {B w : ℝ} (hB : 1 ≤ B) (hw : 0 < w) (hu : w ≤ 1)
    (n D : ℕ) :
    factor B w * ((n:ℝ) + pilots B w + (factor B w)^D) ≤
      4 * ((n:ℝ) * factor B w + B^12 / w * (factor B w)^(D+2)) := by
  have hf := factor_one hB hw hu
  have hf' : 0 < factor B w := by linarith
  have hp : 0 < B := by linarith
  have hP : 1 ≤ B^12 / w := (le_div_iff₀ hw).mpr (by
    rw [one_mul]
    exact hu.trans (one_le_pow₀ hB))
  have hx : factor B w * pilots B w ≤ 3 * (B^12/w) * (factor B w)^(D+2) := by
    calc
      _ ≤ factor B w * (3 * (B^12/w) * factor B w) :=
        mul_le_mul_of_nonneg_left (pilots_le hB hw hu) hf'.le
      _ = 3 * (B^12/w) * (factor B w)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hf (by omega)) (by positivity)
  have hy : factor B w * (factor B w)^D ≤ B^12 / w * (factor B w)^(D+2) := by
    rw [mul_comm (factor B w), ← pow_succ]
    exact (pow_le_pow_right₀ hf (by omega : D+1 ≤ D+2)).trans
      (le_mul_of_one_le_left (by positivity) hP)
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hf'.le]

theorem total_work {A B w : ℝ} {d k n s D q : ℕ}
    (hA : 404 ≤ A) (hB : 1 ≤ B) (hw : 0 < w) (hu : w ≤ 1) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hdk : (d:ℝ) * k ≤ A) (hq : s + 3 ≤ q) :
    (nodes B w d k : ℝ) * nodeWork A B w k n s D ≤
      A^(q*k) * ((n:ℝ) * factor B w + B^12 / w * (factor B w)^(D+2)) := by
  have hAp : 0 < A := by linarith
  have hBp : 0 < B := by linarith
  have hf : 0 < factor B w := zero_lt_one.trans_le (factor_one hB hw hu)
  have hpow : 89 * A^2 * A^(s*k) * 4 ≤ A^(q*k) := by
    have hq' := Nat.mul_le_mul_right k hq
    rw [Nat.add_mul] at hq'
    calc
      _ = 356 * A^2 * A^(s*k) := by ring
      _ ≤ A * A^2 * A^(s*k) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg A))
          (by positivity)
      _ = A^(3+s*k) := by rw [pow_add]; ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  unfold nodeWork
  apply (mul_le_mul_of_nonneg_right (nodes_base hB hw hu hd hk hdk) (by positivity)).trans
  let F := (n:ℝ) * factor B w + B^12 / w * (factor B w)^(D+2)
  calc
    _ = (89 * A^2 * A^(s*k)) * (factor B w * ((n:ℝ) + pilots B w + (factor B w)^D)) := by ring
    _ ≤ (89 * A^2 * A^(s*k)) * (4 * F) :=
      mul_le_mul_of_nonneg_left (node_factor hB hw hu n D) (by positivity)
    _ = (89 * A^2 * A^(s*k) * 4) * F := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by unfold F; positivity)

end GMM.TreeCost
#print axioms GMM.TreeCost.total_work
end

noncomputable section
namespace GMM.TreeCost
open GMM.Schedule GMM.Adaptive

/-- Specialization to a call on the dyadic schedule. The count bounds are
for the maximum number of nodes even if the call terminates early. -/
theorem at_scale {A τ L C t : ℝ} {d k s D q j p : ℕ}
    (hA : 404 ≤ A) (ht : 0 < τ) (hL : 0 < L) (hj : j < scales τ)
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hdk : (d:ℝ) * k ≤ A) (hq : s + 3 ≤ q) (hC : 267 ≤ C)
    (hp : (p:ℝ) ≤ (nodes (precision A L j) (threshold τ j) d k : ℝ) *
      pilots (precision A L j) (threshold τ j))
    (hop : t ≤ (nodes (precision A L j) (threshold τ j) d k : ℝ) *
      nodeWork A (precision A L j) (threshold τ j) k (batch A τ k j) s D) :
    (p:ℝ) ≤ C * precision A L j^14 / threshold τ j *
      (1 + Real.log (precision A L j / threshold τ j))^2 ∧
    t ≤ singleWork A τ L k q (D+2) j := by
  have ha : 1 ≤ A := by linarith
  have hb : A ≤ precision A L j :=
    (target_ge (by linarith : 0 < A) hL j).trans (target_dyadic ha hL j).1
  have hw : 0 < threshold τ j := by unfold threshold; positivity
  have hu : threshold τ j ≤ 1 := (mem_scales ht).mp hj
  refine ⟨(hp.trans (total_pilots (ha.trans hb) hw hu hd hk (hdk.trans hb))).trans ?_,
    hop.trans (total_work hA (ha.trans hb) hw hu hd hk hdk hq)⟩
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (by positivity)) hw.le) (sq_nonneg _)

end GMM.TreeCost
#print axioms GMM.TreeCost.at_scale
end
end PartTreeCost


/-! ## TreeEvent -/
section PartTreeEvent




/-! Joining finite tree enumeration to the probabilistic schedule.
Node failure events can be dependent, including through a shared batch.
The index of a node is its position in the capped traversal. -/
namespace GMM.TreeEvent
noncomputable section
open MeasureTheory Finset GMM.Tree GMM.Adaptive GMM.Schedule GMM.TreeCost
variable {Ω W Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace W] [PseudoMetricSpace Y]
  {k d : ℕ} {B w C c ξ : ℝ}

structure Call (W Y : Type*) (k : ℕ) where
  tree : Search (Fin k) (Finset W) W
  count : ℕ
  runs : List (Finset W) → Fin count → Finset W
  emit : List (Finset W) → Y

def initial (d : ℕ) (B w : ℝ) := (2 * (B^3/w))^d
def minimum (B w : ℝ) := w^5/B^40

def output (u : Call W Y k) (d : ℕ) (B w : ℝ) :=
  u.tree.checked B (initial d B w) (minimum B w) u.emit

def Valid (u : Call W Y k) (g : Fin k → Y) (p : Fin k → ℝ) (d : ℕ) (B w : ℝ) : Prop :=
  u.tree.Runs u.runs B ∧ u.tree.Charges (initial d B w) (minimum B w) ∧
  (∀ i, u.tree.heavy i ↔ w ≤ p i) ∧
  (∀ q, u.tree.Output q → ∀ i, u.tree.err q i = dist (g i) (u.emit q))

def Good (g : Fin k → Y) (p : Fin k → ℝ) (B w : ℝ) (ys : List Y) : Prop :=
  (∀ y ∈ ys, ∃ i, dist (g i) y ≤ (B^5)⁻¹) ∧
  (∀ i, w ≤ p i → ∃ y ∈ ys, dist (g i) y ≤ (B^5)⁻¹)

omit [PseudoMetricSpace Y] in
theorem length_output (u : Call W Y k) (d : ℕ) (B w : ℝ) : (output u d B w).length ≤ k := by
  simpa only [output,Fintype.card_fin] using
    u.tree.checked_length B (initial d B w) (minimum B w) u.emit

theorem valid_output {u : Call W Y k} {g : Fin k → Y} {p : Fin k → ℝ}
    (hv : Valid u g p d B w) (hB : 8 ≤ B) (hw : 0 < w) (hk : (k:ℝ) ≤ B) :
    Good g p B w (output u d B w) := by
  have hM : 0 < initial d B w := by unfold initial; positivity
  exact hv.1.checked_spec hv.2.1 hM hB (by simpa using hk) g p w u.emit hv.2.2.1 hv.2.2.2

/-- The remaining probabilistic inputs are a uniform batch event and
per-visited-node events controlling pilot samples and local-list repetitions. -/
structure Events (μ : Measure Ω) (u : Ω → Call W Y k) (g : Fin k → Y)
    (p : Fin k → ℝ) (d : ℕ) (B w c ξ : ℝ) : Prop where
  witness : ∃ (batchBad : Set Ω) (bad : ℕ → Set Ω), μ.real batchBad ≤ ξ ∧
    (∀ i < nodes B w d k, μ.real (bad i) ≤ c * w^3 / B^14 + w^3 / B^15) ∧
    (∀ ω ∉ batchBad, (∀ i < nodes B w d k, ω ∉ bad i) → Valid (u ω) g p d B w)

theorem failure_bound {μ : Measure Ω} [IsProbabilityMeasure μ] {u : Ω → Call W Y k}
    {g : Fin k → Y} {p : Fin k → ℝ}
    (he : Events μ u g p d B w c ξ)
    (hB : 8 ≤ B) (hw : 0 < w) (hu : w ≤ 1) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hdk : (d:ℝ) * k ≤ B) (hc : 0 ≤ c) (hC : 89*(c+1) ≤ C) :
    μ.real {ω | ¬ Good g p B w (output (u ω) d B w)} ≤ ξ + C*w^2/B^7 := by
  obtain ⟨E,bad,hE,hbad,hgood⟩ := he.witness
  have hk' : (k:ℝ) ≤ B :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hd : (1:ℝ) ≤ d)).trans hdk
  let N := nodes B w d k
  let U := ⋃ i ∈ range N, bad i
  have hsub : {ω | ¬ Good g p B w (output (u ω) d B w)} ⊆ E ∪ U := by
    intro ω hω
    by_contra h
    have h₁ : ω ∉ E := fun a => h (Or.inl a)
    have h₂ (i : ℕ) (hi : i < N) : ω ∉ bad i :=
      fun a => h (Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨mem_range.mpr hi,a⟩⟩))
    exact hω (valid_output (hgood ω h₁ h₂) hB hw hk')
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add hE ?_))
  calc
    μ.real U ≤ ∑ i ∈ range N, μ.real (bad i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ range N, (c * w^3 / B^14 + w^3 / B^15) :=
      sum_le_sum (fun i hi => hbad i (mem_range.mp hi))
    _ = (N:ℝ) * (c * w^3 / B^14 + w^3 / B^15) := by simp only [sum_const, card_range, nsmul_eq_mul]
    _ ≤ 89*(c+1)*w^2/B^7 := TreeCost.failure (by linarith) hw hu hd hk hdk hc
    _ ≤ C*w^2/B^7 := by gcongr

end
end GMM.TreeEvent
#print axioms GMM.TreeEvent.failure_bound
end PartTreeEvent


/-! ## FitCost -/
section PartFitCost


/-!
# Fitting work and the combined resource estimate

Both empirical arrays have the same rounded length. The scan limit uses
the determinant bound in BasisData.scan_cap. The gradient updates have the
length required by Optimize.optimal. The operation hypothesis charges only
the scans for reading the arrays and charges a logarithmic cost to each
approximate projection.
-/

noncomputable section
namespace GMM.FitCost

def samples (C R η : ℝ) (r : ℕ) : ℕ := ⌈C * R^2 * r / η^2⌉₊
def steps (R η : ℝ) : ℕ := ⌈16 * R^2 / η^2⌉₊
def scans (R η : ℝ) : ℕ := ⌈2 * Real.log (2 * R^3 / η)⌉₊

theorem scans_sufficient {R η : ℝ} (hR : 1 ≤ R) (hη : 0 < η) :
    R^3 < (2:ℝ)^scans R η * η := by
  have hR' : 0 < R := by linarith
  have htwo : 1/2 ≤ Real.log 2 := by
    simpa using GMM.Cost.log_lower (by norm_num : (0:ℝ) < 1) le_rfl
  apply (div_lt_iff₀ hη).mp
  refine lt_of_lt_of_le (show R^3 / η < 2 * R^3 / η from
    div_lt_div_of_pos_right (by linarith [pow_pos hR' 3]) hη) ?_
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
  have hceil : 2 * Real.log (2 * R^3 / η) ≤ (scans R η : ℝ) := Nat.le_ceil _
  linarith [mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) (scans R η))]

theorem samples_sufficient (C R η : ℝ) (r : ℕ) :
    C * R^2 * r / η^2 ≤ (samples C R η r : ℝ) := Nat.le_ceil _

theorem steps_sufficient (R η : ℝ) :
    16 * R^2 / η^2 ≤ (steps R η : ℝ) := Nat.le_ceil _

theorem log_cubic {M R η : ℝ} (hη : 0 < η) (hu : η ≤ 1)
    (hR : 1 ≤ R) (hm : R ≤ M) :
    Real.log (2 * R^3 / η) ≤ 7 * M * Real.log (2/η) := by
  have hp : 0 < R := by linarith
  have hl := GMM.Cost.log_lower hη hu
  rw [show 2 * R^3 / η = R^3 * (2/η) by ring, Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  push_cast
  linarith [Real.log_le_sub_one_of_pos hp,
    mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ M),
    mul_le_mul_of_nonneg_right (hR.trans hm) (by linarith : 0 ≤ Real.log (2/η))]

theorem scans_le {M R η : ℝ} (hη : 0 < η) (hu : η ≤ 1)
    (hR : 1 ≤ R) (hm : R ≤ M) :
    (scans R η : ℝ) ≤ 16 * M * Real.log (2/η) := by
  have hp : 0 < R := by linarith
  have hg : 1 ≤ 2 * R^3 / η := by
    rw [le_div_iff₀ hη]
    linarith [show 1 ≤ R^3 from one_le_pow₀ hR]
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.log (2 * R^3 / η) from
    mul_nonneg (by norm_num) (Real.log_nonneg hg))
  have hl := GMM.Cost.log_lower hη hu
  unfold scans
  linarith [log_cubic hη hu hR hm, mul_le_mul_of_nonneg_right (hR.trans hm)
    (by linarith : 0 ≤ Real.log (2/η))]

def work (U C R η : ℝ) (r s : ℕ) : ℝ :=
  U^s * ((samples C R η r : ℝ) * ((scans R η : ℝ) * r + 1) +
    (steps R η : ℝ) * Real.log (2 * R / η))

theorem rounded_le {M η z : ℝ} (hM : 24 ≤ M) (hη : 0 < η) (hu : η ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ M^4) :
    (⌈z/η^2⌉₊ : ℝ) ≤ M^5 * (1/η)^2 := by
  have hm : 1 ≤ M := by linarith
  have ha := Nat.ceil_lt_add_one (show 0 ≤ z/η^2 by positivity)
  have hb : 1 ≤ M^4 / η^2 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_pow_left₀ hη.le hu 2).trans (by simpa using (show 1 ≤ M^4 from one_le_pow₀ hm))
  have hc := div_le_div_of_nonneg_right hz' (sq_nonneg η)
  calc
    _ ≤ 2 * (M^4 / η^2) := by linarith
    _ ≤ M * (M^4 / η^2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

theorem counts {M C R η : ℝ} {r : ℕ}
    (hM : 24 ≤ M) (hη : 0 < η) (hu : η ≤ 1)
    (hR : 1 ≤ R) (hRm : R ≤ M) (hrm : (r:ℝ) ≤ M) (hC : 1 ≤ C) (hCm : C ≤ M) :
    (samples C R η r : ℝ) ≤ M^5 * (1/η)^2 ∧
    (steps R η : ℝ) ≤ M^5 * (1/η)^2 ∧
    (scans R η : ℝ) * r + 1 ≤ M^3 * Real.log (2/η) ∧
    Real.log (2 * R / η) ≤ M^3 * Real.log (2/η) := by
  have hp : 0 < M := by linarith
  have hR' : 0 < R := by linarith
  have hC' : 0 < C := by linarith
  have hm : 1 ≤ M := by linarith
  have hl := GMM.Cost.log_lower hη hu
  have hl' : 0 ≤ Real.log (2/η) := by linarith
  have hs : M ≤ M^2 := by simpa using (pow_le_pow_right₀ hm (by decide : 1 ≤ 2))
  refine ⟨rounded_le (z := C*R^2*r) hM hη hu (by positivity) ?_,
    rounded_le (z := 16*R^2) hM hη hu (by positivity) ?_, ?_, ?_⟩
  · calc
      _ ≤ M * M^2 * M := mul_le_mul (mul_le_mul hCm
        (pow_le_pow_left₀ hR'.le hRm 2) (sq_nonneg _) hp.le) hrm (by positivity) (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ M^2 * M^2 := mul_le_mul (by linarith) (pow_le_pow_left₀ hR'.le hRm 2)
        (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  · have ha := mul_le_mul (scans_le hη hu hR hRm) hrm (by positivity) (by positivity)
    linarith [mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ M^2 * Real.log (2/η)),
      mul_le_mul_of_nonneg_left hl (sq_nonneg M)]
  · have hi : R ≤ R^3 := by simpa using (pow_le_pow_right₀ hR (by decide : 1 ≤ 3))
    have hh : 2 * R / η ≤ 2 * R^3 / η :=
      div_le_div_of_nonneg_right (by linarith) hη.le
    apply ((Real.log_le_log (by positivity) hh).trans (log_cubic hη hu hR hRm)).trans
    apply mul_le_mul_of_nonneg_right _ hl'
    linarith [mul_le_mul_of_nonneg_right hM (sq_nonneg M)]

theorem totals {M C R η U : ℝ} {r s : ℕ}
    (hU : 1 ≤ U) (hM : 24 ≤ M) (hη : 0 < η) (hu : η ≤ 1)
    (hR : 1 ≤ R) (hRm : R ≤ M) (hrm : (r:ℝ) ≤ M) (hC : 1 ≤ C) (hCm : C ≤ M) :
    2 * (samples C R η r : ℝ) ≤ U^s * M^9 * (1/η)^2 ∧
    work U C R η r s ≤ U^s * M^9 * (1/η)^2 * Real.log (2/η) := by
  obtain ⟨hn,ht,ha,hb⟩ := counts hM hη hu hR hRm hrm hC hCm
  have hmp : 0 < M := by linarith
  have hR' : 0 < R := by linarith
  have hUp : 0 < U := by linarith
  have hl : 0 ≤ Real.log (2/η) := by linarith [GMM.Cost.log_lower hη hu]
  have hj : 0 ≤ Real.log (2 * R / η) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hη]
    linarith
  constructor
  · have hi : 2 ≤ M^4 := by
      have hx : M^1 ≤ M^4 := pow_le_pow_right₀ (by linarith) (by decide)
      rw [pow_one] at hx
      linarith
    calc
      _ ≤ M^4 * (M^5 * (1/η)^2) := mul_le_mul hi hn (by positivity) (by positivity)
      _ = M^9 * (1/η)^2 := by ring
      _ ≤ U^s * (M^9 * (1/η)^2) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hU)
      _ = _ := by rw [mul_assoc]
  · have h₁ := mul_le_mul hn ha (by positivity) (by positivity)
    have h₂ := mul_le_mul ht hb hj (by positivity)
    unfold work
    calc
      _ ≤ U^s * (2 * ((M^5 * (1/η)^2) * (M^3 * Real.log (2/η)))) :=
        mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂]) (by positivity)
      _ ≤ U^s * (M * ((M^5 * (1/η)^2) * (M^3 * Real.log (2/η)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith)
          (by positivity)) (by positivity)
      _ = _ := by ring

end GMM.FitCost
#print axioms GMM.FitCost.scans_sufficient
#print axioms GMM.FitCost.totals
end

noncomputable section
namespace GMM.Pipeline
open GMM.Schedule GMM.Adaptive GMM.Dimension Finset

/-- Combining the threshold costs and pairwise comparison costs with the
rounded sample counts and scan and projection budgets. The exponent s is
a common bound for the fixed polynomial overheads, and D is the fixed
power of the logarithm in a single-threshold call. -/
theorem cost_from_calls {X : Type*} {d k B r s D : ℕ} {ε η τ C Cfit R t t₂ : ℝ}
    (H : ℕ → List X) (p : ℕ → ℕ) (op : ℕ → ℝ)
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hb : 20001*d*k ≤ B) (hD : D+1 ≤ B)
    (he : 0 < ε) (he' : ε ≤ 1) (hC : 0 ≤ C) (hCB : 100*C ≤ B)
    (hη : η = ε / (12 * coordinates d k)) (hτ : τ = η / (2 * k))
    (hsize : ∀ j < scales τ, (H j).length ≤ k)
    (hp : ∀ j < scales τ, (p j : ℝ) ≤ C * precision B (10000*k) j^14 /
      threshold τ j * (1 + Real.log (precision B (10000*k) j / threshold τ j))^2)
    (hop : ∀ j < scales τ, op j ≤ singleWork B τ (10000*k) k (s+400000) D j)
    (hpr : t ≤ (B:ℝ)^((s+400000)*k) * ((pool τ (precision B (10000*k)) H).length : ℝ)^2)
    (hr : r ≤ coordinates d k) (hR : 1 ≤ R) (hRr : R ≤ r)
    (hCf : 1 ≤ Cfit) (hCfB : Cfit ≤ B)
    (ht₂ : t₂ ≤ FitCost.work ((B:ℝ)^k) Cfit R η r s) :
    (∑ j ∈ range (scales τ), ((batch B τ k j : ℝ) + p j)) +
      2 * (FitCost.samples Cfit R η r : ℝ) ≤
      (B:ℝ)^(k*(s+400000+D+7003+80007)) * (1/ε)^2 ∧
    ((∑ j ∈ range (scales τ), op j) + t) + t₂ ≤
      (B:ℝ)^(k*(s+400000+D+7003+120010)) * (1/ε)^2 * Real.log (2/ε) := by
  let U := (B:ℝ)^k
  let M := U^40001
  have hprod : 20001*1*k ≤ B := (Nat.mul_le_mul_right k (Nat.mul_le_mul_left _ hd)).trans hb
  have hB : 24 ≤ (B:ℝ) := by exact_mod_cast (show 24 ≤ B by omega)
  have hBU : (B:ℝ) ≤ U := by
    simpa [U] using pow_le_pow_right₀ (by linarith : 1 ≤ (B:ℝ)) hk
  have hU : 1 ≤ U := by linarith
  have hUM : U ≤ M := by
    simpa [M] using pow_le_pow_right₀ hU (by decide : 1 ≤ 40001)
  have hM : 24 ≤ M := (hB.trans hBU).trans hUM
  have hcoords : (coordinates d k:ℝ) ≤ M := by
    unfold M U
    exact_mod_cast coords_le hd hk hb
  have hrM : (r:ℝ) ≤ M := (show (r:ℝ) ≤ coordinates d k by exact_mod_cast hr).trans hcoords
  have hr₀ : (1:ℝ) ≤ coordinates d k := by exact_mod_cast coords_pos (d := d) hk
  have hηp : 0 < η := by rw [hη]; positivity
  have hηu : η ≤ 1 := by rw [hη, div_le_iff₀ (by linarith)]; linarith
  obtain ⟨hn,ht⟩ := FitCost.totals (s := s) hU hM hηp hηu hR (hRr.trans hrM) hrM
    hCf ((hCfB.trans hBU).trans hUM)
  have hpow : U^s * M^9 ≤ U^(s+400000+D+7003) := by
    unfold M
    rw [← pow_mul U 40001 9, ← pow_add U s (40001*9)]
    exact pow_le_pow_right₀ hU (by omega)
  have hmul := mul_le_mul_of_nonneg_right hpow (sq_nonneg (1/η))
  exact cost_from_thresholds H p op hd hk hb hD he he' hC hCB hη hτ hsize hp hop hpr
    (hn.trans hmul) ((ht₂.trans ht).trans (mul_le_mul_of_nonneg_right hmul
      (by linarith [GMM.Cost.log_lower hηp hηu])))

end GMM.Pipeline
#print axioms GMM.Pipeline.cost_from_calls
end

namespace GMM.FitCost
open GMM.Dimension

/-- Dimensions of the product of symmetric blocks when J references survive.
The polynomial degree in the feature count is fixed using k. -/
theorem dimensions {d k J : ℕ} (hJ : 1 ≤ J) (hJk : J ≤ k) :
    let m := features d k
    let R := J * m
    let r := R * (m+1) / 2
    1 ≤ R ∧ R ≤ r ∧ r ≤ coordinates d k ∧ r ≤ R^2 := by
  let m := features d k
  let R := J * m
  have hm : 1 ≤ m := Nat.choose_pos (show degree k ≤ d + degree k by omega)
  have hmR : m ≤ R := by simpa [R] using Nat.mul_le_mul_right m hJ
  have h₁ : R * 2 ≤ R * (m+1) := Nat.mul_le_mul_left R (by omega)
  have h₂ : R * (m+1) ≤ k * m * (m+1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right m hJk)
  have h₃ : R * (m+1) ≤ R^2 * 2 := by
    rw [pow_two, Nat.mul_assoc R R 2]
    exact Nat.mul_le_mul_left R (by omega)
  change 1 ≤ R ∧ R ≤ R * (m+1) / 2 ∧
    R * (m+1) / 2 ≤ k * m * (m+1) / 2 ∧ R * (m+1) / 2 ≤ R^2
  omega

end GMM.FitCost
#print axioms GMM.FitCost.dimensions
end PartFitCost


/-! ## Hermite -/
section PartHermite










/-!
# Hermite tail from a weighted square sum

The index type may consist of arbitrary multi-indices. No ordering of the
series is needed. The generating-function and Parseval estimates enter
separately as hypotheses.
-/
namespace GMM.Hermite

private theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  calc
    _ ≤ Real.exp (Real.log ((2 : ℝ)^2)) := by
      rw [Real.exp_le_exp, Real.log_pow]
      have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at h ⊢
      linarith
    _ = 4 := by rw [Real.exp_log (by norm_num)]; norm_num

/-- Above degree n, the unweighted square sum costs at most a^n times
the generating function evaluated at 1/a. -/
theorem tail {ι : Type*} (deg : ι → ℕ) (c : ι → ℝ) (n : ℕ)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hs : Summable (fun i => (a⁻¹)^(deg i) * (c i)^2)) :
    (∑' i, if n ≤ deg i then (c i)^2 else 0) ≤
      a^n * ∑' i, (a⁻¹)^(deg i) * (c i)^2 := by
  have hb : ∀ i, (if n ≤ deg i then (c i)^2 else 0) ≤
      a^n * ((a⁻¹)^(deg i) * (c i)^2) := by
    intro i
    split
    next hi =>
      calc
        _ = a^(deg i) * ((a⁻¹)^(deg i) * (c i)^2) := by
          rw [← mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha.le ha' hi)
          (by positivity)
    next => positivity
  have ht : Summable (fun i => if n ≤ deg i then (c i)^2 else 0) :=
    Summable.of_nonneg_of_le (fun i => by split <;> positivity) hb (hs.mul_left (a^n))
  calc
    _ ≤ ∑' i, a^n * ((a⁻¹)^(deg i) * (c i)^2) := ht.tsum_le_tsum hb (hs.mul_left _)
    _ = _ := hs.tsum_mul_left _

/-- Quantitative truncation with the parameters of the PSD correction. -/
theorem truncation {ι : Type*} {L : ℕ} {u K C err : ℝ}
    (deg : ι → ℕ) (c : ι → ℝ) (hL : 5 ≤ L) (hu : 0 < u) (hK : 0 < K)
    (hC : 4*K ≤ C) (hsmall : C*u < 1)
    (hs : Summable (fun i => ((2*K*u)⁻¹)^(deg i) * (c i)^2))
    (hm : (∑' i, ((2*K*u)⁻¹)^(deg i) * (c i)^2) ≤ Real.exp 1)
    (ht : err ≤ ∑' i, if 2*L ≤ deg i then (c i)^2 else 0) :
    err ≤ ((C*u)^L / 4)^2 := by
  have ha : 0 < 2*K*u := by positivity
  have hscale : 2 * (2*K*u) ≤ C*u := by
    linarith [mul_le_mul_of_nonneg_right hC hu.le]
  have ha' : 2*K*u ≤ 1 := by linarith
  have h8 : (8 : ℝ) ≤ 2^L := by
    calc
      _ ≤ (2 : ℝ)^5 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hL
  have hpow : 8 * (2*K*u)^L ≤ (C*u)^L := by
    calc
      _ ≤ 2^L * (2*K*u)^L := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = (2 * (2*K*u))^L := (mul_pow _ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hscale _
  calc
    _ ≤ _ := ht
    _ ≤ _ := tail deg c (2*L) ha ha' hs
    _ ≤ (2*K*u)^(2*L) * 4 := mul_le_mul_of_nonneg_left (hm.trans exp_one_le_four)
      (by positivity)
    _ = (2 * (2*K*u)^L)^2 := by rw [Nat.mul_comm 2 L, pow_mul]; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _


section Generated
open GMM.Geometry Finset
variable {ι : Type*} [Fintype ι]

/-- The closed Gaussian expression for the generating function of the
squared coefficients, with the covariance correction in diagonal form.
The scalar a is the affinity. -/
noncomputable def generated (s a : ℝ) (x y : ι → ℝ) : ℝ :=
  a^2 * Real.exp (∑ i, (-Real.log (1 - (s*x i)^2) / 2 + s * (y i)^2 / (1 - s*x i)))

private theorem generated_term {s z : ℝ} (hs : 2 ≤ s) (hz : |z| ≤ 1/2) (b : ℝ) :
    -Real.log (1-z^2) / 2 + s*b^2/(1-z) ≤ z^2 + (s*b)^2 := by
  have hz' : z ≤ 1/2 := (le_abs_self z).trans hz
  have hz2 : z^2 ≤ (1/2 : ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) hz 2
  have hp : 0 < 1-z^2 := by linarith
  have hi : 1/(1-z^2) ≤ 1 + 2*z^2 := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 1-2*z^2 by linarith)]
  rw [one_div] at hi
  refine add_le_add ?_ ?_
  · linarith [Real.one_sub_inv_le_log_of_pos hp]
  · rw [div_le_iff₀ (by linarith : 0 < 1-z)]
    have h1 : 1 ≤ s*(1-z) := by nlinarith
    have hs' : 0 ≤ s := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ s*b^2 by positivity)]

private theorem scaled_norm (x : ι → ℝ) (s : ℝ) :
    ∑ i, (s*x i)^2 = (s*meanError x)^2 := by
  rw [mul_pow, meanError, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), mul_sum]
  simp only [mul_pow]

theorem generated_of_norm (x y : ι → ℝ) {s a : ℝ} (hs : 2 ≤ s)
    (hxy : s * (meanError x + meanError y) ≤ 1/2) (ha : a^2 ≤ 1) :
    generated s a x y ≤ Real.exp 1 := by
  have hs' : 0 ≤ s := by linarith
  have hx : 0 ≤ s*meanError x := mul_nonneg hs' (Real.sqrt_nonneg _)
  have hy : 0 ≤ s*meanError y := mul_nonneg hs' (Real.sqrt_nonneg _)
  have hxs : (s*meanError x)^2 ≤ (1/2 : ℝ)^2 :=
    pow_le_pow_left₀ hx (by linarith) _
  have hys : (s*meanError y)^2 ≤ (1/2 : ℝ)^2 :=
    pow_le_pow_left₀ hy (by linarith) _
  have hcoord (i : ι) : |s*x i| ≤ 1/2 := by
    have h : (s*x i)^2 ≤ ∑ j, (s*x j)^2 :=
      single_le_sum (fun j _ => sq_nonneg (s*x j)) (mem_univ i)
    rw [scaled_norm] at h
    nlinarith [sq_abs (s*x i), abs_nonneg (s*x i)]
  unfold generated
  refine le_trans (mul_le_of_le_one_left (Real.exp_pos _).le ha) (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ ∑ i, ((s*x i)^2 + (s*y i)^2) := sum_le_sum fun i _ =>
      generated_term hs (hcoord i) (y i)
    _ ≤ 1 := by rw [sum_add_distrib, scaled_norm, scaled_norm]; linarith

/-- Apply the spectral Hellinger bound with K at least 9. This estimates
the closed formula itself. Identifying it with the coefficient sum is a
separate identity. -/
theorem generated_bound (m eig : ι → ℝ) {K u a : ℝ}
    (hpos : ∀ i, 0 < eig i) (hu : 0 < u) (heq : u = spectralH m eig)
    (hK : 9 ≤ K) (hsmall : 4*K*u ≤ 1) (ha : a^2 ≤ 1) :
    generated ((2*K*u)⁻¹) a (fun i => (eig i - 1)/(1 + eig i))
      (fun i => m i/(1 + eig i)) ≤ Real.exp 1 := by
  have hk : 0 < K := by linarith
  have h2 : 0 < 2*K*u := by positivity
  have hs : 2 ≤ (2*K*u)⁻¹ := by
    rw [← one_div, le_div_iff₀ h2]
    linarith
  have hu' : spectralH m eig ≤ 1/8 := by
    rw [← heq]
    linarith [mul_le_mul_of_nonneg_right hK hu.le]
  have hn := correction_small m eig hpos hu'
  rw [← heq] at hn
  refine generated_of_norm _ _ hs ?_ ha
  rw [← div_eq_inv_mul, div_le_iff₀ h2]
  linarith [mul_le_mul_of_nonneg_right hK hu.le]

end Generated

end GMM.Hermite
end PartHermite


/-! ## Approx -/
section PartApprox




/-!
## From the spectral estimates to a feasible comparator

The coefficient estimates below are assumptions. They are separated from the
deduction of the TV error. In particular, no quantitative TV approximation
estimate is assumed here. The functions f and P include the change of density
from a single reference to the common base measure.
-/
namespace GMM.Pipeline
noncomputable section
open MeasureTheory Matrix GMM.Fit GMM.Adaptive
open GMM.Composition (mix comparator_bound)
variable {k n m r L : ℕ} {X Y Ξ : Type*}
  [MeasurableSpace X] [PseudoMetricSpace Y]

structure Density (b : Measure X) (p : X → ℝ) : Prop where
  integrable : Integrable p b
  nonnegative : ∀ x, 0 ≤ p x
  mass : (∫ x, p x ∂b) = 1

theorem Density.tv_le_one {b : Measure X} {p q : X → ℝ}
    (hp : Density b p) (hq : Density b q) : tv b p q ≤ 1 := by
  have h : (∫ x, |p x - q x| ∂b) ≤ ∫ x, p x + q x ∂b := by
    refine integral_mono (hp.integrable.sub hq.integrable).abs
      (hp.integrable.add hq.integrable) ?_
    intro x
    change |p x - q x| ≤ p x + q x
    rw [abs_le]
    constructor <;> linarith [hp.nonnegative x, hq.nonnegative x]
  rw [integral_add hp.integrable hq.integrable, hp.mass, hq.mass] at h
  unfold tv
  linarith

/-- For one component and one nearby reference, index the multivariate
coefficients by natural numbers and record the degrees separately. -/
def Expansion (b : Measure X) (p : X → ℝ) (Z : X → V r) (K : Set (V r))
    (u κ : ℝ) (L : ℕ) : Prop :=
  ∃ (f P : X → ℝ) (deg : ℕ → ℕ) (c : ℕ → ℝ),
    p = (fun x => f x ^ 2) ∧
    Integrable (fun x => P x ^ 2) b ∧
    Integrable (fun x => (f x - P x) ^ 2) b ∧
    Summable (fun i => ((2*κ*u)⁻¹)^(deg i) * (c i)^2) ∧
    (∑' i, ((2*κ*u)⁻¹)^(deg i) * (c i)^2) ≤ Real.exp 1 ∧
    (∫ x, (f x - P x)^2 ∂b) ≤ ∑' i, (if 2*L ≤ deg i then (c i)^2 else 0) ∧
    (0 < (∫ x, P x ^ 2 ∂b) → ∃ A ∈ K,
      score Z A = fun x => (∫ y, P y^2 ∂b)⁻¹ * P x^2)

theorem correction_of_expansion {b : Measure X} {p : X → ℝ} {Z : X → V r}
    {K : Set (V r)} {u κ C : ℝ} (hp : Density b p)
    (hd : ∀ A ∈ K, Density b (score Z A)) (hne : K.Nonempty)
    (hL : 5 ≤ L) (hu : 0 ≤ u) (hκ : 0 < κ) (hC : 4*κ ≤ C)
    (heq : u = 0 → ∃ A ∈ K, score Z A = p)
    (hexp : 0 < u → C*u < 1 → Expansion b p Z K u κ L) :
    ∃ A ∈ K, tv b p (score Z A) ≤ min 1 ((C*u)^L) := by
  have hc : 0 < C := by linarith
  rcases eq_or_lt_of_le hu with hz | hpos
  · obtain ⟨A,hA,h⟩ := heq hz.symm
    refine ⟨A,hA,le_min (hp.tv_le_one (hd _ hA)) ?_⟩
    rw [h]
    simp only [tv, sub_self, abs_zero, integral_zero, zero_div]
    positivity
  by_cases hs : C*u < 1
  · obtain ⟨f,P,deg,c,hf,hP,he,hS,hM,hT,hA⟩ := hexp hpos hs
    have ht := Hermite.truncation deg c hL hpos hκ hC hs hS hM hT
    have hpow : (C*u)^L ≤ 1 := pow_le_one₀ (by positivity) hs.le
    rw [hf] at hp ⊢
    have hsq := Normalize.normalized_square (t := (C*u)^L / 4)
      (by positivity) (by linarith) hp.integrable hP he hp.mass ht
    obtain ⟨A,ha,hscore⟩ := hA hsq.1
    refine ⟨A,ha,le_min (hp.tv_le_one (hd _ ha)) ?_⟩
    rw [hscore]
    unfold tv
    exact hsq.2.2.2.trans (by linarith [show 0 ≤ (C*u)^L by positivity])
  · obtain ⟨A,ha⟩ := hne
    have h := hp.tv_le_one (hd A ha)
    exact ⟨A,ha,le_min h (h.trans (one_le_pow₀ (le_of_not_gt hs)))⟩

structure Family (T : Trial X Y Ξ k n m r) (g : Fin k → Y)
    (ys : List Y) (κ C : ℝ) (L : ℕ) : Prop where
  components : ∀ i, Density T.base (T.p i)
  density : ∀ A ∈ T.K, Density T.base (score T.Z A)
  convex : Convex ℝ T.K
  unit : ∀ A ∈ T.K, A ⬝ᵥ A ≤ 1
  nonempty : T.K.Nonempty
  exactRef : ∀ i, ∀ h ∈ ys, dist (g i) h = 0 → ∃ A ∈ T.K, score T.Z A = T.p i
  expansion : ∀ i, ∀ h ∈ ys, 0 < dist (g i) h → C * dist (g i) h < 1 →
    Expansion T.base (T.p i) T.Z T.K (dist (g i) h) κ L

theorem Family.comparator {T : Trial X Y Ξ k n m r} {g : Fin k → Y}
    {ys : List Y} {κ C τ η B : ℝ} {w : Fin k → ℝ}
    (fam : Family T g ys κ C L) (ok : AdaptiveOK g w τ B L ys)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hk : 1 ≤ k) (heta : 0 < η) (ht : τ = η / (2*k)) (hB : 0 < B)
    (hκ : 0 < κ) (hC : 4*κ ≤ C) (hscale : 6*C ≤ B^5) (hL : 5 ≤ L) :
    ∃ A ∈ T.K, tv T.base (mix w T.p) (score T.Z A) ≤ η/2 := by
  obtain ⟨h,hmem,hnear⟩ := ok.select
  choose a ha herr using fun i => correction_of_expansion
    (fam.components i) fam.density fam.nonempty hL dist_nonneg hκ hC
    (fam.exactRef i (h i) (hmem i)) (fam.expansion i (h i) (hmem i))
  refine ⟨∑ i, w i • a i, fam.convex.sum_mem (fun i _ => hw i) hsum (fun i _ => ha i), ?_⟩
  rw [Reduction.score_barycenter]
  exact comparator_bound T.base w (fun i => dist (g i) (h i)) T.p
    (fun i => score T.Z (a i)) hw (fun _ => dist_nonneg)
    (fun i => (fam.components i).integrable) (fun i => (fam.density _ (ha i)).integrable)
    hk heta ht hB (by linarith) hscale hL hnear herr

end
end GMM.Pipeline
#print axioms GMM.Pipeline.Family.comparator
end PartApprox


/-! ## ProjectFit -/
section PartProjectFit



/-! The mathematical estimator. It only queries a projection oracle,
the chosen feature vectors and their second-sample test labels. -/
namespace GMM.Pipeline
noncomputable section
open GMM.Fit GMM.Optimize GMM.Adaptive GMM.Reduction Matrix MeasureTheory Finset
open GMM.Composition (mix mix_integrable)
variable {k n m r a N L : ℕ} {X Y Ξ : Type*} [MeasurableSpace X]
  [PseudoMetricSpace Y]

/-- The step oracle returns a feasible point within δ of a nearest feasible point. -/
def Projector (K : Set (V r)) (P : H r → H r) (δ : ℝ) : Prop :=
  ∀ u, P u ∈ feasible K ∧ ∃ q ∈ feasible K,
    (∀ v ∈ feasible K, ‖u - q‖ ≤ ‖u - v‖) ∧ ‖P u - q‖ ≤ δ

theorem projector_exists {K : Set (V r)} (hconv : Convex ℝ K)
    (hclosed : IsClosed (feasible K)) (hne : K.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ P, Projector K P δ := by
  obtain ⟨v,hv⟩ := hne
  have hn : (feasible K).Nonempty := ⟨WithLp.toLp 2 v, hv⟩
  choose P hp hm using project_exists (feasible_convex hconv) hclosed hn
  exact ⟨P, fun u => ⟨hp u, P u, hp u, hm u, by simpa using hδ⟩⟩

def iterate (hr : 0 < r) (S : BasisData r) (P : H r → H r) (η R : ℝ) : ℕ → H r
  | 0 => P 0
  | t+1 =>
    let x := iterate hr S P η R t
    P (x - (η / (2*R^2)) • gradient hr S x)

def estimate (hr : 0 < r) (P : H r → H r) (η R : ℝ) (a N : ℕ)
    (z : Fin n → V r) (z' : Fin m → V r) : V r :=
  let S := BasisData.select z (labels z') η (a*r)
  (∑ t ∈ range N, (N : ℝ)⁻¹ • iterate hr S P η R t).ofLp

theorem estimate_correct (hr : 0 < r) {P : H r → H r} {η R : ℝ}
    {K : Set (V r)} (hconv : Convex ℝ K) (hunit : ∀ A ∈ K, A ⬝ᵥ A ≤ 1)
    (hP : Projector K P (η^2/(16*R^2)))
    (hη : 0 < η) (hR : η ≤ R) (hdim : (r : ℝ) ≤ R ^ 2) (ha : R^3 < 2^a * η)
    (ht : 16*R^2/η^2 ≤ (N : ℝ)) (hn : 0 < n) {z : Fin n → V r}
    (hz : ∀ i, ‖(WithLp.toLp 2 (z i) : H r)‖ ≤ R) (z' : Fin m → V r) :
    let y := estimate hr P η R a N z z'
    let S := BasisData.select z (labels z') η (a*r)
    y ∈ K ∧ ∀ A ∈ K, ∀ d : ℝ, (∀ i, |A ⬝ᵥ S.column i - S.y i| ≤ d) →
      ∀ i, |y ⬝ᵥ S.column i - S.y i| ≤ d + η := by
  let S := BasisData.select z (labels z') η (a*r)
  let x := iterate hr S P η R
  let u := fun t => x t - (η/(2*R^2)) • gradient hr S (x t)
  have hx (t : ℕ) : x t ∈ feasible K := by
    cases t with
    | zero => exact (hP 0).1
    | succ t => exact (hP (u t)).1
  choose q hq hmin hd using fun t => (hP (u t)).2
  exact optimal hr S hconv hunit hη (hη.trans_le hR)
    (selected_bound (y := labels z') hr hη hR hdim ha hn hz) ht x q
    (fun t _ => hx t) (fun t _ => hq t)
    (fun t _ => project_contract (feasible_convex hconv) (hq t) (hmin t))
    (fun t _ => hd t)

/-- Replace the supplied trial's output by the computed estimator. -/
def fitted (T : Trial X Y Ξ k n m r) (hr : 0 < r) (P : H r → H r)
    (η : ℝ) (a N : ℕ) : Trial X Y Ξ k n m r :=
  {T with output := fun t => estimate hr P η T.R a N (T.z t) (T.z' t)}

structure Fresh (T : Trial X Y Ξ k n m r) (w : Fin k → ℝ) (P : H r → H r)
    (η : ℝ) (a N : ℕ) (F : Set Ξ) : Prop where
  measurable : ∀ u, Measurable (score T.Z u)
  radius : η ≤ T.R
  dimension : (r : ℝ) ≤ T.R^2
  budget : T.R^3 < 2^a * η
  steps : 16*T.R^2/η^2 ≤ (N : ℝ)
  projector : Projector T.K P (η^2/(16*T.R^2))
  bounded : ∀ t ∉ F, ∀ i, ‖(WithLp.toLp 2 (T.z t i) : H r)‖ ≤ T.R
  event : ∀ t ∉ F, Concentrated T.base (mix w T.p) T.Z
    (empirical (T.z t)) (labels (T.z' t)) η

theorem fit_on_success {T : Trial X Y Ξ k n m r} {g : Fin k → Y}
    {ys : List Y} {κ C τ η B ε : ℝ} {w : Fin k → ℝ} {P : H r → H r}
    {r₀ : ℕ} {F : Set Ξ}
    (fam : Family T g ys κ C L) (ok : AdaptiveOK g w τ B L ys)
    (fresh : Fresh T w P η a N F) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hk : 1 ≤ k) (hn : 0 < n) (hr : 0 < r) (hr' : r ≤ r₀)
    (he : 0 < ε) (hη : η = ε / (12 * r₀)) (ht : τ = η / (2*k))
    (hB : 0 < B) (hκ : 0 < κ) (hC : 4*κ ≤ C) (hscale : 6*C ≤ B^5) (hL : 5 ≤ L)
    (t : Ξ) (hs : t ∉ F) :
    let Q := score T.Z ((fitted T hr P η a N).output t)
    Density T.base Q ∧ tv T.base (mix w T.p) Q ≤ ε := by
  have hr₀ : 0 < r₀ := hr.trans_le hr'
  have hηp : 0 < η := by rw [hη]; positivity
  have hc := fam.comparator ok hw hsum hk hηp ht hB hκ hC hscale hL
  have ho := estimate_correct hr fam.convex fam.unit fresh.projector hηp fresh.radius
    fresh.dimension fresh.budget fresh.steps hn (fresh.bounded t hs) (T.z' t)
  have hfit := accuracy_on_empirical_event T.base (mix w T.p) T.Z T.K (T.z t) (T.z' t)
    ((fitted T hr P η a N).output t) hr hr' he hη fresh.radius fresh.dimension fresh.budget
    hn (fun i => sample_coord (fresh.bounded t hs i))
    (mix_integrable _ _ _ fun i => (fam.components i).integrable)
    fresh.measurable (fun A ha => (fam.density A ha).integrable) fam.unit
    (fun A ha => (fam.density A ha).nonnegative) (fun A ha => (fam.density A ha).mass)
    (fresh.event t hs) hc ho.1 ho.2
  exact ⟨fam.density _ ho.1, hfit.2.2.2⟩

end
end GMM.Pipeline
#print axioms GMM.Pipeline.projector_exists
#print axioms GMM.Pipeline.fit_on_success
end PartProjectFit


/-! ## Concentration -/
section PartConcentration







/-!
# Turning mean uniform errors into the fitting event

The two empirical-process estimates are inputs. They are allowed to be
integrable majorants so measurability of a supremum over all directions is
unnecessary. Markov's inequality and a union bound give the failure probability.
-/
namespace GMM.Concentration
noncomputable section
open MeasureTheory Matrix GMM.Fit

variable {X Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ξ]
  {n m r : ℕ}

/-- The vector error is tested against every vector in the Euclidean unit
ball. A common constant D works for the two expected uniform errors. -/
def Expected (ν : Measure Ξ) (b : Measure X) (p : X → ℝ) (Z : X → V r)
    (z : Ξ → Fin n → V r) (z' : Ξ → Fin m → V r) (R D : ℝ) : Prop :=
  ∃ e f : Ξ → ℝ,
    Integrable e ν ∧ Integrable f ν ∧ (∀ t, 0 ≤ e t) ∧ (∀ t, 0 ≤ f t) ∧
    (∀ t, ∀ a : V r, a ⬝ᵥ a ≤ 1 → ∀ u,
      |a ⬝ᵥ empirical (z t) u - ∫ x, score Z a x * sgn (score Z u x) ∂b| ≤ e t) ∧
    (∀ t u, |labels (z' t) u - ∫ x, p x * sgn (score Z u x) ∂b| ≤ f t) ∧
    (∫ t, e t ∂ν) ≤ D * R * Real.sqrt ((r : ℝ) / n) ∧
    (∫ t, f t ∂ν) ≤ D * R * Real.sqrt ((r : ℝ) / m)

variable {ν : Measure Ξ} {b : Measure X} {p : X → ℝ} {Z : X → V r}
  {z : Ξ → Fin n → V r} {z' : Ξ → Fin m → V r} {R D η : ℝ}

theorem rate_small (hη : 0 < η) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hn : (50 * D) ^ 2 * R ^ 2 * r / η ^ 2 ≤ (n : ℝ)) :
    D * R * Real.sqrt ((r : ℝ) / n) ≤ η / 50 := by
  by_cases h0 : n = 0
  · subst n
    simp
    positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hnum := (div_le_iff₀ (by positivity : 0 < η ^ 2)).mp hn
  have hs : (50 * D * R * Real.sqrt ((r : ℝ) / n)) ^ 2 ≤ η ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, ← mul_div_assoc, div_le_iff₀ hn']
    exact hnum.trans_eq (mul_comm _ _)
  have ha : 0 ≤ 50 * D * R * Real.sqrt ((r : ℝ) / n) := by positivity
  have ht : 50 * D * R * Real.sqrt ((r : ℝ) / n) ≤ η := by
    nlinarith only [ha, hη, hs]
  linarith only [ht]

theorem failure {e : Ξ → ℝ} (hη : 0 < η) (he : Integrable e ν)
    (hn : ∀ t, 0 ≤ e t) (hm : (∫ t, e t ∂ν) ≤ η / 50) :
    ν.real {t | η ≤ e t} ≤ 2 / 100 := by
  have h := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hn) he η
  apply le_of_mul_le_mul_left _ hη
  linarith

/-- A cutoff at one hundred times an upper bound on the expected cost
uses at most the remaining one percent of the failure budget. -/
theorem sampling_failure {time : Ξ → ℝ} {budget : ℝ} (hb : 0 < budget)
    (hi : Integrable time ν) (hn : ∀ t, 0 ≤ time t)
    (hm : (∫ t, time t ∂ν) ≤ budget) :
    ν.real {t | 100 * budget ≤ time t} ≤ 1 / 100 := by
  have h := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hn) hi
    (100 * budget)
  apply le_of_mul_le_mul_left _ hb
  linarith

theorem uniform [IsProbabilityMeasure ν] (h : Expected ν b p Z z z' R D)
    (hη : 0 < η) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hn : (50 * D) ^ 2 * R ^ 2 * r / η ^ 2 ≤ (n : ℝ))
    (hm : (50 * D) ^ 2 * R ^ 2 * r / η ^ 2 ≤ (m : ℝ)) :
    ∃ F : Set Ξ, ν.real F ≤ 4 / 100 ∧ ∀ t ∉ F,
      Concentrated b p Z (empirical (z t)) (labels (z' t)) η := by
  obtain ⟨e, f, he, hf, he0, hf0, he', hf', hmean, hmean'⟩ := h
  have h₁ := failure hη he he0 (hmean.trans (rate_small hη hR hD hn))
  have h₂ := failure hη hf hf0 (hmean'.trans (rate_small hη hR hD hm))
  refine ⟨{t | η ≤ e t} ∪ {t | η ≤ f t}, ?_, ?_⟩
  · refine (measureReal_union_le _ _).trans ?_
    linarith
  · intro t ht
    have hte : e t < η := lt_of_not_ge fun h => ht (Or.inl h)
    have htf : f t < η := lt_of_not_ge fun h => ht (Or.inr h)
    exact ⟨fun a ha u => (he' t a ha u).trans hte.le, fun u => (hf' t u).trans htf.le⟩

/-- The extra one percent allows a separate sampling-time cutoff. -/
theorem uniform_with_cap [IsProbabilityMeasure ν] (h : Expected ν b p Z z z' R D)
    (hη : 0 < η) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hn : (50 * D) ^ 2 * R ^ 2 * r / η ^ 2 ≤ (n : ℝ))
    (hm : (50 * D) ^ 2 * R ^ 2 * r / η ^ 2 ≤ (m : ℝ))
    (cap : Set Ξ) (hcap : ν.real cap ≤ 1 / 100) :
    ∃ F : Set Ξ, ν.real F ≤ 5 / 100 ∧ ∀ t ∉ F, t ∉ cap ∧
      Concentrated b p Z (empirical (z t)) (labels (z' t)) η := by
  obtain ⟨E, hE, hg⟩ := uniform h hη hR hD hn hm
  refine ⟨E ∪ cap, ?_, ?_⟩
  · refine (measureReal_union_le _ _).trans ?_
    linarith
  · intro t ht
    exact ⟨fun hx => ht (Or.inr hx), hg t (fun hx => ht (Or.inl hx))⟩

end
end GMM.Concentration

#print axioms GMM.Concentration.uniform
#print axioms GMM.Concentration.uniform_with_cap
#print axioms GMM.Concentration.sampling_failure
end PartConcentration


/-! ## Main -/
section PartMain




/-!
## Probability and cost for the same parameter choices

The main reduction starts from the one-threshold guarantees, the reference
family hypotheses and two expected uniform-deviation bounds. Its sample
counts and loop bounds are explicit. It does not construct an i.i.d. trial
from an arbitrary multivariate Gaussian mixture.
-/
namespace GMM.Pipeline
noncomputable section
open MeasureTheory Finset GMM.Adaptive GMM.Schedule GMM.Dimension GMM.Fit
open GMM.Composition (mix)
open GMM.Optimize (H)
variable {k d n r B s D : ℕ} {X Y Ω Ξ : Type*}
  [MeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Ω] [MeasurableSpace Ξ]

def refs (T : Trial X Y Ξ k n n r) (τ : ℝ) (B : ℕ) :=
  run k τ (precision B (10000*k)) T.H

def success (T : Ω → Trial X Y Ξ k n n r) (w : Fin k → ℝ)
    (hr : 0 < r) (P : Ω → H r → H r) (η R ε : ℝ) : Set (Ω × Ξ) :=
  {p | let u := T p.1
       let Q := score u.Z ((fitted u hr (P p.1) η (FitCost.scans R η)
         (FitCost.steps R η)).output p.2)
       Density u.base Q ∧ tv u.base (mix w u.p) Q ≤ ε}

structure FitInputs (ν : Measure Ξ) (T : Trial X Y Ξ k n n r) (w : Fin k → ℝ)
    (P : H r → H r) (η R A : ℝ) : Prop where
  radius : T.R = R
  measurable : ∀ u, Measurable (score T.Z u)
  bounded : ∀ t i, ‖(WithLp.toLp 2 (T.z t i) : H r)‖ ≤ R
  projector : Projector T.K P (η^2/(16*R^2))
  empirical : Concentration.Expected ν T.base (mix w T.p) T.Z T.z T.z' R A

omit [PseudoMetricSpace Y] in
theorem FitInputs.fresh {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {T : Trial X Y Ξ k n n r} {w : Fin k → ℝ} {P : H r → H r} {η R A Cf : ℝ}
    (inp : FitInputs ν T w P η R A) (hη : 0 < η) (hu : η ≤ 1)
    (hR : 1 ≤ R) (hDim : (r:ℝ) ≤ R^2) (hA : 0 ≤ A) (hc : (50*A)^2 ≤ Cf)
    (hn : n = FitCost.samples Cf R η r) :
    ∃ F, ν.real F ≤ 5/100 ∧ Fresh T w P η (FitCost.scans R η) (FitCost.steps R η) F := by
  have hs : (50*A)^2 * R^2 * r / η^2 ≤ (n:ℝ) := by
    rw [hn]
    refine le_trans ?_ (FitCost.samples_sufficient Cf R η r)
    gcongr
  obtain ⟨F,hF,hE⟩ := Concentration.uniform inp.empirical hη (by linarith) hA hs hs
  refine ⟨F,by linarith,inp.measurable,?_,?_,?_,?_,?_,?_,hE⟩
  · rw [inp.radius]; exact hu.trans hR
  · rw [inp.radius]; exact hDim
  · rw [inp.radius]; exact FitCost.scans_sufficient hR hη
  · rw [inp.radius]; exact FitCost.steps_sufficient _ _
  · rw [inp.radius]; exact inp.projector
  · rw [inp.radius]; exact fun t _ => inp.bounded t

/-- The probability bound permits adaptivity within the first stage and
fresh second-stage randomness. The cost bound is pathwise.
All single-threshold estimates refer to the actual list H at that threshold.
The two constants C and C₀ control different parts of the argument. -/
theorem main_reduction
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : Ω → Trial X Y Ξ k n n r) (g : Fin k → Y) (w : Fin k → ℝ)
    (P : Ω → H r → H r) (pilots : Ω → ℕ → ℕ) (op : Ω → ℕ → ℝ)
    (pairs fitWork : Ω → ℝ)
    {ε η τ C C₀ κ A Cf R : ℝ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hb : 20001*d*k ≤ B) (hD : D+1 ≤ B)
    (hr : 0 < r) (hr' : r ≤ coordinates d k) (hR : 1 ≤ R) (hRr : R ≤ r)
    (hdim : (r:ℝ) ≤ R^2)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hη : η = ε/(12*coordinates d k)) (hτ : τ = η/(2*k))
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hC : 0 ≤ C) (hCB : 100*C ≤ B) (hκ : 0 < κ)
    (hC₀ : 4*κ ≤ C₀) (hscale : 6*C₀ ≤ (B:ℝ)^5)
    (hA : 0 ≤ A) (hc : (50*A)^2 ≤ Cf) (hCf : 1 ≤ Cf) (hCfB : Cf ≤ B)
    (hn : n = FitCost.samples Cf R η r)
    (hone : ∀ j < scales τ,
      C * ((d:ℝ)^2 + Real.log (400 * (2:ℝ)^j)) * precision B (10000*k) j^(6120*k) /
          (threshold τ j)^2 ≤ (batch B τ k j : ℝ) →
      μ.real {ω | ¬ SingleOK g w τ B (10000*k) j ((T ω).H j)} ≤
        rate j / 400 + C * (threshold τ j)^2 / (precision B (10000*k) j)^7)
    (hsize : ∀ ω, ∀ j < scales τ, ((T ω).H j).length ≤ k)
    (hp : ∀ ω, ∀ j < scales τ, (pilots ω j : ℝ) ≤ C * precision B (10000*k) j^14 /
      threshold τ j * (1 + Real.log (precision B (10000*k) j / threshold τ j))^2)
    (hop : ∀ ω, ∀ j < scales τ, op ω j ≤ singleWork B τ (10000*k) k (s+400000) D j)
    (hpr : ∀ ω, pairs ω ≤ (B:ℝ)^((s+400000)*k) *
      ((pool τ (precision B (10000*k)) (T ω).H).length : ℝ)^2)
    (ht₂ : ∀ ω, fitWork ω ≤ FitCost.work ((B:ℝ)^k) Cf R η r s)
    (hmodel : ∀ ω, AdaptiveOK g w τ B (10000*k) (refs (T ω) τ B) →
      Family (T ω) g (refs (T ω) τ B) κ C₀ (10000*k) ∧
      FitInputs ν (T ω) w (P ω) η R A)
    (hmeas : MeasurableSet (success T w hr P η R ε)) :
    9/10 ≤ (μ.prod ν).real (success T w hr P η R ε) ∧
    ∀ ω, (refs (T ω) τ B).length ≤ k ∧
      (∑ j ∈ range (scales τ), ((batch B τ k j : ℝ) + pilots ω j)) + 2 * (n:ℝ) ≤
        (B:ℝ)^(k*(s+400000+D+7003+80007)) * (1/ε)^2 ∧
      ((∑ j ∈ range (scales τ), op ω j) + pairs ω) + fitWork ω ≤
        (B:ℝ)^(k*(s+400000+D+7003+120010)) * (1/ε)^2 * Real.log (2/ε) := by
  have hprod : 20001*d ≤ B := by
    have hx := Nat.mul_le_mul_left (20001*d) hk
    rw [mul_one] at hx
    exact hx.trans hb
  have hB : (404:ℝ) ≤ B := by exact_mod_cast (show 404 ≤ B by omega)
  have hdB : (d:ℝ) ≤ B := by exact_mod_cast (show d ≤ B by omega)
  have hkp : (0:ℝ) < k := by exact_mod_cast hk
  have hrc : (1:ℝ) ≤ coordinates d k := by exact_mod_cast coords_pos (d := d) hk
  have hηp : 0 < η := by rw [hη]; positivity
  have hηu : η ≤ 1 := by rw [hη, div_le_iff₀ (by linarith)]; linarith
  have ht : 0 < τ := by rw [hτ]; positivity
  have hkt : (k:ℝ)*τ ≤ 1 := by
    rw [hτ, show (k:ℝ) * (η/(2*k)) = η/2 by field_simp]
    linarith
  obtain ⟨hlen,_,E,heE,hμ,hgood⟩ := Adaptive.reduction μ g w τ B (10000*k) C d
    (fun ω => (T ω).H) pilots hw hsum ht hkt hk le_rfl hB hC hCB (by positivity) hdB hone hp
  constructor
  · have hn' : 0 < n := by
      have hz : (0:ℝ) < n := by
        rw [hn]
        exact lt_of_lt_of_le (by positivity) (FitCost.samples_sufficient Cf R η r)
      exact_mod_cast hz
    have hfail : μ.real Eᶜ ≤ 3/100 := by rw [probReal_compl_eq_one_sub heE]; linarith
    let G := success T w hr P η R ε
    have hb' : (μ.prod ν).real Gᶜ ≤ 8/100 := by
      refine Success.two_stage μ ν Eᶜ Gᶜ heE.compl hmeas.compl hfail ?_
      intro ω hω
      have ok := hgood ω (Set.notMem_compl_iff.mp hω)
      obtain ⟨fam,inp⟩ := hmodel ω ok
      obtain ⟨F,hF,hfresh⟩ := inp.fresh hηp hηu hR hdim hA hc hn
      refine le_trans (measureReal_mono ?_) hF
      intro t ht'
      by_contra h
      have hok : AdaptiveOK g w τ B (↑(10000*k : ℕ)) (refs (T ω) τ B) := by
        push_cast
        exact ok
      exact ht' (fit_on_success fam hok hfresh hw hsum hk hn' hr hr' he hη hτ
        (by linarith) hκ hC₀ hscale (by omega) t h)
    rw [probReal_compl_eq_one_sub (show MeasurableSet G from hmeas)] at hb'
    change 9/10 ≤ (μ.prod ν).real G
    linarith
  · intro ω
    refine ⟨hlen ω, ?_⟩
    have hcost := cost_from_calls (s := s) (T ω).H (pilots ω) (op ω) hd hk hb hD he he'
      hC hCB hη hτ (hsize ω) (hp ω) (hop ω) (hpr ω) hr' hR hRr hCf hCfB (ht₂ ω)
    simpa only [← hn] using hcost

end
end GMM.Pipeline
#print axioms GMM.Pipeline.main_reduction
end PartMain


/-! ## RankOne -/
section PartRankOne


namespace GMM.Blocks
noncomputable section

/-- A single unit feature coefficient vector is a feasible PSD predictor.
The reference weights h may already be relative to the sampling envelope. -/
theorem rank_one_score {J m r : ℕ} {X : Type*} (e : Fin r ≃ Coord J m)
    (h : Fin J → X → ℝ) (v : Fin J → X → Vec m) (j : Fin J) (c : Vec m)
    (hc : ∑ a, c a ^ 2 = 1) :
    ∃ x ∈ region e,
      Fit.score (fun y => compress e (feature (fun i => h i y) (fun i => v i y) 1)) x =
        fun y => h j y * (dot c (v j y)) ^ 2 := by
  let w : Fin 1 → ℝ := fun _ => 1
  let σ : Fin 1 → Fin J := fun _ => j
  let coeff : Fin 1 → Vec m := fun _ => c
  have ha : feasible (assign w σ coeff) :=
    feasible_assign w σ coeff (fun _ => zero_le_one) (by simp [w]) (fun _ => hc)
  refine ⟨compress e (assign w σ coeff), compress_mem e ha, ?_⟩
  funext y
  unfold Fit.score
  rw [← model_dot e h v ha y 1, div_one, model_assign]
  simp [Composition.mix, correction, w, σ, coeff]

#print axioms rank_one_score

end
end GMM.Blocks
end PartRankOne


/-! ## PSDTrial -/
section PartPSDTrial



/-! ## Instantiation of the linear family by symmetric PSD blocks

Work relative to the sampling envelope. The reference density ratios
are h, so the pointwise sum of the reference-weighted squared feature
norms is R. The remaining analytic input is isolated in SpectralData.
-/
namespace GMM.Pipeline
noncomputable section
open MeasureTheory Finset GMM.Blocks GMM.Optimize
open GMM.Composition (mix)
variable {k n r J m d L : ℕ} {X Y Ξ : Type*} [MeasurableSpace X]
  [PseudoMetricSpace Y] [MeasurableSpace Ξ]

def coordinatesOf (e : Fin r ≃ Coord J m) (h : Fin J → X → ℝ)
    (v : Fin J → X → Vec m) (x : X) : Fit.V r :=
  compress e (feature (fun j => h j x) (fun j => v j x) 1)

omit [MeasurableSpace X] in
/-- Normalizing a finite polynomial whose coefficient norm is known. -/
theorem normalized_rank_one (e : Fin r ≃ Coord J m) (h : Fin J → X → ℝ)
    (v : Fin J → X → Vec m) (j : Fin J) (a : Vec m) (P : X → ℝ) {M : ℝ}
    (hM : 0 < M) (hmass : ∑ i, (a i)^2 = M)
    (hp : ∀ x, P x ^ 2 = h j x * (dot a (v j x)) ^ 2) :
    ∃ A ∈ region e, Fit.score (coordinatesOf e h v) A = fun x => M⁻¹ * P x^2 := by
  let c : Vec m := fun i => a i / Real.sqrt M
  have hc : ∑ i, (c i)^2 = 1 := by
    simp only [c, div_pow, ← sum_div, Real.sq_sqrt hM.le, hmass, div_self hM.ne']
  obtain ⟨A,hA,ha⟩ := rank_one_score e h v j c hc
  refine ⟨A,hA,ha.trans ?_⟩
  funext x
  have hd : dot c (v j x) = dot a (v j x) / Real.sqrt M := by
    simp only [c, dot, div_mul_eq_mul_div, ← sum_div]
  rw [hp,hd,div_pow,Real.sq_sqrt hM.le,div_eq_mul_inv]
  ring

/-- An explicit generating function and the two Parseval identities for
a degree-truncated expansion. Means and eigenvalues use whitened coordinates.
These facts must be proved for the application to Gaussian densities. -/
def SpectralData (d : ℕ) (b : Measure X) (p : X → ℝ) (h : Fin J → X → ℝ)
    (v : Fin J → X → Vec m) (u κ : ℝ) (L : ℕ) : Prop :=
  ∃ (f P : X → ℝ) (deg : ℕ → ℕ) (c : ℕ → ℝ)
    (z eig : Fin d → ℝ) (a : ℝ) (j : Fin J) (q : Vec m),
    p = (fun x => f x ^ 2) ∧ Integrable (fun x => P x ^ 2) b ∧
    Integrable (fun x => (f x - P x) ^ 2) b ∧
    (∀ i, 0 < eig i) ∧ u = Geometry.spectralH z eig ∧ a^2 ≤ 1 ∧
    Summable (fun i => ((2*κ*u)⁻¹)^(deg i) * (c i)^2) ∧
    (∑' i, ((2*κ*u)⁻¹)^(deg i) * (c i)^2) = Hermite.generated ((2*κ*u)⁻¹) a
      (fun i => (eig i - 1)/(1 + eig i)) (fun i => z i/(1 + eig i)) ∧
    (∫ x, (f x - P x)^2 ∂b) = ∑' i, (if 2*L ≤ deg i then (c i)^2 else 0) ∧
    (∑ i, (q i)^2) = (∫ x, P x ^ 2 ∂b) ∧
    (∀ x, P x ^ 2 = h j x * (dot q (v j x)) ^ 2)

theorem spectral_expansion {b : Measure X} {p : X → ℝ}
    {h : Fin J → X → ℝ} {v : Fin J → X → Vec m} {u κ C : ℝ}
    (e : Fin r ≃ Coord J m) (hd : SpectralData d b p h v u κ L)
    (hu : 0 < u) (hκ : 9 ≤ κ) (hC : 4*κ ≤ C) (hs : C*u < 1) :
    Expansion b p (coordinatesOf e h v) (region e) u κ L := by
  obtain ⟨f,P,deg,c,z,eig,a,j,q,hp,hi,he,heig,hgeo,ha,hsum,hgen,htr,hm,hpoly⟩ := hd
  have hsmall : 4*κ*u ≤ 1 := (mul_le_mul_of_nonneg_right hC hu.le).trans hs.le
  refine ⟨f,P,deg,c,hp,hi,he,hsum,?_,htr.le,fun hM =>
    normalized_rank_one e h v j q P hM hm hpoly⟩
  rw [hgen]
  exact Hermite.generated_bound z eig heig hu hgeo hκ hsmall ha

/-- Orthonormality relative to the envelope and the concrete coordinates. -/
structure System (T : Trial X Y Ξ k n n r) (e : Fin r ≃ Coord J m)
    (h : Fin J → X → ℝ) (v : Fin J → X → Vec m) (R : ℝ) : Prop where
  K : T.K = region e
  Z : T.Z = coordinatesOf e h v
  radius : T.R = R
  size : R = (J:ℝ) * m
  nonnegative : ∀ j x, 0 ≤ h j x
  integrable : ∀ j a b, Integrable (fun x => h j x * v j x a * v j x b) T.base
  orthonormal : ∀ j a b, (∫ x, h j x * v j x a * v j x b ∂T.base) = if a = b then 1 else 0
  envelope_eq : ∀ x, envelope (fun j => h j x) (fun j => v j x) R = 1

variable {T : Trial X Y Ξ k n n r} {e : Fin r ≃ Coord J m}
  {h : Fin J → X → ℝ} {v : Fin J → X → Vec m} {R : ℝ}

omit [PseudoMetricSpace Y] [MeasurableSpace Ξ] in
theorem System.density (sys : System T e h v R) {A : Fit.V r} (hA : A ∈ T.K) :
    Density T.base (Fit.score T.Z A) := by
  rw [sys.K] at hA
  have ha : Blocks.feasible (expand e A) := hA
  have hs : Fit.score T.Z A = model h v (expand e A) := by
    rw [sys.Z]
    funext x
    have hm := model_dot e h v ha x 1
    rw [div_one, compress_expand] at hm
    exact hm.symm
  rw [hs]
  obtain ⟨hp,hi,hm⟩ := model_density T.base h v sys.nonnegative sys.integrable sys.orthonormal ha
  exact ⟨hi,hp,hm⟩

omit [PseudoMetricSpace Y] [MeasurableSpace Ξ] in
theorem System.bound (sys : System T e h v R) (hr : 0 < R) (x : X) :
    ‖(WithLp.toLp 2 (T.Z x) : H r)‖ ≤ R := by
  rw [sys.Z]
  have hb : 0 < envelope (fun j => h j x) (fun j => v j x) R := by
    rw [sys.envelope_eq]; norm_num
  have ha := feature_norm e (fun j => sys.nonnegative j x) (fun j => v j x) hr hb
  rw [sys.envelope_eq] at ha
  exact ha

omit [PseudoMetricSpace Y] [MeasurableSpace Ξ] in
theorem System.projector (sys : System T e h v R) (hr : 0 < R) (η : ℝ) :
    ∃ P, Projector T.K P (η^2/(16*R^2)) := by
  have hm : 0 < (J:ℝ)*m := by rwa [← sys.size]
  rw [sys.K]
  exact projector_exists (region_convex e) (region_closed e) (region_nonempty e hm) (by positivity)

/-- Primitive fitting assumptions for the PSD specialization. In particular
the classifier family, unit ball, density normalization and truncation error
are derived from coordinates, orthonormality and the spectral identities. -/
def PSDInputs (d : ℕ) (ν : Measure Ξ) (T : Trial X Y Ξ k n n r)
    (g : Fin k → Y) (w : Fin k → ℝ) (ys : List Y) (P : H r → H r)
    (κ C η R A : ℝ) (L : ℕ) : Prop :=
  ∃ (J m : ℕ) (e : Fin r ≃ Coord J m) (h : Fin J → X → ℝ) (v : Fin J → X → Vec m),
    System T e h v R ∧
    (∀ i, Density T.base (T.p i)) ∧
    (∀ i, ∀ y ∈ ys, dist (g i) y = 0 →
      ∃ (j : Fin J) (a : Vec m), (∑ l, (a l)^2) = (1:ℝ) ∧ T.p i = fun x => h j x * (dot a (v j x))^2) ∧
    (∀ i, ∀ y ∈ ys, 0 < dist (g i) y → C * dist (g i) y < 1 →
      SpectralData d T.base (T.p i) h v (dist (g i) y) κ L) ∧
    (∀ u, Measurable (Fit.score T.Z u)) ∧ (∀ t i, ∃ x, T.z t i = T.Z x) ∧
    Projector T.K P (η^2/(16*R^2)) ∧ Concentration.Expected ν T.base (mix w T.p) T.Z T.z T.z' R A

theorem PSDInputs.reduce {ν : Measure Ξ} {g : Fin k → Y} {w : Fin k → ℝ} {ys : List Y}
    {P : H r → H r} {κ C η A : ℝ}
    (hyp : PSDInputs d ν T g w ys P κ C η R A L)
    (hr : 0 < R) (hκ : 9 ≤ κ) (hC : 4*κ ≤ C) :
    Family T g ys κ C L ∧ FitInputs ν T w P η R A := by
  obtain ⟨J,m,e,h,v,sys,hd,hex,hspec,hmeas,hz,hP,he⟩ := hyp
  have hm : 0 < (J:ℝ)*m := by rwa [← sys.size]
  constructor
  · refine ⟨hd,fun _ ha => sys.density ha,?_,?_,?_,?_,?_⟩
    · rw [sys.K]; exact region_convex e
    · rw [sys.K]; exact region_unit e
    · rw [sys.K]; exact region_nonempty e hm
    · intro i y hy heq
      obtain ⟨j,a,ha,hp⟩ := hex i y hy heq
      rw [sys.K, sys.Z, hp]
      exact rank_one_score e h v j a ha
    · intro i y hy hu hs
      rw [sys.K,sys.Z]
      exact spectral_expansion e (hspec i y hy hu hs) hu hκ hC hs
  · refine ⟨sys.radius,hmeas,?_,hP,he⟩
    intro t i
    obtain ⟨x,hx⟩ := hz t i
    rw [hx]
    exact sys.bound hr x

end
end GMM.Pipeline
#print axioms GMM.Pipeline.System.projector
#print axioms GMM.Pipeline.PSDInputs.reduce
end PartPSDTrial


/-! ## TreeMain -/
section PartTreeMain



namespace GMM.Pipeline
noncomputable section
open MeasureTheory Finset GMM.Adaptive GMM.Schedule GMM.Dimension GMM.Fit
open GMM.Optimize (H)
variable {k d n r B s D : ℕ} {X Y Ω Ξ : Type*}
  [MeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- A version of main_reduction starting with the checked finite tree and
the failure events for the shared batch and each visited node. The input
hevents is the place where the probabilistic and geometric analysis of
the local Gaussian calls is still required. -/
theorem tree_reduction {W : Type*} [PseudoMetricSpace W]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : Ω → Trial X Y Ξ k n n r) (g : Fin k → Y) (w : Fin k → ℝ)
    (U : Ω → ℕ → TreeEvent.Call W Y k)
    (P : Ω → H r → H r) (pilots : Ω → ℕ → ℕ) (op : Ω → ℕ → ℝ)
    (pairs fitWork : Ω → ℝ)
    {ε η τ C c C₀ κ A Cf R : ℝ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hb : 20001*d*k ≤ B) (hD : D+2+1 ≤ B)
    (hr : 0 < r) (hr' : r ≤ coordinates d k) (hR : 1 ≤ R) (hRr : R ≤ r)
    (hdim : (r:ℝ) ≤ R^2)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hη : η = ε/(12*coordinates d k)) (hτ : τ = η/(2*k))
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hc' : 0 ≤ c) (hC : 267 ≤ C) (hcoeff : 89*(c+1) ≤ C) (hCB : 100*C ≤ B) (hκ : 9 ≤ κ)
    (hC₀ : 4*κ ≤ C₀) (hscale : 6*C₀ ≤ (B:ℝ)^5)
    (hA : 0 ≤ A) (hc : (50*A)^2 ≤ Cf) (hCf : 1 ≤ Cf) (hCfB : Cf ≤ B)
    (hn : n = FitCost.samples Cf R η r)
    (hlist : ∀ ω, ∀ j < scales τ, (T ω).H j =
      TreeEvent.output (U ω j) d (precision B (10000*k) j) (threshold τ j))
    (hevents : ∀ j < scales τ,
      C * ((d:ℝ)^2 + Real.log (400 * (2:ℝ)^j)) * precision B (10000*k) j^(6120*k) /
          (threshold τ j)^2 ≤ (batch B τ k j : ℝ) →
      TreeEvent.Events μ (fun ω => U ω j) g w d (precision B (10000*k) j)
        (threshold τ j) c (rate j / 400))
    (hcalls : ∀ ω, ∀ j < scales τ,
      let b := precision B (10000*k) j
      let u := threshold τ j
      let N := (TreeCost.nodes b u d k : ℝ)
      (pilots ω j:ℝ) ≤ N * TreeCost.pilots b u ∧
      op ω j ≤ N * TreeCost.nodeWork B b u k (batch B τ k j) s D)
    (hpr : ∀ ω, pairs ω ≤ (B:ℝ)^((s+400000)*k) *
      ((pool τ (precision B (10000*k)) (T ω).H).length : ℝ)^2)
    (ht₂ : ∀ ω, fitWork ω ≤ FitCost.work ((B:ℝ)^k) Cf R η r s)
    (hmodel : ∀ ω, AdaptiveOK g w τ B (10000*k) (refs (T ω) τ B) →
      PSDInputs d ν (T ω) g w (refs (T ω) τ B) (P ω) κ C₀ η R A (10000*k))
    (hmeas : MeasurableSet (success T w hr P η R ε)) :
    9/10 ≤ (μ.prod ν).real (success T w hr P η R ε) ∧
    ∀ ω, (refs (T ω) τ B).length ≤ k ∧
      (∑ j ∈ range (scales τ), ((batch B τ k j : ℝ) + pilots ω j)) + 2 * (n:ℝ) ≤
        (B:ℝ)^(k*(s+400000+(D+2)+7003+80007)) * (1/ε)^2 ∧
      ((∑ j ∈ range (scales τ), op ω j) + pairs ω) + fitWork ω ≤
        (B:ℝ)^(k*(s+400000+(D+2)+7003+120010)) * (1/ε)^2 * Real.log (2/ε) := by
  have hprod : 20001 * (d*k) ≤ B := by rwa [← Nat.mul_assoc]
  have hdk' : 1 ≤ d*k := Nat.mul_pos hd hk
  have hB : (404:ℝ) ≤ B := by exact_mod_cast (show 404 ≤ B by omega)
  have hdk : (d:ℝ) * k ≤ B := by exact_mod_cast (show d*k ≤ B by omega)
  have hcp : (1:ℝ) ≤ coordinates d k := by exact_mod_cast coords_pos (d := d) hk
  have hkp : (0:ℝ) < k := by exact_mod_cast hk
  have ht : 0 < τ := by rw [hτ,hη]; positivity
  have hL : 0 < 10000*(k:ℝ) := by positivity
  have cost (ω : Ω) (j : ℕ) (hj : j < scales τ) :=
    TreeCost.at_scale (q := s+400000) hB ht hL hj hd hk hdk (by omega) hC
      (hcalls ω j hj).1 (hcalls ω j hj).2
  refine main_reduction (s := s) (D := D+2) μ ν T g w P pilots op pairs fitWork
    hd hk hb hD hr hr' hR hRr hdim he he' hη hτ hw hsum (by linarith) hCB (by linarith) hC₀ hscale
    hA hc hCf hCfB hn ?_ ?_ (fun ω j hj => (cost ω j hj).1) (fun ω j hj => (cost ω j hj).2)
    hpr ht₂ (fun ω ok => (hmodel ω ok).reduce (by linarith) hκ hC₀) hmeas
  · intro j hj hbatch
    have hl : (B:ℝ) ≤ precision B (10000*k) j :=
      (target_ge (by linarith : (0:ℝ) < B) hL j).trans
        (target_dyadic (by linarith : (1:ℝ) ≤ B) hL j).1
    have hu : threshold τ j ≤ 1 := (mem_scales ht).mp hj
    have hw' : 0 < threshold τ j := by unfold threshold; positivity
    have ha := TreeEvent.failure_bound (hevents j hj hbatch) (by linarith) hw' hu
      hd hk (hdk.trans hl) hc' hcoeff
    refine le_trans (measureReal_mono ?_) ha
    intro ω hbad
    change ¬SingleOK g w τ B (10000*k) j ((T ω).H j) at hbad
    rw [hlist ω j hj] at hbad
    exact hbad
  · intro ω j hj
    rw [hlist ω j hj]
    exact TreeEvent.length_output _ _ _ _

end
end GMM.Pipeline
#print axioms GMM.Pipeline.tree_reduction
end PartTreeMain

