module
public import GMM
public import GMMExtras
public import GMMNode
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.SetTheory.Cardinal.SchroederBernstein

@[expose] public section

section PartAxisCoeff
noncomputable section
namespace GMM.Hermite
open Polynomial GMM.Interpolation

/-- The unnormalized heat polynomial in the mean parameter. -/
def axisMoment (x y : ℝ) (n : ℕ) := (W x (X^n)).eval y

/-- The degree-n Hermite coefficient of a normalized Gaussian overlap,
divided by its constant coefficient (the affinity). -/
def axisCoeff (x y : ℝ) (n : ℕ) := axisMoment x y n / Real.sqrt (n.factorial:ℝ)

@[simp] theorem axisMoment_zero (x y : ℝ) : axisMoment x y 0 = 1 := by
  simp [axisMoment]

@[simp] theorem axisMoment_one (x y : ℝ) : axisMoment x y 1 = y := by
  unfold axisMoment
  rw [pow_succ', W_xmul]
  simp

theorem axisMoment_succ (x y : ℝ) (n : ℕ) :
    axisMoment x y (n+2) = y * axisMoment x y (n+1) + x * ((n:ℝ)+1) * axisMoment x y n := by
  unfold axisMoment
  rw [pow_succ' _ (n+1), W_xmul,derivative_X_pow,W_cmul]
  simp only [Nat.add_sub_cancel,eval_add,eval_mul,eval_X,eval_C,Nat.cast_add,Nat.cast_one]
  ring

end GMM.Hermite
end
end PartAxisCoeff

section PartAxisIntegral
noncomputable section
namespace GMM.Hermite
open Polynomial MeasureTheory ProbabilityTheory GMM.Interpolation GMM.Gaussian GMM.Geometry

private theorem integral_axis_basis (m v : ℝ) (hv : 0 < v) (n : ℕ) :
    Integrable (fun x => Gaussian.axis m v x * basis1 n x) volume ∧
      (∫ x, Gaussian.axis m v x * basis1 n x) = axisCoeff (v + (-1)) m n := by
  have hv' := (Real.toNNReal_pos.mpr hv).ne'
  obtain ⟨hi,he⟩ := polynomial_gaussian (probPoly n) m v.toNNReal
  have hm := (measurable_gaussianPDFReal m v.toNNReal).ennreal_ofReal
  have hf : ∀ᵐ x ∂(volume : Measure ℝ), ENNReal.ofReal (gaussianPDFReal m v.toNNReal x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hd : gaussianReal m v.toNNReal = volume.withDensity
      (fun x => ENNReal.ofReal (gaussianPDFReal m v.toNNReal x)) := gaussianReal_of_var_ne_zero _ hv'
  rw [hd] at hi he
  have hI := (integrable_withDensity_iff_integrable_smul' hm hf).mp hi
  rw [integral_withDensity_eq_integral_toReal_smul hm hf] at he
  simp only [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),smul_eq_mul] at hI he
  simp only [Gaussian.axis,basis1,← mul_div_assoc]
  refine ⟨hI.div_const _,?_⟩
  rw [integral_div,he,Real.coe_toNNReal v hv.le,probPoly,W_comp]
  rfl

/-- Exact Hermite coefficients of the Gaussian square-root overlap. -/
theorem axis_coeff (m e : ℝ) (he : 0 < e) (n : ℕ) :
    Integrable (fun x => Real.sqrt (Gaussian.axis m e x * Gaussian.axis 0 1 x) * basis1 n x) volume ∧
      (∫ x, Real.sqrt (Gaussian.axis m e x * Gaussian.axis 0 1 x) * basis1 n x) =
        Real.exp (-(Geometry.axisCost m e)) * axisCoeff ((e-1)/(1+e)) (m/(1+e)) n := by
  obtain ⟨hi,hv⟩ := integral_axis_basis (midMean m e) (midVar e) (midVar_pos he) n
  have h : midVar e + -1 = (e-1)/(1+e) := by
    unfold midVar
    field_simp
    ring
  simp_rw [axis_affinity m _ he,mul_assoc]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,hv,h,midMean]

#print axioms GMM.Hermite.axis_coeff
end GMM.Hermite
end
end PartAxisIntegral

section PartTensorParseval
noncomputable section
namespace GMM.Hermite
open GMM.Fit GMM.Geometry GMM.Pipeline GMM.Blocks GMM.Taylor MeasureTheory Finset
variable {d : ℕ}

def tensorCoeff (m e : V d) (ξ : Fin d → ℕ) : ℝ :=
  Real.exp (-(∑ i, axisCost (m i) (e i))) *
    ∏ i, axisCoeff ((e i - 1)/(1 + e i)) (m i/(1 + e i)) (ξ i)

/-- The overlap integral factors into one-dimensional Hermite coefficients. -/
theorem tensor_coeff (m e : V d) (he : ∀ i, 0 < e i) (ξ : Fin d → ℕ) :
    Integrable (fun y => Real.sqrt (Gaussian.pdf m e y * Gaussian.standard y) * tensor ξ y) volume ∧
    (∫ y, Real.sqrt (Gaussian.pdf m e y * Gaussian.standard y) * tensor ξ y) =
      tensorCoeff m e ξ := by
  let f := fun i x => Real.sqrt (Gaussian.axis (m i) (e i) x * Gaussian.axis 0 1 x) * basis1 (ξ i) x
  have h (i : Fin d) := axis_coeff (m i) (e i) (he i) (ξ i)
  have hprod : (fun y => Real.sqrt (Gaussian.pdf m e y * Gaussian.standard y) * tensor ξ y) =
      fun y => ∏ i, f i (y i) := by
    funext y
    unfold Gaussian.standard Gaussian.pdf tensor
    simp only [Pi.one_apply,Pi.zero_apply]
    rw [← prod_mul_distrib,Real.sqrt_prod _ (fun i _ =>
      mul_nonneg (Gaussian.axis_pos _ _ (he i)).le (Gaussian.axis_pos _ _ one_pos).le),
      ← prod_mul_distrib]
  rw [hprod,volume_pi]
  refine ⟨Integrable.fintype_prod (f := f) fun i => (h i).1,?_⟩
  rw [integral_fintype_prod_eq_prod f,tensorCoeff,← sum_neg_distrib,Real.exp_sum,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => (h i).2

#print axioms tensor_coeff

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {p h : Ω → ℝ} {Y Z : Ω → V d} {m e : V d}

private theorem standard_transfer (hh : Density μ h) (hhm : Measurable h)
    (hY : Whitens μ h Y) (f : V d → ℝ) {c : ℝ}
    (hi : Integrable (fun y => Gaussian.standard y * f y) volume)
    (hc : (∫ y, Gaussian.standard y * f y) = c) :
    Integrable (fun x => h x * f (Y x)) μ ∧ (∫ x, h x * f (Y x) ∂μ) = c := by
  have hm : Measurable (fun y : V d => ENNReal.ofReal (Gaussian.standard y)) :=
    (Gaussian.pdf_measurable (0 : V d) 1).ennreal_ofReal
  have hf : ∀ᵐ y ∂(volume : Measure (V d)), ENNReal.ofReal (Gaussian.standard y) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hif : Integrable f (standard d) := by
    rw [← Gaussian.standard_law,Gaussian.law]
    apply (integrable_withDensity_iff_integrable_smul' hm hf).mpr
    simpa only [ENNReal.toReal_ofReal (Gaussian.standard_pos _).le,
      smul_eq_mul] using hi
  have hcf : (∫ y, f y ∂standard d) = c := by
    rw [← Gaussian.standard_law,Gaussian.law,integral_withDensity_eq_integral_toReal_smul hm hf]
    simpa only [ENNReal.toReal_ofReal (Gaussian.standard_pos _).le,
      smul_eq_mul] using hc
  have hfin : ∀ᵐ x ∂μ, ENNReal.ofReal (h x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold Whitens at hY
  have hi' := (integrable_withDensity_iff_integrable_smul' hhm.ennreal_ofReal hfin).mp
    ((hY.integrable_comp hif.aestronglyMeasurable).mpr hif)
  rw [← hY.map_eq] at hcf hif
  rw [integral_map hY.measurable.aemeasurable hif.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hhm.ennreal_ofReal hfin] at hcf
  simpa only [Function.comp_apply,ENNReal.toReal_ofReal (hh.nonnegative _),smul_eq_mul]
    using And.intro hi' hcf

/-- The same coefficient identity on any measure space in whitening coordinates. -/
theorem Whitens.tensor_coeff (hh : Density μ h) (hhm : Measurable h) (hY : Whitens μ h Y)
    (he : ∀ i, 0 < e i) (hy : ∀ x i, Y x i = m i + Real.sqrt (e i)*Z x i)
    (ξ : Fin d → ℕ) :
    let f := rootModel h (fun t => logRoot e (Y t) (Z t))
    Integrable (fun x => f x * Real.sqrt (h x) * tensor ξ (Y x)) μ ∧
    (∫ x, f x * Real.sqrt (h x) * tensor ξ (Y x) ∂μ) = tensorCoeff m e ξ := by
  let r := fun y => Real.exp (logRoot e y (Gaussian.residual m e y)) * tensor ξ y
  have hr : (fun y => Real.sqrt (Gaussian.pdf m e y * Gaussian.standard y) * tensor ξ y) =
      fun y => Gaussian.standard y * r y := by
    funext y
    rw [Real.sqrt_mul (Gaussian.pdf_pos _ _ he).le,
      Gaussian.log_ratio m e y _ he (Gaussian.diagonal_residual m e y he),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
    unfold r
    rw [mul_right_comm (Real.sqrt _),Real.mul_self_sqrt (Gaussian.standard_pos _).le,mul_assoc]
  have ha := GMM.Hermite.tensor_coeff m e he ξ
  rw [hr] at ha
  have hz (x) : Gaussian.residual m e (Y x) = Z x := by
    funext i
    rw [Gaussian.residual,hy x i,add_sub_cancel_left,mul_comm,
      mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (he i)).ne']
  have hb := standard_transfer hh hhm hY r ha.1 ha.2
  have hh' (x) : h x * r (Y x) =
      rootModel h (fun t => logRoot e (Y t) (Z t)) x * Real.sqrt (h x) * tensor ξ (Y x) := by
    unfold r rootModel
    rw [hz,mul_right_comm (Real.sqrt _),Real.mul_self_sqrt (hh.nonnegative x),mul_assoc]
  simp_rw [hh'] at hb
  exact hb

#print axioms Whitens.tensor_coeff

def coeffVector (m e : V d) (n : ℕ) : Vec ((d+n).choose n) :=
  fun i => tensorCoeff m e (index d n i)

/-- Orthogonal projection onto all Hermite polynomials of total degree at most n. -/
theorem Whitens.truncation_error (hh : Density μ h) (hp : Density μ p)
    (hhm : Measurable h) (hY : Whitens μ h Y)
    (he : ∀ i, 0 < e i) (hy : ∀ x i, Y x i = m i + Real.sqrt (e i)*Z x i)
    (hrat : p = fun x => (rootModel h (fun t => logRoot e (Y t) (Z t)) x)^2) (n : ℕ) :
    let f := rootModel h (fun t => logRoot e (Y t) (Z t))
    let P := fun x => Real.sqrt (h x) * dot (coeffVector m e n) (vector n (Y x))
    Integrable (fun x => (f x - P x)^2) μ ∧
    (∫ x, (f x - P x)^2 ∂μ) = 1 - ∑ i, (coeffVector m e n i)^2 := by
  intro f P
  let q := coeffVector m e n
  let F := fun i x => f x * Real.sqrt (h x) * tensor (index d n i) (Y x)
  have hF (i) : Integrable (F i) μ ∧ (∫ x, F i x ∂μ) = q i :=
    Whitens.tensor_coeff hh hhm hY he hy (index d n i)
  have hprod : (fun x => f x * P x) = fun x => ∑ i, q i * F i x := by
    funext x
    unfold P dot
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold q F vector
    ring
  have hcross : Integrable (fun x => f x * P x) μ ∧
      (∫ x, f x * P x ∂μ) = ∑ i, (q i)^2 := by
    rw [hprod]
    have hi (i) := (hF i).1.const_mul (q i)
    refine ⟨integrable_finsetSum _ fun i _ => hi i,?_⟩
    rw [integral_finsetSum _ fun i _ => hi i]
    exact sum_congr rfl fun i _ => by rw [integral_const_mul,(hF i).2,sq]
  have hsq : (fun x => P x^2) = fun x => h x * (dot q (vector n (Y x)))^2 := by
    funext x
    exact (mul_pow _ _ 2).trans (congrArg (fun b => b * (dot q (vector n (Y x)))^2)
      (Real.sq_sqrt (hh.nonnegative x)))
  obtain ⟨hi,hm⟩ := hY.parseval hhm hh.nonnegative n q
  rw [← hsq] at hi hm
  have hex : (fun x => (f x - P x)^2) = fun x => p x + P x^2 - 2*(f x * P x) := by
    funext x
    rw [congrFun hrat x]
    unfold f
    ring
  rw [hex]
  have hs : Integrable (fun x => p x + P x^2) μ := hp.integrable.add hi
  refine ⟨hs.sub (hcross.1.const_mul 2),?_⟩
  rw [integral_sub hs (hcross.1.const_mul 2),integral_add hp.integrable hi,
    integral_const_mul,hcross.2,← hm,hp.mass]
  change 1 + ∑ i, q i ^ 2 - 2 * (∑ i, q i ^ 2) = 1 - ∑ i, q i ^ 2
  ring

#print axioms Whitens.truncation_error

/-- Removing the finite enumeration of low total degrees from a convergent sum. -/
theorem high_degree (c : (Fin d → ℕ) → ℝ) (hc : HasSum (fun ξ => (c ξ)^2) 1) (n : ℕ) :
    (∑' ξ : Fin d → ℕ, if n+1 ≤ ∑ i, ξ i then (c ξ)^2 else 0) =
      1 - ∑ i, (c (index d n i))^2 := by
  let I := univ.image (index d n)
  have hmem (ξ : Fin d → ℕ) : ξ ∈ I ↔ ∑ i, ξ i ≤ n := by
    change ξ ∈ I ↔ ξ ∈ {a : Fin d → ℕ | ∑ i, a i ≤ n}
    rw [← index_range]
    simp [I,Set.mem_range]
  let f := fun ξ : Fin d → ℕ => if ∑ i, ξ i ≤ n then (c ξ)^2 else 0
  have hf : HasSum f (∑ i, (c (index d n i))^2) := by
    have hs : HasSum f (∑ ξ ∈ I, f ξ) := hasSum_sum_of_ne_finset_zero fun ξ hξ => by
      exact ite_eq_right (mt (hmem ξ).mpr hξ)
    have he : (∑ ξ ∈ I, f ξ) = ∑ i, (c (index d n i))^2 := by
      rw [show I = univ.image (index d n) from rfl,sum_image (index_injective d n).injOn]
      refine sum_congr rfl fun i _ => ?_
      exact ite_eq_left (enumerate d n i).2
    exact he ▸ hs
  have hs := (hc.sub hf).tsum_eq
  refine Eq.trans (tsum_congr fun ξ => ?_) hs
  by_cases ht : ∑ i, ξ i ≤ n
  · rw [ite_eq_right (by omega)]
    simp [f,ht]
  · rw [ite_eq_left (by omega)]
    simp [f,ht]

#print axioms high_degree

private theorem correction_term (m e : ℝ) (he : 0 < e) :
    -Real.log (1-((e-1)/(1+e))^2)/2 + (m/(1+e))^2/(1-(e-1)/(1+e)) =
      2 * axisCost m e := by
  have h : 1-((e-1)/(1+e))^2 = ((1+e)/(2*Real.sqrt e))⁻¹ ^ 2 := by
    rw [inv_div,div_pow,div_pow,mul_pow,Real.sq_sqrt he.le]
    field_simp
    ring
  have h' : 1-(e-1)/(1+e) = 2/(1+e) := by
    field_simp
    ring
  rw [h,h',Real.log_pow,Real.log_inv,axisCost,penalty]
  push_cast
  field_simp
  ring

/-- At unit weight the Gaussian moment factor cancels the squared affinity. -/
theorem generated_one (m e : V d) (he : ∀ i, 0 < e i) :
    generated 1 (Real.exp (-(∑ i, axisCost (m i) (e i))))
      (fun i => (e i - 1)/(1 + e i)) (fun i => m i/(1 + e i)) = 1 := by
  unfold generated
  simp only [one_mul,correction_term _ _ (he _)]
  rw [← mul_sum,← Real.exp_nat_mul,← Real.exp_add]
  convert Real.exp_zero using 2
  push_cast
  ring

#print axioms generated_one

variable {L : ℕ} {C : ℝ}

/-- Every admissible weight (including 1) is in Mehler's convergence domain. -/
theorem correction_domain (m e : V d) (he : ∀ i, 0 < e i)
    (hu : 0 < spectralH m e) (hs : 4*9*spectralH m e ≤ 1)
    {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ (2*9*spectralH m e)⁻¹) (i : Fin d) :
    |s*((e i - 1)/(1 + e i))| ≤ 1/2 := by
  let x := fun i => (e i - 1)/(1 + e i)
  let y := fun i => m i/(1 + e i)
  have h : meanError x + meanError y ≤ 9 * spectralH m e :=
    correction_small m e he (by linarith)
  have hi : |x i| ≤ meanError x := by
    rw [meanError,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i))
  have hx : |x i| ≤ 9*spectralH m e := by
    have hy : 0 ≤ meanError y := Real.sqrt_nonneg _
    linarith
  rw [abs_mul,abs_of_nonneg hs₀]
  refine (mul_le_mul hs₁ hx (abs_nonneg _) (by positivity)).trans ?_
  rw [← div_eq_inv_mul,div_le_iff₀ (by positivity)]
  linarith

/-- Quantitative truncation once the two independent series evaluations are known. -/
theorem truncation_from_series (hh : Density μ h) (hp : Density μ p)
    (hhm : Measurable h) (hY : Whitens μ h Y)
    (he : ∀ i, 0 < e i) (hy : ∀ x i, Y x i = m i + Real.sqrt (e i)*Z x i)
    (hrat : p = fun x => (rootModel h (fun t => logRoot e (Y t) (Z t)) x)^2)
    (hL : 5 ≤ L) (hC : 36 ≤ C) (hu : 0 < spectralH m e) (hs : C*spectralH m e < 1)
    (h₁ : HasSum (fun ξ => (tensorCoeff m e ξ)^2) 1)
    (h₂ : HasSum (fun ξ => ((2*9*spectralH m e)⁻¹)^(∑ i, ξ i) * (tensorCoeff m e ξ)^2)
      (generated ((2*9*spectralH m e)⁻¹) (Real.exp (-(∑ i, axisCost (m i) (e i))))
        (fun i => (e i - 1)/(1 + e i)) (fun i => m i/(1 + e i)))) :
    ∃ q : Vec ((d+(2*L-1)).choose (2*L-1)),
      let f := rootModel h (fun t => logRoot e (Y t) (Z t))
      let P := fun x => Real.sqrt (h x) * dot q (vector (2*L-1) (Y x))
      Integrable (fun x => (f x - P x)^2) μ ∧
      (∫ x, (f x - P x)^2 ∂μ) ≤ ((C*spectralH m e)^L/4)^2 := by
  have hsmall : 4*9*spectralH m e ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith : 4*9 ≤ C) hu.le).trans hs.le
  have ha : Real.exp (-(∑ i, axisCost (m i) (e i)))^2 ≤ 1 := by
    rw [← Real.exp_nat_mul,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (neg_nonpos.mpr (sum_nonneg fun i _ => term_nonneg _ (he i)))
  have hsum := h₂.tsum_eq.trans_le (generated_bound m e he hu rfl le_rfl hsmall ha)
  obtain ⟨hi,herr⟩ := Whitens.truncation_error hh hp hhm hY he hy hrat (2*L-1)
  refine ⟨coeffVector m e (2*L-1),hi,?_⟩
  apply truncation (fun ξ : Fin d → ℕ => ∑ i, ξ i) (tensorCoeff m e) hL hu
    (by norm_num : (0:ℝ) < 9) (by linarith) hs h₂.summable hsum
  have ht := high_degree _ h₁ (2*L-1)
  rw [show 2*L-1+1 = 2*L by omega] at ht
  exact (herr.trans ht.symm).le

#print axioms correction_domain
#print axioms truncation_from_series

end GMM.Hermite
end
end PartTensorParseval

section PartMehlerGrowth
noncomputable section
namespace GMM.Hermite.Series
open Finset Filter
open scoped Topology

/-- Terms of the squared-coefficient series and of its derivative. -/
def a (x y t : ℝ) (n : ℕ) := t^n * (axisMoment x y n ^ 2 / (n.factorial:ℝ))
def b (x y t : ℝ) (n : ℕ) :=
  t^n * (axisMoment x y (n+1) * axisMoment x y n / (n.factorial:ℝ))
def c (x y t : ℝ) (n : ℕ) := t^n * (axisMoment x y (n+1) ^ 2 / (n.factorial:ℝ))

variable {x y t M : ℝ}

@[simp] theorem a_zero (x y t : ℝ) : a x y t 0 = 1 := by simp [a]

theorem a_nonneg (x y : ℝ) (ht : 0 ≤ t) (n : ℕ) : 0 ≤ a x y t n := by
  unfold a
  positivity

theorem c_nonneg (x y : ℝ) (ht : 0 ≤ t) (n : ℕ) : 0 ≤ c x y t n := by
  unfold c
  positivity

theorem step (x y t : ℝ) (n : ℕ) :
    t * c x y t n = ((n:ℝ)+1)*a x y t (n+1) := by
  unfold a c
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  field_simp
  ring

private theorem recur (x y : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    ((n:ℝ)+2)*a x y t (n+2) ≤ 2*t*y^2*a x y t (n+1) +
      2*(t*x)^2*((n:ℝ)+1)*a x y t n := by
  have he := step x y t (n+1)
  push_cast at he
  rw [show (n:ℝ)+2 = n+1+1 by ring, ← he]
  unfold c a
  rw [axisMoment_succ x y n,Nat.factorial_succ,pow_succ t]
  push_cast
  have h : (y * axisMoment x y (n+1) + x * ((n:ℝ)+1) * axisMoment x y n)^2 ≤
      2*(y * axisMoment x y (n+1))^2 + 2*(x*((n:ℝ)+1)*axisMoment x y n)^2 := by
    nlinarith only [sq_nonneg (y * axisMoment x y (n+1) - x * ((n:ℝ)+1) * axisMoment x y n)]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h (show 0 ≤ ((n:ℝ)+1)*n.factorial by positivity))
    (show 0 ≤ t^n*t by positivity)) ht)
  exact le_of_eq (by field_simp)

/-- A geometric majorant, after the contribution of the mean parameter
becomes small in the normalized two-step recurrence. -/
theorem geometric (y : ℝ) (hM : 0 < M) (hx : |M*x| ≤ 3/5) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, a x y M n ≤ C*(9/10:ℝ)^n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (20*M*y^2)
  let F (n : ℕ) := a x y M n / (9/10:ℝ)^n
  obtain ⟨k,_,hk⟩ := (range (N+2)).exists_max_image F ⟨0, by simp⟩
  have bound (i : ℕ) (hi : i < N+2) : a x y M i ≤ F k*(9/10:ℝ)^i :=
    (div_le_iff₀ (by positivity)).mp (hk i (mem_range.mpr hi))
  have hC : 0 < F k := by
    have hh := bound 0 (by omega)
    simp only [a_zero,pow_zero,mul_one] at hh
    linarith
  have hx' : (M*x)^2 ≤ (3/5:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  refine ⟨F k,hC,?_⟩
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact bound _ (by omega)
  | one => exact bound _ (by omega)
  | more n h₀ h₁ =>
    by_cases h : n < N
    · exact bound _ (by omega)
    have hn : (N:ℝ) ≤ n := by exact_mod_cast (not_lt.mp h)
    have hy : 2*M*y^2 ≤ ((n:ℝ)+2)/10 := by linarith
    have hx'' : 2*(M*x)^2*((n:ℝ)+1) ≤ 2*(3/5:ℝ)^2*((n:ℝ)+2) := by gcongr; linarith
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+2 by positivity)
    apply (recur x y hM.le n).trans
    apply (add_le_add (mul_le_mul hy h₁ (a_nonneg _ _ hM.le _) (by positivity))
      (mul_le_mul hx'' h₀ (a_nonneg _ _ hM.le _) (by positivity))).trans
    rw [pow_succ, pow_add _ n 2]
    exact le_of_eq (by ring)

/-- Both the values and first moments of the nonnegative coefficient
series are summable on the slightly larger disk used for differentiation. -/
theorem summable_pair (y : ℝ) (hM : 0 < M) (hx : |M*x| ≤ 3/5) :
    Summable (a x y M) ∧ Summable (fun n : ℕ => n * a x y M n) := by
  obtain ⟨C,hC,h⟩ := geometric y hM hx
  constructor
  · exact Summable.of_nonneg_of_le (a_nonneg _ _ hM.le) h
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num)).mul_left C)
  · have hs := summable_pow_mul_geometric_of_norm_lt_one 1
      (by norm_num : ‖(9/10:ℝ)‖ < 1)
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (Nat.cast_nonneg _) (a_nonneg _ _ hM.le _)) ?_ (hs.mul_left C)
    intro n
    simpa only [pow_one,mul_left_comm (n:ℝ)] using
      mul_le_mul_of_nonneg_left (h n) (Nat.cast_nonneg (α := ℝ) n)

#print axioms GMM.Hermite.Series.summable_pair
end GMM.Hermite.Series
end
end PartMehlerGrowth

section PartMehlerDiff
noncomputable section
namespace GMM.Hermite.Series
open Finset
variable {x y M t : ℝ}

/-- The ordinary power series and its coefficientwise derivative. -/
def value (x y t : ℝ) := ∑' n, a x y t n
def slope (x y t : ℝ) := ∑' n, c x y t n
def cross (x y t : ℝ) := ∑' n, b x y t n

def da (x y t : ℝ) (n : ℕ) :=
  (n:ℝ)*t^(n-1) * (axisMoment x y n ^ 2 / (n.factorial:ℝ))

@[simp] theorem da_zero (x y t : ℝ) : da x y t 0 = 0 := by simp [da]

@[simp] theorem da_succ (x y t : ℝ) (n : ℕ) :
    da x y t (n+1) = c x y t n := by
  unfold da c
  rw [Nat.factorial_succ]
  push_cast
  field_simp

theorem da_times (x y t : ℝ) (n : ℕ) : t * da x y t n = (n:ℝ)*a x y t n := by
  cases n with
  | zero => simp
  | succ n => rw [da_succ, step]; push_cast; rfl

theorem summable_da (y : ℝ) (hM : 0 < M) (hx : |M*x| ≤ 3/5) :
    Summable (da x y M) := by
  have he : da x y M = fun n : ℕ => M⁻¹ * ((n:ℝ)*a x y M n) := by
    funext n
    rw [← da_times, inv_mul_cancel_left₀ hM.ne']
  rw [he]
  exact (summable_pair y hM hx).2.mul_left _

theorem summable_c (y : ℝ) (hM : 0 < M) (hx : |M*x| ≤ 3/5) :
    Summable (c x y M) := by
  simpa only [da_succ] using
    (summable_nat_add_iff 1).mpr (summable_da y hM hx)

theorem summable_a_at (y : ℝ) (hM : 0 < M) (hx : |M*x| ≤ 3/5) (ht : |t| ≤ M) :
    Summable (a x y t) := by
  apply Summable.of_norm_bounded (summable_pair y hM hx).1
  intro n
  rw [Real.norm_eq_abs,a,a,abs_mul,abs_pow,
    abs_of_nonneg (show 0 ≤ axisMoment x y n ^ 2 / (n.factorial:ℝ) by positivity)]
  gcongr

private theorem da_le (x y : ℝ) (ht : |t| ≤ M) (n : ℕ) :
    ‖da x y t n‖ ≤ da x y M n := by
  rw [Real.norm_eq_abs, da, abs_mul, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (show 0 ≤ axisMoment x y n ^ 2 /
    (n.factorial:ℝ) by positivity)]
  unfold da
  gcongr

theorem summable_da_at (y : ℝ) (hM : 0 < M) (hx : |M*x| ≤ 3/5) (ht : |t| ≤ M) :
    Summable (da x y t) :=
  Summable.of_norm_bounded (summable_da y hM hx) (da_le _ _ ht)

theorem series_derivative (y : ℝ) (hM : 0 < M) (hx : |M*x| ≤ 3/5)
    (ht : t ∈ Set.Ioo (-M) M) : HasDerivAt (value x y) (slope x y t) t := by
  have h := hasDerivAt_tsum_of_isPreconnected
    (g := fun n z => a x y z n) (g' := fun n z => da x y z n)
    (summable_da y hM hx) isOpen_Ioo isPreconnected_Ioo
    (fun n z _ => (hasDerivAt_pow n z).mul_const _)
    (fun n z hz => da_le x y (abs_lt.mpr hz).le n)
    ht (summable_a_at y hM hx (abs_lt.mpr ht).le) ht
  have hs : Summable (da x y t) := Summable.of_norm_bounded (summable_da y hM hx)
    (da_le _ _ (abs_lt.mpr ht).le)
  rw [hs.tsum_eq_zero_add] at h
  simp only [da_zero,da_succ,zero_add] at h
  exact h

#print axioms GMM.Hermite.Series.series_derivative
end GMM.Hermite.Series
end
end PartMehlerDiff

section PartMehlerODE
noncomputable section
namespace GMM.Hermite.Series
open Finset
variable {x y M t : ℝ}

private def delay (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => f n

private theorem has_delay {f : ℕ → ℝ} {z : ℝ} (h : HasSum f z) :
    HasSum (delay f) z := by
  have h' := (hasSum_nat_add_iff (f := delay f) (g := z) 1).mp h
  simpa [delay] using h'

private theorem b_rule (x y t : ℝ) : b x y t =
    fun n => y * a x y t n + (x*t) * delay (b x y t) n := by
  funext n
  cases n with
  | zero => simp [b,delay]
  | succ n =>
    rw [delay]
    unfold a b
    rw [axisMoment_succ x y n,Nat.factorial_succ,pow_succ t]
    push_cast
    field_simp

private theorem c_rule (x y t : ℝ) : c x y t =
    fun n => y^2 * a x y t n + 2*y*x*t * delay (b x y t) n +
      x^2*t * delay (fun k : ℕ => (k:ℝ)*a x y t k + a x y t k) n := by
  funext n
  cases n with
  | zero => simp [c,delay]
  | succ n =>
    rw [delay,delay]
    unfold a b c
    rw [axisMoment_succ x y n,Nat.factorial_succ,pow_succ t]
    push_cast
    field_simp
    ring

private theorem b_summable (y : ℝ) (hM : 0 < M) (hx : |M*x| ≤ 3/5) (ht : |t| ≤ M) :
    Summable (b x y t) := by
  apply Summable.of_norm_bounded ((summable_pair y hM hx).1.add (summable_c y hM hx))
  intro n
  change ‖b x y t n‖ ≤ a x y M n + c x y M n
  unfold b a c
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial),
    ← mul_add,← add_div]
  apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht _) _ (by positivity) (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (axisMoment x y (n+1) + axisMoment x y n),
    sq_nonneg (axisMoment x y (n+1) - axisMoment x y n)]

/-- Differential system from the Gaussian recurrence. The auxiliary series
is the correlation between coefficients at consecutive indices. -/
theorem equations (y : ℝ) (hM : 0 < M) (hx : |M*x| ≤ 3/5) (ht : |t| ≤ M) :
    cross x y t = y * value x y t + x*t * cross x y t ∧
    slope x y t = y^2 * value x y t + 2*y*x*t * cross x y t +
      x^2*t * (t * slope x y t + value x y t) := by
  have ha : HasSum (a x y t) (value x y t) := (summable_a_at y hM hx ht).hasSum
  have hb : HasSum (b x y t) (cross x y t) := (b_summable y hM hx ht).hasSum
  have hd := summable_da_at y hM hx ht
  have hc : HasSum (c x y t) (slope x y t) := by
    apply Summable.hasSum
    simpa only [da_succ] using (summable_nat_add_iff 1).mpr hd
  have hm : HasSum (fun k : ℕ => (k:ℝ) * a x y t k) (t * slope x y t) := by
    have h := hd.hasSum.mul_left t
    rw [hd.tsum_eq_zero_add] at h
    simp only [da_zero,da_succ,zero_add,da_times] at h
    exact h
  constructor
  · apply hb.unique
    rw [b_rule x y t]
    exact (ha.mul_left y).add ((has_delay hb).mul_left (x*t))
  · apply hc.unique
    rw [c_rule x y t]
    exact ((ha.mul_left (y^2)).add ((has_delay hb).mul_left (2*y*x*t))).add
      ((has_delay (hm.add ha)).mul_left (x^2*t))

def rate (x y t : ℝ) := t*x^2/(1-(t*x)^2) + y^2/(1-t*x)^2

theorem rate_eq (y : ℝ) (hM : 0 < M) (hx : |M*x| ≤ 3/5) (ht : |t| ≤ M)
    (hn : 1-(t*x)^2 ≠ 0) (hp : 1-t*x ≠ 0) :
    slope x y t = value x y t * rate x y t := by
  obtain ⟨hb,hc⟩ := equations y hM hx ht
  have hb' : cross x y t = y * value x y t / (1-t*x) :=
    (eq_div_iff hp).mpr (by linarith)
  have hc' : slope x y t =
      (y^2 * value x y t + 2*y*x*t * cross x y t + x^2*t*value x y t) /
      (1-(t*x)^2) := (eq_div_iff hn).mpr (by linarith)
  rw [hc',rate,div_eq_iff hn,mul_assoc (value x y t),add_mul _ _ (1-(t*x)^2),
    div_mul_cancel₀ _ hn]
  have hj : y^2/(1-t*x)^2 * (1-(t*x)^2) = y^2*(1+t*x)/(1-t*x) := by
    rw [div_mul_eq_mul_div,div_eq_div_iff (pow_ne_zero 2 hp) hp]
    ring
  rw [hj,hb',← mul_div_assoc]
  apply mul_right_cancel₀ hp
  rw [add_mul,add_mul,div_mul_cancel₀ _ hp,mul_assoc (value x y t),
    add_mul (t*x^2) _ _,div_mul_cancel₀ _ hp]
  ring

#print axioms GMM.Hermite.Series.equations
#print axioms GMM.Hermite.Series.rate_eq
end GMM.Hermite.Series
end
end PartMehlerODE

section PartInfiniteHermite
noncomputable section
namespace GMM.Hermite
namespace Series
open Finset
variable {x t M : ℝ}

def exponent (x y t : ℝ) := -Real.log (1-(t*x)^2)/2 + t*y^2/(1-t*x)

private theorem exponent_derivative (y : ℝ) (hn : 1-(t*x)^2 ≠ 0) (hp : 1-t*x ≠ 0) :
    HasDerivAt (exponent x y) (rate x y t) t := by
  have hf := (hasDerivAt_id' t).mul_const x
  have hg := (((hasDerivAt_const t (1:ℝ)).sub (hf.pow 2)).log hn).neg.div_const 2
  have hh := ((hasDerivAt_id' t).mul_const (y^2)).div
    ((hasDerivAt_const t (1:ℝ)).sub hf) hp
  convert hg.add hh using 1
  · funext z
    simp [exponent]
  · simp only [rate,Pi.pow_apply,Pi.sub_apply]
    ring

private theorem constant_ratio (y : ℝ) (hM : 0 < M) (hx : |M*x| ≤ 3/5)
    (ht : t ∈ Set.Ioo (-M) M) :
    HasDerivAt (fun z => value x y z * Real.exp (-(exponent x y z))) 0 t := by
  have htx : |t*x| ≤ 3/5 := by
    apply le_trans _ hx
    rw [abs_mul,abs_mul,abs_of_pos hM]
    exact mul_le_mul_of_nonneg_right (abs_lt.mpr ht).le (abs_nonneg x)
  have hp : 1-t*x ≠ 0 := by linarith [(abs_le.mp htx).2]
  have hn : 1-(t*x)^2 ≠ 0 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) htx 2
    rw [sq_abs] at h
    linarith
  convert (series_derivative y hM hx ht).mul (exponent_derivative y hn hp).neg.exp using 1
  rw [rate_eq y hM hx (abs_lt.mpr ht).le hn hp]
  ring

theorem evaluate (y : ℝ) (hM : 0 < M) (hx : |M*x| ≤ 3/5)
    (ht : t ∈ Set.Ioo (-M) M) :
    value x y t = Real.exp (exponent x y t) := by
  have hz : value x y 0 = 1 := by
    unfold value
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [a,zero_pow hn]
  have h := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (f := fun z => value x y z * Real.exp (-(exponent x y z)))
    (fun z h => (constant_ratio y hM hx h).differentiableAt.differentiableWithinAt)
    (fun z h => (constant_ratio y hM hx h).deriv)
    ht (show (0:ℝ) ∈ Set.Ioo (-M) M from ⟨neg_lt_zero.mpr hM,hM⟩)
  have h0 : exponent x y 0 = 0 := by simp [exponent]
  rw [hz,h0,neg_zero,Real.exp_zero,one_mul,Real.exp_neg,← div_eq_mul_inv] at h
  exact (div_eq_one_iff_eq (Real.exp_pos _).ne').mp h

end Series

/-- Diagonal Mehler identity for the squared coefficients of an individual
Gaussian axis. The series is summed directly using the heat recurrence,
absolute convergence and a differential equation for its logarithmic rate. -/
theorem mehler {s x : ℝ} (y : ℝ) (hs : 0 ≤ s) (hx : |s*x| ≤ 1/2) :
    HasSum (fun n => s^n * axisCoeff x y n ^ 2)
      (Real.exp (-Real.log (1-(s*x)^2)/2 + s*y^2/(1-s*x))) := by
  let M := s + 1/(10*(|x|+1))
  have hs' : s < M := lt_add_of_pos_right _ (by positivity)
  have hM := hs.trans_lt hs'
  have hsmall : |M*x| ≤ 3/5 := by
    rw [abs_mul,abs_of_pos hM]
    rw [abs_mul,abs_of_nonneg hs] at hx
    have h : 1/(10*(|x|+1))*|x| ≤ 1/10 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith
    unfold M
    rw [add_mul]
    linarith
  have hsm : |s| < M := by rwa [abs_of_nonneg hs]
  have h := (Series.summable_a_at y hM hsmall hsm.le).hasSum
  change HasSum _ (Series.value x y s) at h
  rw [Series.evaluate y hM hsmall (abs_lt.mp hsm)] at h
  simp only [axisCoeff, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact h

#print axioms GMM.Hermite.mehler
end GMM.Hermite
end
end PartInfiniteHermite

section PartTensorSeries
noncomputable section
namespace GMM.Hermite
open Finset

private theorem two_axes {α β : Type*} {f : α → ℝ} {g : β → ℝ} {s t : ℝ}
    (hf : HasSum f s) (hg : HasSum g t) (hf' : 0 ≤ f) (hg' : 0 ≤ g) :
    HasSum (fun p : α × β => f p.1 * g p.2) (s*t) :=
  hf.mul hg (hf.summable.mul_of_nonneg hg.summable hf' hg')

/-- Fubini for independent nonnegative coefficient series over a finite
set of coordinate axes. -/
theorem tensor_series {d : ℕ} {f : Fin d → ℕ → ℝ} {a : Fin d → ℝ}
    (hn : ∀ i n, 0 ≤ f i n) (hs : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun p : Fin d → ℕ => ∏ i, f i (p i)) (∏ i, a i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ht := ih (f := fun i => f i.succ) (a := fun i => a i.succ)
      (fun i n => hn _ _) (fun i => hs _)
    have hp : (0 : (Fin d → ℕ) → ℝ) ≤ fun p => ∏ i, f i.succ (p i) := by
      intro p
      exact prod_nonneg fun i _ => hn _ _
    have hm := two_axes (hs 0) ht (hn 0) hp
    rw [Fin.prod_univ_succ]
    apply (Fin.consEquiv (fun _ : Fin (d+1) => ℕ)).hasSum_iff.mp
    refine Eq.mp ?_ hm
    congr 1
    funext p
    change f 0 p.1 * (∏ i : Fin d, f i.succ (p.2 i)) =
      ∏ i : Fin (d+1), f i (Fin.cons (α := fun _ => ℕ) p.1 p.2 i)
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]

#print axioms GMM.Hermite.tensor_series
end GMM.Hermite
end
end PartTensorSeries

section PartWeightedSeries
noncomputable section
namespace GMM.Hermite
open Finset

/-- The exact generating function for a product of Gaussian overlap
coefficients, with a scalar affinity factor. -/
theorem weighted_series {d : ℕ} (x y : Fin d → ℝ) (a : ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hx : ∀ i, |s*x i| ≤ 1/2) :
    HasSum (fun p : Fin d → ℕ => s^(∑ i, p i) * (a * ∏ i, axisCoeff (x i) (y i) (p i))^2)
      (generated s a x y) := by
  let f (i : Fin d) (n : ℕ) := s^n * axisCoeff (x i) (y i) n ^ 2
  have h := (tensor_series (f := f)
    (fun i n => show 0 ≤ s^n * axisCoeff (x i) (y i) n ^ 2 by positivity)
    (fun i => mehler (y i) hs (hx i))).mul_left (a^2)
  unfold generated
  rw [Real.exp_sum]
  convert h using 1
  funext p
  unfold f
  rw [prod_mul_distrib, Finset.prod_pow, Finset.prod_pow_eq_pow_sum, mul_pow]
  ring

#print axioms GMM.Hermite.weighted_series
end GMM.Hermite
end
end PartWeightedSeries

section PartSpectralTruncation
noncomputable section
namespace GMM.Hermite
open GMM.Fit GMM.Geometry GMM.Pipeline GMM.Blocks GMM.Taylor MeasureTheory Finset
variable {d L : ℕ} {C : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {p h : Ω → ℝ} {Y Z : Ω → V d} {m e : V d}

/-- Squared norm of the full coefficient sequence for small Hellinger distance.
This computes the infinite sum directly, without assuming completeness. -/
theorem tensor_parseval (m e : V d) (he : ∀ i, 0 < e i)
    (hu : 0 < spectralH m e) (hs : 4*9*spectralH m e ≤ 1) :
    HasSum (fun ξ => (tensorCoeff m e ξ)^2) 1 := by
  have hs₁ : 1 ≤ (2*9*spectralH m e)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by positivity)]
    linarith
  have ht := weighted_series (fun i => (e i - 1)/(1 + e i)) (fun i => m i/(1 + e i))
    (Real.exp (-(∑ i, axisCost (m i) (e i)))) zero_le_one
    (correction_domain m e he hu hs zero_le_one hs₁)
  rw [generated_one m e he] at ht
  simpa only [one_pow,one_mul,tensorCoeff] using ht

#print axioms tensor_parseval

/-- The exact Hermite truncation of degree 2L−1 in rotated whitening coordinates.
The constants are independent of both the dimension and the truncation order. -/
theorem spectral_truncation (hh : Density μ h) (hp : Density μ p)
    (hhm : Measurable h) (hY : Whitens μ h Y)
    (he : ∀ i, 0 < e i) (hy : ∀ x i, Y x i = m i + Real.sqrt (e i)*Z x i)
    (hrat : p = fun x => (rootModel h (fun t => logRoot e (Y t) (Z t)) x)^2)
    (hL : 5 ≤ L) (hC : 36 ≤ C) (hu : 0 < spectralH m e) (hs : C*spectralH m e < 1) :
    ∃ q : Vec ((d+(2*L-1)).choose (2*L-1)),
      let f := rootModel h (fun t => logRoot e (Y t) (Z t))
      let P := fun x => Real.sqrt (h x) * dot q (vector (2*L-1) (Y x))
      Integrable (fun x => (f x - P x)^2) μ ∧
      (∫ x, (f x - P x)^2 ∂μ) ≤ ((C*spectralH m e)^L/4)^2 := by
  have hsmall : 4*9*spectralH m e ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith : 4*9 ≤ C) hu.le).trans hs.le
  exact truncation_from_series hh hp hhm hY he hy hrat hL hC hu hs (tensor_parseval m e he hu hsmall)
    (weighted_series _ _ _ (by positivity) (correction_domain m e he hu hsmall (by positivity) le_rfl))

#print axioms spectral_truncation
end GMM.Hermite
end
end PartSpectralTruncation

section PartRotation
noncomputable section
namespace GMM.Hermite
open Polynomial Finset MeasureTheory GMM.Blocks GMM.Interpolation
variable {d k n : ℕ}

namespace Rotation

/- The finite polynomial expansion lemmas used in the Taylor argument
are private to that module. Here they are specialized to linear pullbacks
of Hermite products of arbitrary total degree. -/
private theorem normalize_monic (a : Fin d → ℕ) (x : (Fin d → ℝ)) :
    monicProduct a x = (∏ i, Real.sqrt (a i).factorial) * tensor a x := by
  unfold monicProduct tensor basis1
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  exact (mul_div_cancel₀ _ (show Real.sqrt ((a i).factorial : ℝ) ≠ 0 by positivity)).symm

/-- A finite linear combination of monic Hermite products with bounded total degree. -/
private def Expanded (n : ℕ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ P : ((Fin d → ℝ) → ℝ) → Prop,
    (∀ a : Fin d → ℕ, ∑ i, a i ≤ n → P (monicProduct a)) →
    (∀ f g : (Fin d → ℝ) → ℝ, P f → P g → P (fun x => f x + g x)) →
    (∀ (c : ℝ) (f : (Fin d → ℝ) → ℝ), P f → P (fun x => c * f x)) → P f

variable {f g : (Fin d → ℝ) → ℝ}

private theorem Expanded.basis (a : Fin d → ℕ) (ha : ∑ i, a i ≤ n) : Expanded n (monicProduct a) :=
  fun _ h _ _ => h a ha

private theorem Expanded.add (hf : Expanded n f) (hg : Expanded n g) :
    Expanded n (fun x => f x + g x) :=
  fun P hb ha hs => ha f g (hf P hb ha hs) (hg P hb ha hs)

private theorem Expanded.scale (c : ℝ) (hf : Expanded n f) : Expanded n (fun x => c * f x) :=
  fun P hb ha hs => hs c f (hf P hb ha hs)

private theorem Expanded.coeffs (hf : Expanded n f) :
    ∃ q : Vec ((d+n).choose n), ∀ y, dot q (vector n y) = f y := by
  refine hf (fun u => ∃ q : Vec ((d+n).choose n), ∀ y, dot q (vector n y) = u y) ?_ ?_ ?_
  · intro a ha
    have hr : a ∈ Set.range (index d n) := by rw [index_range]; exact ha
    obtain ⟨j,rfl⟩ := hr
    refine ⟨fun i => if i = j then ∏ l, Real.sqrt (index d n j l).factorial else 0,fun y => ?_⟩
    simp [dot,vector,normalize_monic]
  · intro u v h1 h2
    obtain ⟨a,ha⟩ := h1
    obtain ⟨b,hb⟩ := h2
    exact ⟨fun i => a i + b i,fun y => by
      simp only [← ha,← hb]
      simp [dot,add_mul,sum_add_distrib]⟩
  · intro c u h
    obtain ⟨a,ha⟩ := h
    exact ⟨fun i => c * a i,fun y => by simp only [← ha]; simp [dot,mul_sum,mul_assoc]⟩

private theorem Expanded.weaken (hf : Expanded n f) (hn : n ≤ k) : Expanded k f := by
  exact hf (Expanded k) (fun a ha => .basis a (ha.trans hn))
    (fun _ _ h1 h2 => h1.add h2) (fun c _ h => h.scale c)

private theorem one_expanded : Expanded n (fun _ : (Fin d → ℝ) => (1:ℝ)) := by
  have he : (fun _ : (Fin d → ℝ) => (1:ℝ)) = monicProduct (fun _ => 0) := by
    funext x
    simp [monicProduct,probPoly]
  rw [he]
  exact .basis _ (by simp)

private theorem mul_probPoly (n : ℕ) (x : ℝ) :
    x * (probPoly n).eval x =
      (probPoly (n+1)).eval x + n * (probPoly (n-1)).eval x := by
  rw [recurrence,eval_sub,eval_mul,eval_X]
  have he : derivative (probPoly n) = C (n:ℝ) * probPoly (n-1) := by
    unfold probPoly
    rw [derivative_W,derivative_X_pow,W_cmul]
  rw [he,eval_mul,eval_C]
  ring

private theorem expand_coordinate (a : Fin d → ℕ) (ha : ∑ j, a j ≤ n) (i : Fin d) :
    Expanded (n+1) (fun x => x i * monicProduct a x) := by
  let b (m : ℕ) := Function.update a i m
  have hs (m : ℕ) (hm : m ≤ a i + 1) : ∑ j, b m j ≤ n+1 := by
    rw [← sum_erase_add _ _ (mem_univ i)] at ha ⊢
    have he : ∑ j ∈ univ.erase i, b m j = ∑ j ∈ univ.erase i, a j :=
      sum_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
    rw [he,show b m i = m from Function.update_self _ _ _]
    omega
  have ht (m : ℕ) (x : (Fin d → ℝ)) :
      monicProduct (b m) x =
        (∏ j ∈ univ.erase i, (probPoly (a j)).eval (x j)) * (probPoly m).eval (x i) := by
    unfold monicProduct
    rw [← prod_erase_mul _ _ (mem_univ i),show b m i = m from Function.update_self _ _ _]
    congr 1
    apply prod_congr rfl
    intro j hj
    rw [show b m j = a j from Function.update_of_ne (mem_erase.mp hj).1 _ _]
  have he : (fun x : (Fin d → ℝ) => x i * monicProduct a x) = fun x =>
      monicProduct (b (a i + 1)) x + a i * monicProduct (b (a i - 1)) x := by
    funext x
    rw [ht,ht]
    unfold monicProduct
    rw [← prod_erase_mul _ _ (mem_univ i),mul_left_comm,mul_probPoly]
    ring
  rw [he]
  exact (Expanded.basis _ (hs _ le_rfl)).add
    ((Expanded.basis _ (hs (a i - 1) (by omega))).scale _)

private theorem Expanded.coordinate (hf : Expanded n f) (i : Fin d) :
    Expanded (n+1) (fun x => x i * f x) := by
  refine hf (fun u => Expanded (n+1) (fun x => x i * u x)) ?_ ?_ ?_
  · intro a ha
    exact expand_coordinate a ha i
  · intro u v h1 h2
    simp only [mul_add]
    exact h1.add h2
  · intro c u h
    simpa only [mul_left_comm c] using h.scale c

/-- A degree bound in terms of how multiplication acts on Hermite products. -/
private def Raises (k : ℕ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃g : (Fin d → ℝ) → ℝ⦄, Expanded n g → Expanded (n+k) (fun x => f x * g x)

private theorem Raises.expanded (hf : Raises k f) : Expanded k f := by
  simpa only [zero_add,mul_one] using hf (one_expanded (n := 0))

private theorem Raises.const (a : ℝ) : Raises k (fun _ : (Fin d → ℝ) => a) :=
  by intro n g h; exact (h.scale a).weaken (Nat.le_add_right _ _)

private theorem Raises.linear (i : Fin d) : Raises 1 (fun x : (Fin d → ℝ) => x i) :=
  by intro n g h; exact h.coordinate i

private theorem Raises.plus (hf : Raises k f) (hg : Raises k g) :
    Raises k (fun x => f x + g x) := by
  intro n a ha
  simp only [add_mul]
  exact (hf ha).add (hg ha)

private theorem Raises.scaled (hf : Raises k f) (r : ℝ) :
    Raises k (fun x => r * f x) := by
  intro n a ha
  simp only [mul_assoc]
  exact (hf ha).scale r

private theorem Raises.divided (hf : Raises k f) (r : ℝ) :
    Raises k (fun x => f x / r) := by
  simpa only [div_eq_inv_mul] using hf.scaled r⁻¹

private theorem Raises.minus (hf : Raises k f) (hg : Raises k g) :
    Raises k (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg,neg_one_mul] using hf.plus (hg.scaled (-1))

private theorem Raises.times {l : ℕ} (hf : Raises k f) (hg : Raises l g) :
    Raises (k+l) (fun x => f x * g x) := by
  intro n a ha
  rw [add_comm k l,← add_assoc]
  simp only [mul_assoc]
  exact hf (hg ha)

private theorem Raises.sum {α : Type*} (s : Finset α) (v : α → (Fin d → ℝ) → ℝ)
    (hv : ∀ i ∈ s, Raises k (v i)) :
    Raises k (fun x => ∑ i ∈ s, v i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Raises.const (d := d) (k := k) 0)
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hv a (mem_insert_self _ _)).plus
      (ih (fun i hi => hv i (mem_insert_of_mem hi)))


private theorem Raises.weaken (h : Raises k f) (hk : k ≤ n) : Raises n f := by
  intro a g hg
  exact (h hg).weaken (Nat.add_le_add_left hk _)

private theorem Raises.evaluate (h : Raises 1 f) (m : ℕ) :
    Raises m (fun x => (probPoly m).eval (f x)) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    simpa [probPoly] using (Raises.const (d := d) (k := 0) 1)
  | one =>
    have e : probPoly 1 = X := by
      rw [show 1 = 0+1 from rfl,recurrence]
      simp [probPoly]
    simpa [e] using h
  | more m h₀ h₁ =>
    have he : (fun x => (probPoly (m+2)).eval (f x)) =
        fun x => f x * (probPoly (m+1)).eval (f x) - ((m+1:ℕ):ℝ) * (probPoly m).eval (f x) := by
      funext x
      rw [mul_probPoly]
      simp
    rw [he]
    exact ((h.times h₁).weaken (by omega)).minus ((h₀.scaled _).weaken (by omega))

private theorem Raises.product {α : Type*} (s : Finset α) (v : α → (Fin d → ℝ) → ℝ)
    (m : α → ℕ) (hv : ∀ i, Raises (m i) (v i)) :
    Raises (∑ i ∈ s, m i) (fun x => ∏ i ∈ s, v i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Raises.const (d := d) (k := 0) 1)
  | @insert a s ha ih =>
    simp only [sum_insert ha,prod_insert ha]
    exact (hv a).times ih

/-- Changing linear coordinates preserves the space of finite expansions
of total degree at most n. In particular, each component may use a
different diagonalizing rotation while sharing a reference's basis. -/
theorem represent (A : Fin d → Fin d → ℝ) (n : ℕ) (q : Vec ((d+n).choose n)) :
    ∃ b : Vec ((d+n).choose n), ∀ y : Fin d → ℝ,
      dot b (vector n y) = dot q (vector n (fun i => ∑ j, A i j * y j)) := by
  let T := fun y : Fin d → ℝ => fun i => ∑ j, A i j * y j
  have hl (i : Fin d) : Raises 1 (fun y => T y i) :=
    Raises.sum univ (fun j y => A i j * y j) fun j _ => (Raises.linear _).scaled _
  have hm (a : Fin d → ℕ) : Raises (∑ i, a i) (fun y => tensor a (T y)) := by
    exact Raises.product univ (fun i y => basis1 (a i) (T y i)) a
      fun i => ((hl i).evaluate _).divided _
  have hsum : Raises n (fun y => dot q (vector n (T y))) := by
    apply Raises.sum univ (fun i y => q i * tensor (index d n i) (T y))
    intro i _
    have hi : index d n i ∈ Set.range (index d n) := ⟨i,rfl⟩
    rw [index_range] at hi
    exact ((hm _).scaled _).weaken hi
  exact hsum.expanded.coeffs

#print axioms GMM.Hermite.Rotation.represent
end Rotation
end GMM.Hermite
end
end PartRotation

section PartSpectralData
noncomputable section
namespace GMM.Pipeline
open GMM.Hermite GMM.Geometry GMM.Blocks MeasureTheory Finset
open GMM.Taylor (basis rootModel logRoot Aligned)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {d L J : ℕ} {p : Ω → ℝ} {h : Fin J → Ω → ℝ} {u κ : ℝ}
  {W : Fin J → Ω → Fin d → ℝ}

private theorem hermite_enumeration (hd : 0 < d) : Nonempty (ℕ ≃ (Fin d → ℕ)) := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat (Fin d → ℕ)
  have hg : Function.Injective (fun n : ℕ => fun _ : Fin d => n) :=
    fun _ _ he => congrFun he ⟨0,hd⟩
  obtain ⟨g,hg'⟩ := Function.Embedding.schroeder_bernstein hg hf
  exact ⟨Equiv.ofBijective g hg'⟩

/-- The spectral input to the original approximation argument, including
the exact infinite weighted sum and tail. The rotated expansion and the
fixed reference expansion agree pointwise after changing the coefficients. -/
theorem spectral_data_of_aligned (j : Fin J) (hL : 1 ≤ L)
    (hh : Density μ (h j)) (hp : Density μ p)
    (hhm : Measurable (h j)) (hw : Whitens μ (h j) (W j))
    (ha : Aligned μ p (h j) (W j) u)
    (hu : 0 < u) (hκ : 9 ≤ κ) (hs : 4*κ*u ≤ 1) :
    SpectralData d μ p h (basis W L) u κ L := by
  obtain ⟨m,e,A,Y,Z,he,rfl,hY,_,hrot,hy,hrat⟩ := ha
  have hd : 0 < d := by
    by_contra! hz
    have hd' : d = 0 := by omega
    subst d
    simp [spectralH] at hu
  obtain ⟨E⟩ := hermite_enumeration hd
  let D := 2*L-1
  let f := rootModel (h j) (fun t => logRoot e (Y t) (Z t))
  let q := coeffVector m e D
  let P := fun x => Real.sqrt (h j x) * dot q (vector D (Y x))
  let β := Real.exp (-(∑ i, axisCost (m i) (e i)))
  have hβ : β^2 ≤ 1 := by
    unfold β
    rw [← Real.exp_nat_mul,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (neg_nonpos.mpr (sum_nonneg fun i _ => term_nonneg _ (he i)))
  obtain ⟨b,hb⟩ := Rotation.represent A D q
  have hpq (x : Ω) : P x ^ 2 = h j x * (dot b (basis W L j x)) ^ 2 := by
    have hx : (fun i => ∑ k, A i k * W j x k) = Y x := (funext (hrot x)).symm
    rw [basis,hb,hx]
    exact (mul_pow _ _ 2).trans (congrArg (fun z => z * (dot q (vector D (Y x)))^2)
      (Real.sq_sqrt (hh.nonnegative x)))
  obtain ⟨hi,hm⟩ := hw.parseval hhm hh.nonnegative D b
  have hpoly : (fun x => P x^2) =
      fun x => h j x * (dot b (vector D (W j x)))^2 := funext hpq
  rw [← hpoly] at hi hm
  have hs₀ : 4*9*spectralH m e ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith : 4*9 ≤ 4*κ) hu.le).trans hs
  have hk : 0 < κ := by linarith
  have hscaled : (2*κ*spectralH m e)⁻¹ ≤ (2*9*spectralH m e)⁻¹ :=
    inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hu.le)
  have hgen := weighted_series (fun i => (e i-1)/(1+e i)) (fun i => m i/(1+e i)) β (by positivity : 0 ≤ (2*κ*spectralH m e)⁻¹)
    (correction_domain m e he hu hs₀ (by positivity) hscaled)
  obtain ⟨herr,herr'⟩ := Whitens.truncation_error hh hp hhm hY he hy hrat D
  let deg (n : ℕ) := ∑ i, E n i
  let c := tensorCoeff m e ∘ E
  refine ⟨f,P,deg,c,m,e,β,j,b,hrat,hi,herr,he,rfl,hβ,?_,?_,?_,hm,hpq⟩
  · exact (E.hasSum_iff.mpr hgen).summable
  · exact (E.hasSum_iff.mpr hgen).tsum_eq
  · have ht := high_degree _ (tensor_parseval m e he hu hs₀) D
    rw [show D+1 = 2*L by unfold D; omega] at ht
    exact (herr'.trans ht.symm).trans (E.tsum_eq (fun ξ =>
      if 2*L ≤ ∑ i, ξ i then (tensorCoeff m e ξ)^2 else 0)).symm

#print axioms GMM.Pipeline.spectral_data_of_aligned

end GMM.Pipeline

namespace GMM.Gaussian.Component
open GMM.Pipeline GMM.Hermite GMM.Taylor MeasureTheory
variable {d J L : ℕ} {κ : ℝ}

/-- The full spectral data in the original Lebesgue coordinates. -/
theorem spectral_data (p : Component d) (refs : Fin J → Component d) (j : Fin J)
    (hL : 1 ≤ L) (hu : 0 < dist p (refs j)) (hκ : 9 ≤ κ)
    (hs : 4*κ*dist p (refs j) ≤ 1) :
    SpectralData d volume p.density (fun i => (refs i).density)
      (basis (fun i => (refs i).whitening) L) (dist p (refs j)) κ L :=
  spectral_data_of_aligned (h := fun i => (refs i).density)
    (W := fun i => (refs i).whitening) j hL (refs j).isDensity p.isDensity
    (refs j).measurable (refs j).whitens (p.aligned (refs j)) hu hκ hs

/-- Rebasing every density by the same strictly positive envelope preserves
the coefficient and truncation formulas in the fitted feature map. -/
theorem relative_spectral_data (p : Component d) (refs : Fin J → Component d) (j : Fin J)
    (hL : 1 ≤ L) (hu : 0 < dist p (refs j)) (hκ : 9 ≤ κ)
    (hs : 4*κ*dist p (refs j) ≤ 1) :
    let b := envelopePDF refs L
    SpectralData d (under volume b) (ratio b p.density)
      (fun i => ratio b (refs i).density) (basis (fun i => (refs i).whitening) L)
      (dist p (refs j)) κ L := by
  obtain ⟨_,hb,hpos⟩ := envelope_valid refs L (Nat.zero_le _ |>.trans_lt j.isLt)
  exact spectral_data_of_aligned (h := fun i => ratio (envelopePDF refs L) (refs i).density)
    (W := fun i => (refs i).whitening) j hL (ratio_density hb hpos (refs j).isDensity)
    (ratio_density hb hpos p.isDensity) (ratio_measurable hb (refs j).measurable)
    (ratio_whitens hb hpos (refs j).measurable (refs j).whitens)
    ((p.aligned (refs j)).ratio hb hpos p.measurable (refs j).measurable
      (refs j).isDensity.nonnegative) hu hκ hs

#print axioms GMM.Gaussian.Component.spectral_data
#print axioms GMM.Gaussian.Component.relative_spectral_data
end GMM.Gaussian.Component
end
end PartSpectralData

section PartSpectralInputs
noncomputable section

namespace GMM.Learner
open MeasureTheory GMM.Fit GMM.Blocks GMM.Pipeline GMM.Dimension
open GMM.Gaussian GMM.Gaussian.Component GMM.Adaptive GMM.Hermite
open GMM.Taylor
variable {d k n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- All primitive PSD hypotheses for the concrete learner, including
the generating-function identity, the exact tail and the fitted batch
concentration. Only the individual sampling laws are needed. -/
theorem trial_psd_inputs (g : Fin k → Component d) (w : Fin k → ℝ) (hk : 1 ≤ k)
    (B : ℕ) (τ η : ℝ) (lists : ℕ → List (Component d))
    {ν : Measure Ξ} {a b : Ξ → Fin n → V d}
    (ha : MeasurePreserving a ν (Measure.pi fun _ =>
      under volume (env (chosen (k := k) B τ lists))))
    (hb : MeasurePreserving b ν (Measure.pi fun _ => mixtureLaw g w))
    (hn : 0 < n) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    let T := trial g B τ lists a b
    PSDInputs d ν T g w (refs T τ B) (project d hk η) 9 36 η (radius d k) 6144 (10000*k) := by
  intro T
  let l : Fin k → Component d := chosen B τ lists
  let h := fun j => ratio (env l) (l j).density
  let W := fun j => (l j).whitening
  obtain ⟨_,hm,hpos⟩ := envelope_valid l (10000*k) hk
  have hh (j) : Density T.base (h j) := ratio_density hm hpos (l j).isDensity
  have hmeas (j) : Measurable (h j) := ratio_measurable hm (l j).measurable
  have hW (j) : Whitens T.base (h j) (W j) :=
    ratio_whitens hm hpos (l j).measurable (l j).whitens
  have sys : System T (enum d k) h (basis W (10000*k)) (radius d k) :=
    Hermite.system T (enum d k) h (index d (2*(10000*k)-1)) W (index_injective _ _)
      hW hmeas (fun j => (hh j).nonnegative) rfl rfl rfl
      (normalized_sampling (h := fun j => (l j).density) (W := W) (L := 10000*k) hpos)
  have hA (i) (y) (hy : y ∈ refs T τ B) :
      ∃ j, Aligned T.base (T.p i) (h j) (W j) (dist (g i) y) := by
    obtain ⟨j,hj⟩ : ∃ j, l j = y :=
      fill_covers (length_run k τ (precision B (10000*k)) lists) hy
    rw [← hj]
    exact ⟨j,((g i).aligned (l j)).ratio hm hpos (g i).measurable
      (l j).measurable (l j).isDensity.nonnegative⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hp,_,_,hz,hz',hP,he⟩ :=
    (trial_sampled g w hk B τ η lists ha hb).inputs (radii d hk).1 (coords_pos hk) hn hw hs
  refine ⟨k,size d k,enum d k,h,basis W (10000*k),sys,hp,?_,?_,hz,hz',hP,he⟩
  · intro i y hy hzero
    obtain ⟨j,hj⟩ := hA i y hy
    rw [hzero] at hj
    obtain ⟨s,hs⟩ := index_constant d (2*(10000*k)-1)
    let c : Vec (size d k) := fun b => if s = b then 1 else 0
    refine ⟨j,c,by simp [c,ite_pow],?_⟩
    rw [hj.exact (hh j).nonnegative]
    funext x
    simp [dot,c,ite_mul,basis,vector,hs]
  · intro i y hy hu hsmall
    obtain ⟨j,hj⟩ := hA i y hy
    exact spectral_data_of_aligned j (by omega) (hh j) (hp i) (hmeas j)
      (hW j) hj hu le_rfl (by linarith)

#print axioms GMM.Learner.trial_psd_inputs
end GMM.Learner
end
end PartSpectralInputs

section PartSpectralRank
noncomputable section
namespace GMM.Hermite
open GMM.Geometry GMM.Pipeline GMM.Blocks MeasureTheory Finset
open GMM.Taylor (basis rootModel logRoot Aligned)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {d L J r : ℕ} {p : Ω → ℝ} {h : Fin J → Ω → ℝ} {u C : ℝ}
  {W : Fin J → Ω → Fin d → ℝ}

/-- A small squared error in rotated Hermite coordinates gives a
normalized rank-one block in the fixed reference coordinates. -/
theorem rank_one_of_error
    (E : Fin r ≃ Coord J ((d+(2*L-1)).choose (2*L-1))) (j : Fin J)
    (hh : Density μ (h j)) (hp : Density μ p)
    (hhm : Measurable (h j)) (hw : Whitens μ (h j) (W j))
    (A : Fin d → Fin d → ℝ) {Y : Ω → Fin d → ℝ}
    (hrot : ∀ x i, Y x i = ∑ k, A i k * W j x k)
    (f : Ω → ℝ) (hrat : p = fun x => f x ^ 2)
    (q : Vec ((d+(2*L-1)).choose (2*L-1)))
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1)
    (hint : Integrable (fun x => (f x - Real.sqrt (h j x) * dot q (vector (2*L-1) (Y x)))^2) μ)
    (herr : (∫ x, (f x - Real.sqrt (h j x) * dot q (vector (2*L-1) (Y x)))^2 ∂μ) ≤ (t/4)^2) :
    ∃ a ∈ region E, Fit.tv μ p (Fit.score (coordinatesOf E h (basis W L)) a) ≤ t := by
  let P := fun x => Real.sqrt (h j x) * dot q (vector (2*L-1) (Y x))
  obtain ⟨b,hb⟩ := Rotation.represent A (2*L-1) q
  have hpq (x : Ω) : P x ^ 2 = h j x * (dot b (basis W L j x)) ^ 2 := by
    have hx : (fun i => ∑ k, A i k * W j x k) = Y x := (funext (hrot x)).symm
    rw [basis,hb,hx]
    exact (mul_pow _ _ 2).trans (congrArg (fun z => z * (dot q (vector (2*L-1) (Y x)))^2)
      (Real.sq_sqrt (hh.nonnegative x)))
  obtain ⟨hi,hm⟩ := hw.parseval hhm hh.nonnegative (2*L-1) b
  have hpoly : (fun x => P x^2) =
      fun x => h j x * (dot b (vector (2*L-1) (W j x)))^2 := funext hpq
  rw [← hpoly] at hi hm
  have hf : Density μ (fun x => f x^2) := hrat ▸ hp
  have hsq := Normalize.normalized_square (f := f) (g := P) (t := t/4)
    (by positivity) (by linarith) hf.integrable hi hint hf.mass herr
  obtain ⟨a,ha,hscore⟩ := normalized_rank_one E h (basis W L) j b P hsq.1 hm hpq
  refine ⟨a,ha,?_⟩
  rw [hscore,hrat]
  exact hsq.2.2.2.trans (by linarith)

/-- The absolute base in the TV estimate is independent of the
dimension and truncation degree. -/
theorem approximate_rank_one
    (E : Fin r ≃ Coord J ((d+(2*L-1)).choose (2*L-1))) (j : Fin J)
    (hL : 5 ≤ L) (hc : 36 ≤ C)
    (hh : Density μ (h j)) (hp : Density μ p)
    (hhm : Measurable (h j)) (hw : Whitens μ (h j) (W j))
    (ha : Aligned μ p (h j) (W j) u)
    (hu : 0 < u) (hs : C*u < 1) :
    ∃ a ∈ region E, Fit.tv μ p (Fit.score (coordinatesOf E h (basis W L)) a) ≤ (C*u)^L := by
  obtain ⟨m,e,A,Y,Z,he,rfl,hY,_,hrot,hy,hrat⟩ := ha
  obtain ⟨q,hi,hq⟩ := spectral_truncation hh hp hhm hY he hy hrat hL hc hu hs
  have hC : 0 < C := by linarith
  have hc1 := pow_le_one₀ (show 0 ≤ C*spectralH m e by positivity) hs.le (n := L)
  exact rank_one_of_error E j hh hp hhm hw A hrot _ hrat q _ (by positivity) hc1 hi hq

#print axioms GMM.Hermite.approximate_rank_one
end GMM.Hermite
end
end PartSpectralRank

section PartSpectralFamily
noncomputable section

namespace GMM.Hermite
open GMM.Geometry GMM.Pipeline GMM.Blocks GMM.Fit MeasureTheory
open GMM.Taylor (basis Aligned reference)

/-- A fixed feature map suffices for every pair in the list.
The constant C can be 36 for every dimension and order. -/
theorem direct_family {X Y Ξ : Type*} [MeasurableSpace X] [PseudoMetricSpace Y]
    {d J k n r L : ℕ} {C R : ℝ} {T : Trial X Y Ξ k n n r}
    {g : Fin k → Y} {ys : List Y} {h : Fin J → X → ℝ}
    {W : Fin J → X → Fin d → ℝ}
    {E : Fin r ≃ Coord J ((d+(2*L-1)).choose (2*L-1))}
    (sys : System T E h (basis W L) R)
    (hh : ∀ j, Density T.base (h j)) (hm : ∀ j, Measurable (h j))
    (hw : ∀ j, Whitens T.base (h j) (W j))
    (hp : ∀ i, Density T.base (T.p i))
    (ha : ∀ i, ∀ y ∈ ys, ∃ j, Aligned T.base (T.p i) (h j) (W j) (dist (g i) y))
    (hL : 5 ≤ L) (hc : 36 ≤ C) :
    DirectFamily T g ys C L := by
  refine ⟨hp,fun _ hA => sys.density hA,by rw [sys.K]; exact region_convex _,
    by rw [sys.K]; exact region_unit _,?_⟩
  intro i y hy
  obtain ⟨j,hj⟩ := ha i y hy
  obtain ⟨a,hA,hscore⟩ := reference E h W j
  rw [← sys.Z] at hscore
  rw [← sys.K] at hA
  have he := (hp i).tv_le_one (sys.density hA)
  by_cases hs : C * dist (g i) y < 1
  · rcases eq_or_lt_of_le (dist_nonneg (x := g i) (y := y)) with hz|hu
    · rw [← hz] at hj
      refine ⟨a,hA,le_min he ?_⟩
      rw [hscore,hj.exact (hh j).nonnegative,← hz]
      simp [tv]
    · obtain ⟨a',hA',he'⟩ := approximate_rank_one E j hL hc
        (hh j) (hp i) (hm j) (hw j) hj hu hs
      rw [← sys.Z] at he'
      rw [← sys.K] at hA'
      exact ⟨a',hA',le_min ((hp i).tv_le_one (sys.density hA')) he'⟩
  · exact ⟨a,hA,le_min he (he.trans (one_le_pow₀ (le_of_not_gt hs)))⟩

end GMM.Hermite

namespace GMM.Gaussian.Component
open GMM.Taylor GMM.Pipeline GMM.Blocks GMM.Fit MeasureTheory GMM.Hermite
variable {d k n r L J : ℕ} {Ξ : Type*} {C : ℝ}

/-- The direct comparison guarantee for full-rank Gaussian components,
using the same reference envelope and PSD region as the learner. -/
theorem direct_family {T : Trial (V d) (Component d) Ξ k n n r}
    {g : Fin k → Component d} {ys : List (Component d)}
    (refs : Fin J → Component d) (hlist : ∀ y ∈ ys, ∃ j, refs j = y)
    (E : Fin r ≃ Coord J ((d+(2*L-1)).choose (2*L-1))) (hJ : 0 < J)
    (hbase : T.base = under volume (envelopePDF refs L))
    (hcomp : ∀ i, T.p i = ratio (envelopePDF refs L) (g i).density)
    (hK : T.K = region E)
    (hZ : T.Z = coordinatesOf E (fun j => ratio (envelopePDF refs L) (refs j).density)
      (basis (fun j => (refs j).whitening) L))
    (hR : T.R = (J:ℝ) * ((d+(2*L-1)).choose (2*L-1)))
    (hL : 5 ≤ L) (hc : 36 ≤ C) :
    DirectFamily T g ys C L := by
  obtain ⟨_,hb,hpos⟩ := envelope_valid refs L hJ
  let h := fun j => ratio (envelopePDF refs L) (refs j).density
  let W := fun j => (refs j).whitening
  have hm (j) : Measurable (h j) := ratio_measurable hb (refs j).measurable
  have hh (j) : Density T.base (h j) := by
    rw [hbase]
    exact ratio_density hb hpos (refs j).isDensity
  have hw (j) : Whitens T.base (h j) (W j) := by
    rw [hbase]
    exact ratio_whitens hb hpos (refs j).measurable (refs j).whitens
  have sys : System T E h (basis W L) ((J:ℝ) * ((d+(2*L-1)).choose (2*L-1))) :=
    Hermite.system T E h (index d (2*L-1)) W (index_injective _ _)
      hw hm (fun j => (hh j).nonnegative) hK hZ hR
      (normalized_sampling (h := fun j => (refs j).density) (W := W) (L := L) hpos)
  refine Hermite.direct_family sys hh hm hw ?_ ?_ hL hc
  · intro i
    rw [hbase,hcomp]
    exact ratio_density hb hpos (g i).isDensity
  · intro i y hy
    obtain ⟨j,rfl⟩ := hlist y hy
    rw [hbase,hcomp]
    exact ⟨j,((g i).aligned (refs j)).ratio hb hpos (g i).measurable
      (refs j).measurable (refs j).isDensity.nonnegative⟩

#print axioms GMM.Gaussian.Component.direct_family
end GMM.Gaussian.Component

namespace GMM.Learner
open MeasureTheory GMM.Fit GMM.Blocks GMM.Pipeline GMM.Dimension
open GMM.Gaussian GMM.Gaussian.Component GMM.Adaptive
open GMM.Composition (mix)
variable {d k B n : ℕ} {Ξ : Type*}

theorem trial_direct_family (g : Fin k → Component d) (hk : 1 ≤ k)
    (B : ℕ) (τ : ℝ) (lists : ℕ → List (Component d)) (a b : Ξ → Fin n → V d) :
    DirectFamily (trial g B τ lists a b) g (refs (trial g B τ lists a b) τ B) 36 (10000*k) :=
  Component.direct_family (chosen (k := k) B τ lists)
    (fun _ hy => fill_covers (length_run k τ (precision B (10000*k)) lists) hy)
    (enum d k) hk rfl (fun _ => rfl) rfl rfl rfl (by omega) le_rfl

/-- An actual Lebesgue-density comparator with a PSD coefficient vector
in the fixed learner features. No fitting sample is needed to exhibit it. -/
theorem spectral_comparator {g : Fin k → Component d} {w : Fin k → ℝ}
    {τ η : ℝ} {lists : ℕ → List (Component d)}
    (ok : AdaptiveOK g w τ B (↑(10000*k : ℕ)) (run k τ (precision B (10000*k)) lists))
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hk : 1 ≤ k) (hη : 0 < η) (ht : τ = η / (2*k)) (hB : 3 ≤ B) :
    let l := chosen (k := k) B τ lists
    ∃ A ∈ region (enum d k),
      let q := fun x => env l x * score (featureMap l) A x
      Density volume q ∧ tv volume (mix w (fun i => (g i).density)) q ≤ η/2 := by
  let a : Unit → Fin 0 → V d := fun _ => Fin.elim0
  let T := trial g B τ lists a a
  have fam := trial_direct_family g hk B τ lists a a
  have hscale : 6 * (36 : ℝ) ≤ (B:ℝ)^5 := by
    have h3 : (3:ℝ) ≤ B := by exact_mod_cast hB
    exact le_trans (by norm_num : 6 * (36:ℝ) ≤ 3^5) (pow_le_pow_left₀ (by norm_num) h3 5)
  obtain ⟨A,hA,he⟩ := fam.comparator ok hw hsum hk hη ht (by positivity)
    (by norm_num) hscale (by omega)
  exact ⟨A,hA,Component.recover (T := T) (chosen (k := k) B τ lists) (10000*k) g w hk
    rfl (fun _ => rfl) (fam.density A hA) he⟩

#print axioms GMM.Learner.spectral_comparator
end GMM.Learner
end
end PartSpectralFamily

