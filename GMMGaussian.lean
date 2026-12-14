module
public import GMM
public import GMMConcentration
public import GMMReferences
public import GMMTaylor
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

section PartGaussianAffinity
noncomputable section
namespace GMM.Gaussian
open MeasureTheory ProbabilityTheory GMM.Fit GMM.Geometry GMM.Taylor Finset Matrix
open scoped NNReal
variable {d : ℕ}

/-- Ordinary real density with variance parameter e. -/
def axis (m e x : ℝ) : ℝ := gaussianPDFReal m e.toNNReal x

theorem axis_pos (m x : ℝ) {e : ℝ} (he : 0 < e) : 0 < axis m e x :=
  gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.mpr he).ne'

theorem axis_int (m e : ℝ) : Integrable (axis m e) volume :=
  integrable_gaussianPDFReal _ _

theorem axis_one (m : ℝ) {e : ℝ} (he : 0 < e) :
    (∫ x, axis m e x) = 1 :=
  integral_gaussianPDFReal_eq_one _ (Real.toNNReal_pos.mpr he).ne'

theorem log_axis (m x : ℝ) {e : ℝ} (he : 0 < e) :
    Real.log (axis m e x) =
      -(Real.log (2*Real.pi) + Real.log e)/2 - (x-m)^2/(2*e) := by
  rw [axis,gaussianPDFReal_def,Real.coe_toNNReal e he.le,
    Real.log_mul (by positivity) (by positivity),Real.log_inv,
    Real.log_sqrt (by positivity),Real.log_mul (by positivity) he.ne', Real.log_exp]
  ring

theorem axis_ratio (m y z : ℝ) {e : ℝ} (he : 0 < e)
    (hy : y = m + Real.sqrt e * z) :
    axis m e y = axis 0 1 y * Real.exp ((y^2 - z^2 - Real.log e)/4 * 2) := by
  have h : (y-m)^2 = e*z^2 := by
    rw [hy,add_sub_cancel_left,mul_pow,Real.sq_sqrt he.le]
  have hp := axis_pos 0 y one_pos
  apply Real.log_injOn_pos (axis_pos m y he) (mul_pos hp (Real.exp_pos _))
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp,
    log_axis _ _ he,log_axis _ _ one_pos,h,Real.log_one]
  field_simp
  ring

def midMean (m e : ℝ) := m/(1+e)
def midVar (e : ℝ) := 2*e/(1+e)

theorem midVar_pos {e : ℝ} (he : 0 < e) : 0 < midVar e := by
  unfold midVar
  positivity

theorem axis_affinity (m x : ℝ) {e : ℝ} (he : 0 < e) :
    Real.sqrt (axis m e x * axis 0 1 x) =
      Real.exp (-(axisCost m e)) * axis (midMean m e) (midVar e) x := by
  have hp := axis_pos m x he
  have hq := axis_pos 0 x one_pos
  have hv := midVar_pos he
  apply Real.log_injOn_pos (Real.sqrt_pos.mpr (mul_pos hp hq))
    (mul_pos (Real.exp_pos _) (axis_pos _ _ hv))
  rw [Real.log_sqrt (mul_pos hp hq).le,Real.log_mul hp.ne' hq.ne',
    Real.log_mul (Real.exp_pos _).ne' (axis_pos _ _ hv).ne',Real.log_exp,
    log_axis _ _ hv,log_axis _ _ he,log_axis _ _ one_pos,Real.log_one]
  unfold axisCost penalty midMean midVar
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : Real.sqrt e ≠ 0),
    Real.log_sqrt he.le,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) he.ne']
  field_simp
  ring

def pdf (m e : V d) (y : V d) := ∏ i, axis (m i) (e i) (y i)

theorem pdf_pos (m y : V d) {e : V d} (he : ∀ i, 0 < e i) : 0 < pdf m e y :=
  prod_pos fun i _ => axis_pos _ _ (he i)

theorem pdf_int (m e : V d) : Integrable (pdf m e) volume := by
  rw [volume_pi]
  exact Integrable.fintype_prod (f := fun i => axis (m i) (e i)) (fun i => axis_int _ _)

theorem pdf_one (m : V d) {e : V d} (he : ∀ i, 0 < e i) :
    (∫ y, pdf m e y) = 1 := by
  unfold pdf
  rw [volume_pi, integral_fintype_prod_eq_prod (fun i => axis (m i) (e i))]
  exact prod_eq_one fun i _ => axis_one _ (he i)

def standard : V d → ℝ := pdf 0 1

theorem standard_pos (y : V d) : 0 < standard y := pdf_pos _ _ (fun _ => one_pos)

theorem log_ratio (m e y z : V d) (he : ∀ i, 0 < e i)
    (hy : ∀ i, y i = m i + Real.sqrt (e i) * z i) :
    pdf m e y = (Real.sqrt (standard y) * Real.exp (logRoot e y z))^2 := by
  rw [mul_pow,Real.sq_sqrt (standard_pos y).le, ← Real.exp_nat_mul]
  unfold logRoot
  rw [show ((2:ℕ):ℝ) = 2 by norm_num, mul_comm (2:ℝ),sum_mul,Real.exp_sum]
  unfold standard pdf
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => axis_ratio _ _ _ (he i) (hy i)

theorem affinity_density (m e y : V d) (he : ∀ i, 0 < e i) :
    Real.sqrt (pdf m e y * standard y) =
      Real.exp (-(∑ i, axisCost (m i) (e i))) *
        pdf (fun i => midMean (m i) (e i)) (fun i => midVar (e i)) y := by
  unfold standard pdf
  simp only [Pi.one_apply,Pi.zero_apply]
  rw [← prod_mul_distrib,Real.sqrt_prod _ (fun i _ =>
      mul_nonneg (axis_pos _ _ (he i)).le (axis_pos _ _ one_pos).le),
    ← sum_neg_distrib, Real.exp_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => axis_affinity _ _ (he i)

theorem affinity (m e : V d) (he : ∀ i, 0 < e i) :
    (∫ y, Real.sqrt (pdf m e y * standard y)) =
      Real.exp (-(∑ i, axisCost (m i) (e i))) := by
  simp_rw [fun y => affinity_density m e y he]
  rw [integral_const_mul, pdf_one _ (fun i => midVar_pos (he i)),mul_one]

def hellinger (p q : V d → ℝ) :=
  Real.sqrt (∫ y, (Real.sqrt (p y) - Real.sqrt (q y))^2)

theorem hellinger_eq (m e : V d) (he : ∀ i, 0 < e i) :
    hellinger (pdf m e) standard = spectralH m e := by
  have hi : Integrable (fun y => Real.sqrt (pdf m e y * standard y)) volume := by
    simp_rw [fun y => affinity_density m e y he]
    exact (pdf_int _ _).const_mul _
  have h (y : V d) : (Real.sqrt (pdf m e y) - Real.sqrt (standard y))^2 =
      pdf m e y + standard y - 2 * Real.sqrt (pdf m e y * standard y) := by
    rw [Real.sqrt_mul (pdf_pos _ _ he).le,sub_sq,Real.sq_sqrt (pdf_pos _ _ he).le,
      Real.sq_sqrt (standard_pos _).le]
    ring
  have hs : Integrable (standard : V d → ℝ) volume := pdf_int _ _
  have hm : (∫ y : V d, standard y) = 1 := pdf_one _ (fun _ => one_pos)
  unfold hellinger spectralH
  simp_rw [h]
  have hsum : Integrable (fun y => pdf m e y + standard y) volume := (pdf_int m e).add hs
  rw [integral_sub hsum (hi.const_mul 2),
    integral_add (pdf_int m e) hs, integral_const_mul, hm, pdf_one _ he, affinity m e he]
  congr 1
  ring

#print axioms log_ratio
#print axioms hellinger_eq

def law (p : V d → ℝ) := volume.withDensity (fun y => ENNReal.ofReal (p y))

theorem law_pdf (m e : V d) (he : ∀ i, 0 < e i) :
    law (pdf m e) = Measure.pi (fun i => gaussianReal (m i) (e i).toNNReal) := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [law, withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal (pdf_int m e).integrableOn
      (Filter.Eventually.of_forall (fun y => (pdf_pos m y he).le)),volume_pi,Measure.restrict_pi_pi]
  unfold pdf
  rw [integral_fintype_prod_eq_prod (fun i => axis (m i) (e i)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fun x => (axis_pos _ x (he i)).le))]
  exact prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral _
    (Real.toNNReal_pos.mpr (he i)).ne' (s i)).symm

def diagonal (m e : V d) (z : V d) : V d := fun i => m i + Real.sqrt (e i)*z i

theorem axis_map (m : ℝ) {e : ℝ} (he : 0 < e) :
    Measure.map (fun z => m + Real.sqrt e * z) (gaussianReal 0 1) =
      gaussianReal m e.toNNReal := by
  have h₁ : Measurable (fun x : ℝ => m + x) := measurable_const.add measurable_id
  have h₂ : Measurable (fun x : ℝ => Real.sqrt e * x) := measurable_const.mul measurable_id
  change Measure.map ((fun x => m+x) ∘ (fun x => Real.sqrt e * x)) _ = _
  rw [← Measure.map_map h₁ h₂,gaussianReal_map_const_mul,gaussianReal_map_const_add,
    mul_zero,zero_add,mul_one]
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal _ he.le]
  exact Real.sq_sqrt he.le

theorem diagonal_law (m e : V d) (he : ∀ i, 0 < e i) :
    Measure.map (diagonal m e) (law standard) = law (pdf m e) := by
  rw [standard,law_pdf (0 : V d) (1 : V d) (fun _ => one_pos),law_pdf m e he]
  let f := fun i (z : ℝ) => m i + Real.sqrt (e i) * z
  have hm (i) : Measurable (f i) := measurable_const.add (measurable_const.mul measurable_id)
  have hme (i) := (hm i).aemeasurable (μ := gaussianReal 0 1)
  have : ∀ i, IsProbabilityMeasure (Measure.map (f i) (gaussianReal 0 1)) := fun i => by
    rw [show Measure.map (f i) (gaussianReal 0 1) = _ from axis_map (m i) (he i)]
    infer_instance
  have h : (1:ℝ).toNNReal = 1 := by simp
  simp only [Pi.zero_apply,Pi.one_apply,h]
  exact (Measure.pi_map_pi (f := f) hme).trans (congrArg Measure.pi
    (funext fun i => axis_map (m i) (he i)))

/-- Common coordinates for the pair of Gaussians. -/
def coords (A : Mat d) (b x : V d) : V d := b + A *ᵥ x

def induced (A : Mat d) (b : V d) (p : V d → ℝ) (x : V d) := |A.det| * p (coords A b x)

theorem coords_measurable (A : Mat d) (b : V d) : Measurable (coords A b) :=
  measurable_const.add (Matrix.toLin' A).continuous_of_finiteDimensional.measurable

theorem pdf_measurable (m e : V d) : Measurable (pdf m e) :=
  Finset.measurable_prod univ fun i _ =>
    (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)

theorem induced_measurable (A : Mat d) (b : V d) {p : V d → ℝ} (hp : Measurable p) :
    Measurable (induced A b p) :=
  measurable_const.mul (hp.comp (coords_measurable _ _))

theorem coords_volume {A : Mat d} (ha : A.det ≠ 0) (b : V d) :
    Measure.map (coords A b) volume = ENNReal.ofReal |A.det⁻¹| • volume := by
  have h := measurePreserving_add_left (volume : Measure (V d)) b
  change Measure.map ((fun x => b+x) ∘ Matrix.toLin' A) volume = _
  rw [← Measure.map_map h.measurable (Matrix.toLin' A).continuous_of_finiteDimensional.measurable,
    Real.map_matrix_volume_pi_eq_smul_volume_pi ha,Measure.map_smul _ h.measurable.aemeasurable,h.map_eq]

theorem induced_integral {A : Mat d} (ha : A.det ≠ 0) (b : V d) {p : V d → ℝ}
    (hp : Measurable p) :
    (∫ x, induced A b p x) = ∫ y, p y := by
  unfold induced
  rw [integral_const_mul,← integral_map (coords_measurable A b).aemeasurable hp.aestronglyMeasurable,
    coords_volume ha,integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    smul_eq_mul, ← mul_assoc,abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr ha),one_mul]

theorem induced_hellinger {A : Mat d} (ha : A.det ≠ 0) (b : V d)
    {p q : V d → ℝ} (hp : Measurable p) (hq : Measurable q) :
    hellinger (induced A b p) (induced A b q) = hellinger p q := by
  let f := fun y => (Real.sqrt (p y) - Real.sqrt (q y))^2
  have hf : Measurable f := (hp.sqrt.sub hq.sqrt).pow_const _
  have he (x : V d) : (Real.sqrt (induced A b p x) - Real.sqrt (induced A b q x))^2 =
      induced A b f x := by
    unfold induced f
    rw [Real.sqrt_mul (abs_nonneg _),Real.sqrt_mul (abs_nonneg _),← mul_sub,mul_pow,
      Real.sq_sqrt (abs_nonneg _)]
  unfold hellinger
  simp_rw [he]
  rw [induced_integral ha b hf]

theorem induced_hellinger_eq {A : Mat d} (ha : A.det ≠ 0) (b m e : V d)
    (he : ∀ i, 0 < e i) :
    hellinger (induced A b (pdf m e)) (induced A b standard) = spectralH m e := by
  rw [induced_hellinger ha b (pdf_measurable m e) (show Measurable (standard : V d → ℝ) from pdf_measurable _ _),hellinger_eq m e he]

theorem induced_log_ratio (A : Mat d) (b m e x z : V d) (he : ∀ i, 0 < e i)
    (hy : ∀ i, coords A b x i = m i + Real.sqrt (e i)*z i) :
    induced A b (pdf m e) x = (Real.sqrt (induced A b standard x) *
      Real.exp (logRoot e (coords A b x) z))^2 := by
  unfold induced
  rw [log_ratio m e _ z he hy,Real.sqrt_mul (abs_nonneg _),mul_assoc,mul_pow (Real.sqrt |A.det|),
    Real.sq_sqrt (abs_nonneg _)]

/-- Transport of Lebesgue densities under any invertible affine map. -/
theorem induced_map {A : Mat d} (ha : A.det ≠ 0) (b : V d) {p : V d → ℝ}
    (hp : Measurable p) : Measure.map (coords A b) (law (induced A b p)) = law p := by
  have hm := coords_measurable A b
  ext S hs
  rw [Measure.map_apply hm hs, law, law, withDensity_apply _ (hm hs), withDensity_apply _ hs]
  unfold induced
  simp_rw [ENNReal.ofReal_mul (abs_nonneg _)]
  rw [lintegral_const_mul _ (show Measurable (fun x => ENNReal.ofReal (p (coords A b x))) from (hp.comp hm).ennreal_ofReal), ← setLIntegral_map hs hp.ennreal_ofReal hm,
    coords_volume ha, Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _),abs_inv,mul_inv_cancel₀ (abs_ne_zero.mpr ha),
    ENNReal.ofReal_one,one_mul]

def residual (m e y : V d) : V d := fun i => (y i - m i)/Real.sqrt (e i)

theorem residual_measurable (m e : V d) : Measurable (residual m e) :=
  Measurable.of_eval fun i =>
    ((measurable_pi_apply i).sub measurable_const).div_const _

theorem diagonal_measurable (m e : V d) : Measurable (diagonal m e) :=
  Measurable.of_eval fun i =>
    measurable_const.add (measurable_const.mul (measurable_pi_apply i))

theorem residual_map (m e : V d) (he : ∀ i, 0 < e i) :
    Measure.map (residual m e) (law (pdf m e)) = law standard := by
  rw [← diagonal_law m e he, Measure.map_map (residual_measurable _ _) (diagonal_measurable _ _)]
  have hid : residual m e ∘ diagonal m e = id := by
    funext x i
    simp only [Function.comp_apply,residual,diagonal,add_sub_cancel_left,id]
    exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (he i)).ne'
  rw [hid,Measure.map_id]

theorem diagonal_residual (m e y : V d) (he : ∀ i, 0 < e i) (i : Fin d) :
    y i = m i + Real.sqrt (e i) * residual m e y i := by
  rw [residual,mul_div_cancel₀ _ (Real.sqrt_pos.mpr (he i)).ne']
  ring

#print axioms induced_hellinger_eq
#print axioms induced_map
#print axioms residual_map

end GMM.Gaussian
end
end PartGaussianAffinity

section PartGaussianAligned
noncomputable section
namespace GMM.Gaussian
open MeasureTheory ProbabilityTheory GMM.Fit GMM.Geometry GMM.Taylor GMM.Pipeline Finset Matrix
variable {d : ℕ}

theorem induced_density {A : Mat d} (ha : A.det ≠ 0) (b m e : V d)
    (he : ∀ i, 0 < e i) : Density volume (induced A b (pdf m e)) := by
  have hi : (∫ x, induced A b (pdf m e) x) = 1 :=
    (induced_integral ha b (pdf_measurable _ _)).trans (pdf_one m he)
  refine ⟨?_,fun x => mul_nonneg (abs_nonneg _) (pdf_pos _ _ he).le,hi⟩
  by_contra h
  rw [integral_undef h] at hi
  exact zero_ne_one hi

theorem standard_law : law (standard : V d → ℝ) = Hermite.standard d := by
  rw [standard,law_pdf (0 : V d) (1 : V d) (fun _ => one_pos)]
  simp [Hermite.standard]

theorem reference_whitens {A : Mat d} (ha : A.det ≠ 0) (b : V d) :
    Hermite.Whitens volume (induced A b standard) (coords A b) :=
  ⟨coords_measurable _ _,(induced_map ha b (show Measurable standard from
    pdf_measurable _ _)).trans standard_law⟩

theorem component_whitens {A : Mat d} (ha : A.det ≠ 0) (b m e : V d)
    (he : ∀ i, 0 < e i) :
    Hermite.Whitens volume (induced A b (pdf m e)) (residual m e ∘ coords A b) := by
  refine ⟨(residual_measurable _ _).comp (coords_measurable _ _),?_⟩
  change Measure.map _ (law (induced A b (pdf m e))) = _
  rw [← Measure.map_map (residual_measurable _ _) (coords_measurable _ _),
    induced_map ha b (pdf_measurable m e),residual_map m e he,standard_law]

/-- The same pair of densities satisfies the Taylor approximation
hypotheses for any fixed whitening W yielding these coordinates by a
linear map. -/
theorem aligned {A : Mat d} (ha : A.det ≠ 0) (b m e : V d)
    (he : ∀ i, 0 < e i) (W : V d → V d) (U : Mat d)
    (hW : ∀ x, coords A b x = U *ᵥ W x) :
    Aligned volume (induced A b (pdf m e)) (induced A b standard) W
      (hellinger (induced A b (pdf m e)) (induced A b standard)) := by
  refine ⟨m,e,U,coords A b,residual m e ∘ coords A b,he,induced_hellinger_eq ha b m e he,
    reference_whitens ha b,component_whitens ha b m e he,fun x i => congrFun (hW x) i,
    fun x i => diagonal_residual m e _ he i,?_⟩
  funext x
  exact induced_log_ratio A b m e x _ he (diagonal_residual m e _ he)

theorem standard_formula (x : V d) :
    standard x = (Real.sqrt (2*Real.pi))⁻¹ ^ d *
      Real.exp (-(x ⬝ᵥ x)/2) := by
  simp only [standard,pdf,axis,Pi.zero_apply,Pi.one_apply,gaussianPDFReal_def,Real.toNNReal_one,
    NNReal.coe_one,mul_one,sub_zero,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    ← Real.exp_sum,← sum_div,sum_neg_distrib,dotProduct,sq]

theorem ortho_det {R : Mat d} (hr : Rᵀ * R = 1) : |R.det| = 1 := by
  have hp := congrArg Matrix.det hr
  rw [det_mul,det_transpose,det_one,← sq] at hp
  rw [← Real.sqrt_sq_eq_abs,hp,Real.sqrt_one]

theorem rotate_standard {R : Mat d} (hr : Rᵀ * R = 1) (x : V d) :
    standard (R *ᵥ x) = standard x := by
  have he : (R *ᵥ x) ⬝ᵥ (R *ᵥ x) = x ⬝ᵥ x := by
    calc
      _ = (x ᵥ* Rᵀ) ⬝ᵥ (R *ᵥ x) := by rw [Matrix.vecMul_transpose]
      _ = _ := by rw [← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,hr,one_mulVec]
  rw [standard_formula,standard_formula,he]

theorem rotated {R : Mat d} (hr : Rᵀ * R = 1) (A : Mat d) (b : V d) :
    induced (R * A) (R *ᵥ b) standard = induced A b standard := by
  funext x
  have he : coords (R*A) (R *ᵥ b) x = R *ᵥ coords A b x := by
    rw [coords,coords,mulVec_add,mulVec_mulVec]
  rw [induced,induced,det_mul,abs_mul,ortho_det hr,one_mul,he,rotate_standard hr]

theorem rotated_aligned {R A : Mat d} (hr : Rᵀ * R = 1) (ha : A.det ≠ 0) (b m e : V d)
    (he : ∀ i, 0 < e i) :
    let p := induced (R*A) (R *ᵥ b) (pdf m e)
    let h := induced A b standard
    Aligned volume p h (coords A b) (hellinger p h) := by
  have hR : R.det ≠ 0 := abs_ne_zero.mp (by rw [ortho_det hr]; norm_num)
  have hRA : (R*A).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hR ha
  have h := aligned hRA (R *ᵥ b) m e he (coords A b) R (by
    intro x
    rw [coords,coords,mulVec_add,mulVec_mulVec])
  rw [rotated hr] at h
  exact h

#print axioms rotated_aligned

theorem centered_axis (c r y : ℝ) (hr : 0 < r) :
    axis (-c/r) ((r^2)⁻¹) y = r * axis 0 1 (c + r*y) := by
  have hp := axis_pos (-c/r) y (show 0 < (r^2)⁻¹ by positivity)
  have hq := axis_pos 0 (c+r*y) one_pos
  apply Real.log_injOn_pos hp (mul_pos hr hq)
  rw [Real.log_mul hr.ne' hq.ne',log_axis _ _ (by positivity),log_axis _ _ one_pos,
    Real.log_inv,Real.log_pow,Real.log_one]
  push_cast
  field_simp
  ring

theorem reparametrize (r c : V d) (hr : ∀ i, 0 < r i) :
    pdf (fun i => -c i / r i) (fun i => ((r i)^2)⁻¹) =
      induced (Matrix.diagonal r) c standard := by
  funext y
  have hd : 0 < ∏ i, r i := prod_pos fun i _ => hr i
  rw [induced,det_diagonal,abs_of_pos hd,standard,pdf,pdf,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [Pi.zero_apply,Pi.one_apply,coords,Pi.add_apply,Matrix.mulVec_diagonal]
  exact centered_axis _ _ _ (hr i)

theorem induced_comp (B A : Mat d) (c b : V d) (p : V d → ℝ) :
    induced A b (induced B c p) = induced (B*A) (c + B *ᵥ b) p := by
  funext x
  simp only [induced,coords,det_mul,abs_mul,mulVec_add,mulVec_mulVec,add_assoc]
  ring

theorem svd_from_gram {B U : Mat d} (hB : B.det ≠ 0)
    (r : V d) (he : Bᵀ * B = Uᵀ * Matrix.diagonal (fun i => (r i)^2) * U) :
    ∃ R : Mat d, Rᵀ*R = 1 ∧ R*B = Matrix.diagonal r * U := by
  let D := Matrix.diagonal r
  have hi := isUnit_iff_ne_zero.mpr hB
  have hd : Dᵀ * D = Matrix.diagonal (fun i => (r i)^2) := by
    have hd : Dᵀ = D := by
      ext i j
      by_cases h : i = j
      · subst j; rfl
      · simp [D,h,Ne.symm h]
    rw [hd,show D = Matrix.diagonal r from rfl,diagonal_mul_diagonal]
    simp [pow_two]
  have hg : (D*U)ᵀ * (D*U) = Bᵀ*B := by
    rw [transpose_mul, ← Matrix.mul_assoc,Matrix.mul_assoc Uᵀ,hd,he]
  refine ⟨(D*U)*B⁻¹,?_,?_⟩
  · rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (B⁻¹)ᵀ,hg,
      ← Matrix.mul_assoc (B⁻¹)ᵀ Bᵀ B,← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv B hi,transpose_one,Matrix.one_mul,Matrix.mul_nonsing_inv B hi]
  · rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul B hi,Matrix.mul_one]

theorem singular_axes {B : Mat d} (hB : B.det ≠ 0) :
    ∃ (U R : Mat d) (r : V d), Uᵀ*U = 1 ∧ Rᵀ*R = 1 ∧ (∀ i, 0 < r i) ∧
      R*B = Matrix.diagonal r * U := by
  have hp : (Bᵀ * B).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.PosDef.conjTranspose_mul_self B (Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hB)))
  let Q := hp.isHermitian.eigenvectorUnitary
  let U : Mat d := (Q : Mat d)ᵀ
  let r := fun i => Real.sqrt (hp.isHermitian.eigenvalues i)
  have hU : Uᵀ * U = 1 := by
    unfold U
    rw [transpose_transpose,← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.star_eq_conjTranspose]
    exact Q.property.2
  have hr (i) : 0 < r i := Real.sqrt_pos.mpr (hp.eigenvalues_pos i)
  have he : Bᵀ * B = Uᵀ * Matrix.diagonal (fun i => (r i)^2) * U := by
    have hs : (fun i => (r i)^2) = hp.isHermitian.eigenvalues :=
      funext fun i => Real.sq_sqrt (hp.eigenvalues_pos i).le
    rw [hs]
    unfold U
    rw [transpose_transpose]
    simpa [Q,Matrix.star_eq_conjTranspose] using hp.isHermitian.spectral_theorem
  obtain ⟨R,hR,h⟩ := svd_from_gram hB r he
  exact ⟨U,R,r,hU,hR,hr,h⟩

/-- Every pair of invertible affine Gaussian densities is aligned for
the same fixed reference coordinates, independent of which component
is compared against the reference. -/
theorem pair_aligned {P H : Mat d} (hp : P.det ≠ 0) (hh : H.det ≠ 0) (c b : V d) :
    Aligned volume (induced P c standard) (induced H b standard) (coords H b)
      (hellinger (induced P c standard) (induced H b standard)) := by
  have hb : (P * H⁻¹).det ≠ 0 := by
    rw [det_mul,det_nonsing_inv,Ring.inverse_eq_inv]
    exact mul_ne_zero hp (inv_ne_zero hh)
  obtain ⟨U,R,r,hU,hR,hr,he⟩ := singular_axes hb
  let t := R *ᵥ c - Matrix.diagonal r *ᵥ (U *ᵥ b)
  have hm : Matrix.diagonal r * (U * H) = R * P := by
    rw [← Matrix.mul_assoc, ← he, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.mpr hh),Matrix.mul_one]
  have ht : t + Matrix.diagonal r *ᵥ (U *ᵥ b) = R *ᵥ c := sub_add_cancel _ _
  have h := rotated_aligned hU hh b (fun i => -t i/r i) (fun i => ((r i)^2)⁻¹)
    (fun i => inv_pos.mpr (sq_pos_of_pos (hr i)))
  dsimp only at h
  rw [reparametrize r t hr, induced_comp, hm, ht, rotated hR] at h
  exact h

#print axioms pair_aligned

end GMM.Gaussian
end
end PartGaussianAligned

section PartGaussianMetric
noncomputable section
namespace GMM.Gaussian
open MeasureTheory ProbabilityTheory GMM.Fit GMM.Geometry GMM.Taylor GMM.Pipeline Matrix
open scoped RealInnerProductSpace
variable {d : ℕ}

/-- A nonsingular Gaussian represented by an affine whitening map. -/
structure Component (d : ℕ) where
  matrix : Mat d
  bias : V d
  nonsingular : matrix.det ≠ 0

namespace Component
variable (p q : Component d)

def density := induced p.matrix p.bias standard
def whitening := coords p.matrix p.bias

theorem isDensity : Density volume p.density :=
  induced_density p.nonsingular p.bias 0 1 (fun _ => one_pos)

theorem measurable : Measurable p.density :=
  induced_measurable _ _ (show Measurable (standard : V d → ℝ) from pdf_measurable _ _)

theorem whitens : Hermite.Whitens volume p.density p.whitening :=
  reference_whitens p.nonsingular p.bias

def root (x : V d) := Real.sqrt (p.density x)

theorem root_mem : MemLp p.root 2 volume := by
  have ht := p.measurable.sqrt.aestronglyMeasurable (μ := volume)
  apply (memLp_two_iff_integrable_sq ht).mpr
  simpa only [Real.sq_sqrt (p.isDensity.nonnegative _)] using p.isDensity.integrable

def rootLp : Lp ℝ 2 (volume : Measure (V d)) := p.root_mem.toLp p.root

instance : PseudoMetricSpace (Component d) := PseudoMetricSpace.induced rootLp inferInstance

theorem dist_eq : dist p q = hellinger p.density q.density := by
  let f := p.rootLp - q.rootLp
  have hf : (f : V d → ℝ) =ᵐ[volume] (fun x => p.root x - q.root x) := by
    filter_upwards [Lp.coeFn_sub p.rootLp q.rootLp,p.root_mem.coeFn_toLp,q.root_mem.coeFn_toLp]
      with x hx hp hq
    change (p.rootLp - q.rootLp : Lp ℝ 2 (volume : Measure (V d))) x = _
    rw [hx,Pi.sub_apply]
    exact congrArg₂ (· - ·) hp hq
  have hi : ‖f‖^2 = ∫ x, (p.root x - q.root x)^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  change dist p.rootLp q.rootLp = _
  rw [dist_eq_norm]
  change ‖f‖ = Real.sqrt (∫ x, (p.root x - q.root x)^2)
  rw [← hi,Real.sqrt_sq (norm_nonneg _)]

theorem aligned : Aligned volume p.density q.density q.whitening (dist p q) := by
  rw [dist_eq]
  exact pair_aligned p.nonsingular q.nonsingular p.bias q.bias

#print axioms aligned

theorem strictly_positive (x : V d) : 0 < p.density x :=
  mul_pos (abs_pos.mpr p.nonsingular) (standard_pos _)

end Component
end GMM.Gaussian
end
end PartGaussianMetric

section PartGaussianModel
noncomputable section
namespace GMM.Gaussian.Component
open MeasureTheory ProbabilityTheory GMM.Fit GMM.Optimize GMM.Pilot Matrix
variable {d : ℕ}

/-- A component with mean m and latent-to-observation map L. -/
def ofFactor (m : V d) (L : Mat d) (hl : L.det ≠ 0) : Component d :=
  ⟨L⁻¹, -(L⁻¹ *ᵥ m), by
    rw [det_nonsing_inv,Ring.inverse_eq_inv]
    exact inv_ne_zero hl⟩

theorem law_ofFactor (m : V d) (L : Mat d) (hl : L.det ≠ 0) :
    law (ofFactor m L hl).density = Measure.map (location m L) (law standard) := by
  let p := ofFactor m L hl
  have hw : Measure.map p.whitening (law p.density) = law standard :=
    induced_map p.nonsingular p.bias (show Measurable (standard : V d → ℝ) from pdf_measurable _ _)
  have h₁ : Measurable (location m L) := coords_measurable L m
  have h₂ : Measurable p.whitening := coords_measurable _ _
  have hid : location m L ∘ p.whitening = id := by
    funext x
    change m + L *ᵥ (-(L⁻¹ *ᵥ m) + L⁻¹ *ᵥ x) = x
    rw [mulVec_add,mulVec_neg,mulVec_mulVec,mulVec_mulVec,Matrix.mul_nonsing_inv L
      (isUnit_iff_ne_zero.mpr hl),one_mulVec,one_mulVec,add_neg_cancel_left]
  rw [← hw,Measure.map_map h₁ h₂,hid,Measure.map_id]

theorem factor_pushforward (m : V d) (L : Mat d) (hl : L.det ≠ 0) :
    Measure.map (WithLp.toLp 2) (law (ofFactor m L hl).density) =
      Measure.map (fun z : H d => WithLp.toLp 2 (location m L z.ofLp)) (stdGaussian (H d)) := by
  have h₁ := (PiLp.volume_preserving_toLp (Fin d)).measurable
  have h₂ : Measurable (location m L) := coords_measurable L m
  have h₃ := (PiLp.volume_preserving_ofLp (Fin d)).measurable
  rw [law_ofFactor,standard_law,Hermite.standard,← map_pi_eq_stdGaussian,Measure.map_map h₁ h₂,
    Measure.map_map (show Measurable (fun z : H d => WithLp.toLp 2 (location m L z.ofLp)) from
      h₁.comp (h₂.comp h₃)) h₁]
  rfl

def ofCovariance (m : V d) (Q : Mat d) (hq : Q.PosDef) : Component d :=
  ofFactor m (factorOf Q) (factorOf_det hq)

/-- The density used for fitting has precisely the multivariate Gaussian
law in mathlib for every positive definite covariance. -/
theorem ofCovariance_law (m : V d) (Q : Mat d) (hq : Q.PosDef) :
    Measure.map (WithLp.toLp 2) (law (ofCovariance m Q hq).density) =
      multivariateGaussian (WithLp.toLp 2 m) Q := by
  rw [ofCovariance,factor_pushforward,latent_law]

#print axioms ofCovariance_law
end GMM.Gaussian.Component
end
end PartGaussianModel

section PartIIDModel
noncomputable section
namespace GMM.Taylor
open GMM.Geometry GMM.Hermite GMM.Pipeline GMM.Blocks GMM.Fit MeasureTheory Finset
open GMM.Optimize (H)
open GMM.Composition (mix)
variable {X Y Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ξ] [PseudoMetricSpace Y]
  {k n r d L : ℕ}

/-- The same target distribution is used for every possible reference list.
The reference envelope itself can depend on the list. The two fitting batches
need only have the stated marginals. -/
def Sampled (d L : ℕ) (ν : Measure Ξ) (law : Measure X) (T : Trial X Y Ξ k n n r)
    (g : Fin k → Y) (w : Fin k → ℝ) (ys : List Y) (P : H r → H r)
    (η R : ℝ) : Prop :=
  ∃ (J : ℕ) (E : Fin r ≃ Coord J ((d+(2*L-1)).choose (2*L-1)))
    (h : Fin J → X → ℝ) (W : Fin J → X → Fin d → ℝ),
    T.K = region E ∧ T.Z = coordinatesOf E h (basis W L) ∧
    T.R = R ∧ R = (J:ℝ) * ((d+(2*L-1)).choose (2*L-1)) ∧
    (∀ x, envelope (fun j => h j x) (fun j => basis W L j x) R = 1) ∧
    (∀ j, Density T.base (h j)) ∧ (∀ j, Measurable (h j)) ∧
    (∀ j, Whitens T.base (h j) (W j)) ∧
    (∀ i, Density T.base (T.p i)) ∧ (∀ i, Measurable (T.p i)) ∧
    (∀ i, ∀ y ∈ ys, scale d L * dist (g i) y < 1 →
      ∃ j, Aligned T.base (T.p i) (h j) (W j) (dist (g i) y)) ∧
    (∀ u, Measurable (score T.Z u)) ∧ Projector T.K P (η^2/(16*R^2)) ∧
    IsProbabilityMeasure T.base ∧ law = Concentration.target T.base (mix w T.p) ∧
    ∃ a b : Ξ → Fin n → X,
      MeasurePreserving a ν (Measure.pi fun _ => T.base) ∧
      MeasurePreserving b ν (Measure.pi fun _ => law) ∧
      (∀ t i, T.z t i = T.Z (a t i)) ∧ (∀ t i, T.z' t i = T.Z (b t i))

theorem Sampled.inputs {ν : Measure Ξ} {law : Measure X} {T : Trial X Y Ξ k n n r}
    {g : Fin k → Y} {w : Fin k → ℝ} {ys : List Y} {P : H r → H r} {η R : ℝ}
    (hi : Sampled d L ν law T g w ys P η R) (hR₁ : 1 ≤ R) (hr : 0 < r) (hn : 0 < n)
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) :
    Inputs d L ν T g w ys P η R 6144 := by
  obtain ⟨J,E,h,W,hK,hZ,hR,hsize,hE,hh,hm,hw,hp,hpm,ha,hmeas,hP,hbase,hfixed,
    a,b,ha',hb',hz,hz'⟩ := hi
  refine ⟨J,E,h,W,hK,hZ,hR,hsize,hE,hh,hm,hw,hp,hpm,ha,hmeas,fun t i =>
    ⟨a t i,hz t i⟩,hP,?_⟩
  have sys : System T E h (basis W L) R := by
    rw [hsize] at hR hE ⊢
    exact Hermite.system T E h (index d (2*L-1)) W (index_injective _ _)
      hw hm (fun j => (hh j).nonnegative) hK hZ hR hE
  have hmix : Measurable (mix w T.p) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (hpm i)
  obtain ⟨h₀,_,h₁⟩ := Composition.mix_density T.base w T.p hw₀ hw₁
    (fun i => (hp i).integrable) (fun i => (hp i).nonnegative) (fun i => (hp i).mass)
  rw [hfixed] at hb'
  exact Concentration.expected_marginals T.base hmix h₀ h₁ hmeas hR₁
    (sys.bound (by linarith)) hr hn hn ha' hb' hz hz'

#print axioms GMM.Taylor.Sampled.inputs
end GMM.Taylor
end
end PartIIDModel

section PartNodeTrials
noncomputable section
namespace GMM.TreeEvent
open MeasureTheory GMM.Schedule GMM.Adaptive
variable {k d B : ℕ} {Y Ω W : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace W] [MeasurableSpace Ω]

/-- A fixed-law shared batch and the node-local obligations. All coordinates
may be selected after seeing the batch. -/
def NodeTrials (μ : Measure Ω) (law : Measure (VC.Point d))
    (u : Ω → Call W Y k) (g : Fin k → Y) (w : Fin k → ℝ) (b t : ℝ) (n : ℕ) : Prop :=
  ∃ (z : Ω → Fin n → VC.Point d) (bad : ℕ → Set Ω),
    MeasurePreserving z μ (Measure.pi fun _ => law) ∧
    (∀ i < TreeCost.nodes b t d k, μ.real (bad i) ≤ 15*t^3 / b^14 + t^3 / b^15) ∧
    (∀ ω, VC.Accurate k law b t (z ω) → (∀ i < TreeCost.nodes b t d k, ω ∉ bad i) →
      Valid (u ω) g w d b t)

theorem NodeTrials.events {μ : Measure Ω} {law : Measure (VC.Point d)}
    [IsProbabilityMeasure law] {u : Ω → Call W Y k} {g : Fin k → Y} {w : Fin k → ℝ}
    {τ : ℝ} {j : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (ht : 0 < τ) (hb : 20001*d*k ≤ B)
    (h : NodeTrials μ law u g w (precision B (10000*k) j) (threshold τ j) (batch B τ k j))
    (hn : 10^10 * ((d:ℝ)^2 + Real.log (400 * (2:ℝ)^j)) * precision B (10000*k) j^(6120*k) /
        (threshold τ j)^2 ≤ (batch B τ k j : ℝ)) :
    Events μ u g w d (precision B (10000*k) j) (threshold τ j) 15 (rate j / 400) := by
  obtain ⟨z,bad,hz,hnodes,hgood⟩ := h
  have hdk : 1 ≤ d*k := Nat.mul_pos hd hk
  rw [Nat.mul_assoc] at hb
  have hB : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hL : 0 < 10000*(k:ℝ) := by positivity
  have hl : 16*(d:ℝ)*k ≤ precision B (10000*k) j := by
    refine le_trans (b := (B:ℝ)) ?_ ((target_ge (by linarith : (0:ℝ) < B) hL j).trans
      (target_dyadic hB hL j).1)
    exact_mod_cast (show 16*d*k ≤ B by rw [Nat.mul_assoc]; omega)
  have hξ : 0 < rate j / 400 := by unfold rate; positivity
  have hξ' : rate j / 400 ≤ 1 := by
    unfold rate
    linarith [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := j)]
  have hw : 0 < threshold τ j := by unfold threshold; positivity
  rw [show 400 * (2:ℝ)^j = 1 / (rate j / 400) by rw [rate_eq]; field_simp] at hn
  obtain ⟨E,_,hE,haccurate⟩ := VC.bad_batch law hd hk hξ hξ' hw hl le_rfl hn hz
  exact ⟨⟨E,bad,hE,hnodes,fun ω hω => hgood ω (haccurate ω hω)⟩⟩

#print axioms GMM.TreeEvent.NodeTrials.events
end GMM.TreeEvent
end
end PartNodeTrials

section PartSampledTree
namespace GMM.Pipeline
noncomputable section
open MeasureTheory Finset GMM.Adaptive GMM.Schedule GMM.Dimension GMM.Fit
open GMM.Optimize (H)
variable {k d n r B s D : ℕ} {Y Ω Ξ : Type*}
  [PseudoMetricSpace Y] [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- The fresh samples and shared batches have a fixed target law. The
per-node event bounds, local run correctness, projection, measurability
and primitive work bounds still appear in the hypotheses. -/
theorem sampled_tree {W : Type*} [PseudoMetricSpace W]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (law : Measure (VC.Point d)) [IsProbabilityMeasure law]
    (T : Ω → Trial (VC.Point d) Y Ξ k n n r) (g : Fin k → Y) (w : Fin k → ℝ)
    (U : Ω → ℕ → TreeEvent.Call W Y k)
    (P : Ω → H r → H r) (pilots : Ω → ℕ → ℕ) (op : Ω → ℕ → ℝ)
    (pairs fitWork : Ω → ℝ)
    {ε η τ R : ℝ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hb : 20001*d*k ≤ B) (hD : D+2+1 ≤ B)
    (hr : 0 < r) (hr' : r ≤ coordinates d k) (hR : 1 ≤ R) (hRr : R ≤ r)
    (hdim : (r:ℝ) ≤ R^2)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hη : η = ε/(12*coordinates d k)) (hτ : τ = η/(2*k))
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hb₀ : (10:ℝ)^12 ≤ B)
    (hn : n = FitCost.samples (10^11) R η r)
    (hlist : ∀ ω, ∀ j < scales τ, (T ω).H j =
      TreeEvent.output (U ω j) d (precision B (10000*k) j) (threshold τ j))
    (hnodes : ∀ j < scales τ,
      TreeEvent.NodeTrials μ law (fun ω => U ω j) g w (precision B (10000*k) j)
        (threshold τ j) (batch B τ k j))
    (hcalls : ∀ ω, ∀ j < scales τ,
      let b := precision B (10000*k) j
      let u := threshold τ j
      let N := (TreeCost.nodes b u d k : ℝ)
      (pilots ω j:ℝ) ≤ N * TreeCost.pilots b u ∧
      op ω j ≤ N * TreeCost.nodeWork B b u k (batch B τ k j) s D)
    (hpr : ∀ ω, pairs ω ≤ (B:ℝ)^((s+400000)*k) *
      ((pool τ (precision B (10000*k)) (T ω).H).length : ℝ)^2)
    (ht₂ : ∀ ω, fitWork ω ≤ FitCost.work ((B:ℝ)^k) (10^11) R η r s)
    (hmodel : ∀ ω, AdaptiveOK g w τ B (10000*k) (refs (T ω) τ B) →
      Taylor.Sampled d (10000*k) ν law (T ω) g w (refs (T ω) τ B) (P ω) η R)
    (hmeas : MeasurableSet (success T w hr P η R ε)) :
    9/10 ≤ (μ.prod ν).real (success T w hr P η R ε) ∧
    ∀ ω, (refs (T ω) τ B).length ≤ k ∧
      (∑ j ∈ range (scales τ), ((batch B τ k j : ℝ) + pilots ω j)) + 2 * (n:ℝ) ≤
        (B:ℝ)^(k*(s+400000+(D+2)+7003+80007)) * (1/ε)^2 ∧
      ((∑ j ∈ range (scales τ), op ω j) + pairs ω) + fitWork ω ≤
        (B:ℝ)^(k*(s+400000+(D+2)+7003+120010)) * (1/ε)^2 * Real.log (2/ε) := by
  have hcp : (1:ℝ) ≤ coordinates d k := by exact_mod_cast coords_pos (d := d) hk
  have hηp : 0 < η := by rw [hη]; positivity
  have ht : 0 < τ := by rw [hτ]; positivity
  have hn₁ : 0 < n := by
    have hr'₁ : (0:ℝ) < r := by exact_mod_cast hr
    have hp : 0 < (n:ℝ) := by
      rw [hn]
      exact lt_of_lt_of_le (by positivity) (FitCost.samples_sufficient _ _ _ _)
    exact_mod_cast hp
  refine tree_taylor (s := s) (D := D) (C := 10^10) (c := 15) (A := 6144)
    (Cf := 10^11) μ ν T g w U P pilots op pairs fitWork hd hk hb hD hr hr' hR hRr hdim
    he he' hη hτ hw hsum (by norm_num) (by norm_num) (by norm_num) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by linarith)
    hn hlist ?_ hcalls hpr ht₂ ?_ hmeas
  · intro j hj hn'
    exact TreeEvent.NodeTrials.events hd hk ht hb (hnodes j hj) hn'
  · intro ω ok
    exact (hmodel ω ok).inputs hR hr hn₁ hw hsum

#print axioms GMM.Pipeline.sampled_tree
end
end GMM.Pipeline
end PartSampledTree

section PartEnvelope
noncomputable section
namespace GMM.Taylor
open GMM.Hermite GMM.Pipeline GMM.Blocks MeasureTheory Finset
open GMM.Optimize (H)
open GMM.Composition (mix)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {d L J : ℕ} {h : Fin J → Ω → ℝ} {W : Fin J → Ω → Fin d → ℝ}

def sampling (h : Fin J → Ω → ℝ) (W : Fin J → Ω → Fin d → ℝ) (L : ℕ) (x : Ω) :=
  envelope (fun j => h j x) (fun j => basis W L j x)
    ((J:ℝ) * ((d+(2*L-1)).choose (2*L-1)))

def under (μ : Measure Ω) (b : Ω → ℝ) :=
  μ.withDensity (fun x => ENNReal.ofReal (b x))

def ratio (b f : Ω → ℝ) (x : Ω) := f x / b x

private theorem basis_measurable
    (hw : ∀ j, Whitens μ (h j) (W j)) (j : Fin J) (i : Fin ((d+(2*L-1)).choose (2*L-1))) :
    Measurable (fun x => basis W L j x i) := by
  have hm := hw j
  unfold Whitens at hm
  exact (tensor_continuous (index d _ i)).measurable.comp hm.measurable

/-- Positivity everywhere follows from the constant Hermite feature.
The Gaussian orthogonality identities give the exact normalizing factor. -/
theorem sampling_valid (L : ℕ) (hJ : 0 < J) (hh : ∀ j, Density μ (h j))
    (hm : ∀ j, Measurable (h j)) (hp : ∀ j x, 0 < h j x)
    (hw : ∀ j, Whitens μ (h j) (W j)) :
    Density μ (sampling h W L) ∧ Measurable (sampling h W L) ∧ ∀ x, 0 < sampling h W L x := by
  let n := 2*L-1
  let m := (d+n).choose n
  have hm' : 0 < m := Nat.choose_pos (by omega)
  let R := (J:ℝ) * m
  have hR : 0 < R := by unfold R; positivity
  have pos (x : Ω) : 0 < sampling h W L x := by
    obtain ⟨i,hi⟩ := index_constant d n
    have hv (j : Fin J) : basis W L j x i = 1 := hi (W j x)
    have hj (j : Fin J) : 0 < ∑ k, (basis W L j x k)^2 :=
      lt_of_lt_of_le (by rw [hv j]; norm_num : 0 < (basis W L j x i)^2)
        (single_le_sum (f := fun k => (basis W L j x k)^2)
          (fun _ _ => sq_nonneg _) (mem_univ i))
    exact div_pos (sum_pos (fun j _ => mul_pos (hp j x) (hj j))
      ⟨⟨0,hJ⟩,mem_univ _⟩) hR
  let u (j : Fin J) (i : Fin m) (x : Ω) := h j x * (basis W L j x i)^2
  have horth (j : Fin J) (i : Fin m) :
      Integrable (u j i) μ ∧ (∫ x, u j i x ∂μ) = 1 := by
    have ho := (hw j).pair (hm j) (hh j).nonnegative (index d n i) (index d n i)
    simpa only [u,basis,vector,n,sq,mul_assoc,ite_true] using ho
  have hint (j : Fin J) : Integrable (fun x => ∑ i, u j i x) μ :=
    integrable_finsetSum _ fun i _ => (horth j i).1
  have hu : sampling h W L = fun x => (∑ j, ∑ i, u j i x) / R := by
    funext x
    simp only [sampling,envelope,mul_sum,u,R,m,n]
  refine ⟨⟨?_,fun x => (pos x).le,?_⟩,?_,pos⟩
  · rw [hu]
    exact (integrable_finsetSum _ fun j _ => hint j).div_const R
  · rw [hu,integral_div,integral_finsetSum _ fun j _ => hint j]
    refine (div_eq_iff hR.ne').mpr ?_
    rw [one_mul]
    have hj (j : Fin J) : (∫ x, ∑ i, u j i x ∂μ) = m := by
      rw [integral_finsetSum _ fun i _ => (horth j i).1]
      simp [(horth j _).2]
    simp [hj,R]
  · rw [hu]
    exact (Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ =>
      (hm j).mul ((basis_measurable hw j i).pow_const 2)).div_const _

variable {b p g : Ω → ℝ} {τ : Ω → Fin d → ℝ} {u : ℝ}

theorem ratio_measurable (hb : Measurable b) (hp : Measurable p) :
    Measurable (ratio b p) := hp.div hb

/-- Rebasing at a positive density preserves the original measure. -/
theorem under_ratio (hb : Measurable b) (hpos : ∀ x, 0 < b x) (hp : Measurable p) :
    under (under μ b) (ratio b p) = under μ p := by
  unfold under
  rw [← withDensity_mul μ hb.ennreal_ofReal (ratio_measurable hb hp).ennreal_ofReal]
  congr 1
  funext x
  simp only [Pi.mul_apply,ratio,← ENNReal.ofReal_mul (hpos x).le,mul_div_cancel₀ _ (hpos x).ne']

theorem ratio_density (hb : Measurable b) (hpos : ∀ x, 0 < b x) (hp : Density μ p) :
    Density (under μ b) (ratio b p) := by
  have hf : ∀ᵐ x ∂μ, ENNReal.ofReal (b x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  refine ⟨?_,fun x => div_nonneg (hp.nonnegative x) (hpos x).le,?_⟩
  · apply (integrable_withDensity_iff_integrable_smul' hb.ennreal_ofReal hf).mpr
    simpa only [ratio,ENNReal.toReal_ofReal (hpos _).le,smul_eq_mul,mul_div_cancel₀ _ (hpos _).ne']
      using hp.integrable
  · rw [under,integral_withDensity_eq_integral_toReal_smul hb.ennreal_ofReal hf]
    simpa only [ratio,ENNReal.toReal_ofReal (hpos _).le,smul_eq_mul,mul_div_cancel₀ _ (hpos _).ne']
      using hp.mass

theorem ratio_whitens (hb : Measurable b) (hpos : ∀ x, 0 < b x) (hp : Measurable p)
    (hw : Whitens μ p τ) : Whitens (under μ b) (ratio b p) τ := by
  change MeasurePreserving τ (under (under μ b) (ratio b p)) (standard d)
  rw [under_ratio hb hpos hp]
  exact hw

theorem Aligned.ratio (ha : Aligned μ p g τ u) (hb : Measurable b)
    (hpos : ∀ x, 0 < b x) (hp : Measurable p) (hg : Measurable g) (hn : ∀ x, 0 ≤ g x) :
    Aligned (under μ b) (Taylor.ratio b p) (Taylor.ratio b g) τ u := by
  obtain ⟨m,e,A,Y,Z,he,hu,hY,hZ,hA,hm,hp'⟩ := ha
  refine ⟨m,e,A,Y,Z,he,hu,ratio_whitens hb hpos hg hY,ratio_whitens hb hpos hp hZ,hA,hm,?_⟩
  funext x
  simp only [Taylor.ratio,hp',rootModel,mul_pow,Real.sq_sqrt (hn x),
    Real.sq_sqrt (div_nonneg (hn x) (hpos x).le)]
  ring

theorem under_probability (hb : Density μ b) : IsProbabilityMeasure (under μ b) := by
  constructor
  rw [under,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hb.integrable
      (Filter.Eventually.of_forall (fun x => hb.nonnegative x)),hb.mass,ENNReal.ofReal_one]

/-- A fitted density relative to b becomes an ordinary density by
multiplication by b. -/
theorem from_ratio (hb : Measurable b) (hpos : ∀ x, 0 < b x)
    (hg : Density (under μ b) g) : Density μ (fun x => b x * g x) := by
  have hf : ∀ᵐ x ∂μ, ENNReal.ofReal (b x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hi := (integrable_withDensity_iff_integrable_smul' hb.ennreal_ofReal hf).mp hg.integrable
  have he := hg.mass
  rw [under,integral_withDensity_eq_integral_toReal_smul hb.ennreal_ofReal hf] at he
  simp only [ENNReal.toReal_ofReal (hpos _).le,smul_eq_mul] at hi he
  exact ⟨hi,fun x => mul_nonneg (hpos x).le (hg.nonnegative x),he⟩

/-- TV in the ratio model is TV of the recovered densities. -/
theorem tv_under (hb : Measurable b) (hpos : ∀ x, 0 < b x) (p g : Ω → ℝ) :
    Fit.tv (under μ b) (ratio b p) g = Fit.tv μ p (fun x => b x * g x) := by
  have hf : ∀ᵐ x ∂μ, ENNReal.ofReal (b x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold Fit.tv
  rw [under,integral_withDensity_eq_integral_toReal_smul hb.ennreal_ofReal hf]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (hpos x).le,smul_eq_mul]
  conv_lhs => lhs; rw [← abs_of_pos (hpos x)]
  rw [← abs_mul,mul_sub,ratio,mul_div_cancel₀ _ (hpos x).ne']

omit [MeasurableSpace Ω] in
theorem mix_ratio {k : ℕ} (b : Ω → ℝ) (w : Fin k → ℝ) (p : Fin k → Ω → ℝ) :
    mix w (fun i => ratio b (p i)) = ratio b (mix w p) := by
  funext x
  simp [mix,ratio,mul_div_assoc,Finset.sum_div]

omit [MeasurableSpace Ω] in
theorem normalized_sampling (hpos : ∀ x, 0 < sampling h W L x) (x : Ω) :
    envelope (fun j => ratio (sampling h W L) (h j) x) (fun j => basis W L j x)
      ((J:ℝ) * ((d+(2*L-1)).choose (2*L-1))) = 1 := by
  simp only [envelope,ratio,div_mul_eq_mul_div,← sum_div]
  rw [div_right_comm]
  exact div_self (hpos x).ne'

variable {r n k : ℕ}

theorem measurable_score
    (E : Fin r ≃ Coord J ((d+(2*L-1)).choose (2*L-1)))
    (hm : ∀ j, Measurable (h j)) (hw : ∀ j, Whitens μ (h j) (W j))
    (a : Fit.V r) : Measurable (Fit.score (coordinatesOf E h (basis W L)) a) := by
  unfold Fit.score dotProduct coordinatesOf compress scaled feature
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul
    (measurable_const.mul ((((hm _).mul (basis_measurable hw _ _)).mul
      (basis_measurable hw _ _)).div_const _))

variable {Y Ξ : Type*} [PseudoMetricSpace Y] [MeasurableSpace Ξ]

/-- Construction of the PSD fitting inputs using densities given with
respect to the original base measure. -/
theorem assemble_sampled {ν : Measure Ξ} {T : Trial Ω Y Ξ k n n r} {g : Fin k → Y}
    {w : Fin k → ℝ} {ys : List Y} {P : H r → H r} {η R : ℝ} {p : Fin k → Ω → ℝ}
    (E : Fin r ≃ Coord J ((d+(2*L-1)).choose (2*L-1)))
    (hJ : 0 < J) (hh : ∀ j, Density μ (h j)) (hm : ∀ j, Measurable (h j))
    (hpos : ∀ j x, 0 < h j x) (hw : ∀ j, Whitens μ (h j) (W j))
    (hp : ∀ i, Density μ (p i)) (hpm : ∀ i, Measurable (p i))
    (ha : ∀ i, ∀ y ∈ ys, scale d L * dist (g i) y < 1 →
      ∃ j, Aligned μ (p i) (h j) (W j) (dist (g i) y))
    (hbase : T.base = under μ (sampling h W L))
    (hcomp : ∀ i, T.p i = ratio (sampling h W L) (p i))
    (hK : T.K = region E)
    (hZ : T.Z = coordinatesOf E (fun j => ratio (sampling h W L) (h j)) (basis W L))
    (hR : T.R = R) (hsize : R = (J:ℝ) * ((d+(2*L-1)).choose (2*L-1)))
    (hP : Projector T.K P (η^2/(16*R^2))) (a b : Ξ → Fin n → Ω)
    (h₁ : MeasurePreserving a ν (Measure.pi fun _ => T.base))
    (h₂ : MeasurePreserving b ν (Measure.pi fun _ => under μ (mix w p)))
    (hz : ∀ t i, T.z t i = T.Z (a t i)) (hz' : ∀ t i, T.z' t i = T.Z (b t i)) :
    Sampled d L ν (under μ (mix w p)) T g w ys P η R := by
  obtain ⟨hbd,hb,hbpos⟩ := sampling_valid L hJ hh hm hpos hw
  let ρ := fun j => ratio (sampling h W L) (h j)
  have hρ (j) : Measurable (ρ j) := ratio_measurable hb (hm j)
  have hwρ (j) : Whitens T.base (ρ j) (W j) := by
    rw [hbase]
    exact ratio_whitens hb hbpos (hm j) (hw j)
  refine ⟨J,E,ρ,W,hK,hZ,hR,hsize,?_,?_,hρ,hwρ,?_,?_,?_,?_,hP,?_,?_,a,b,h₁,h₂,hz,hz'⟩
  · rw [hsize]
    exact normalized_sampling hbpos
  · intro j
    rw [hbase]
    exact ratio_density hb hbpos (hh j)
  · intro i
    rw [hbase,hcomp]
    exact ratio_density hb hbpos (hp i)
  · intro i
    rw [hcomp]
    exact ratio_measurable hb (hpm i)
  · intro i y hy hd
    obtain ⟨j,hj⟩ := ha i y hy hd
    rw [hbase,hcomp]
    exact ⟨j,hj.ratio hb hbpos (hpm i) (hm j) (hh j).nonnegative⟩
  · rw [hZ]
    exact measurable_score E hρ hwρ
  · rw [hbase]
    exact under_probability hbd
  · rw [hbase,show T.p = fun i => ratio (sampling h W L) (p i) from funext hcomp,mix_ratio]
    have hmw : Measurable (mix w p) :=
      Finset.measurable_sum _ fun i _ => measurable_const.mul (hpm i)
    exact (under_ratio hb hbpos hmw).symm

#print axioms GMM.Taylor.sampling_valid
#print axioms GMM.Taylor.assemble_sampled
end GMM.Taylor
end
end PartEnvelope

section PartGaussianInputs
noncomputable section
namespace GMM.Gaussian.Component
open GMM.Taylor GMM.Pipeline GMM.Blocks GMM.Fit MeasureTheory
open GMM.Optimize (H)
open GMM.Composition (mix)
variable {d k n r L J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

def mixtureLaw (g : Fin k → Component d) (w : Fin k → ℝ) :=
  under volume (mix w (fun i => (g i).density))

def envelopePDF (refs : Fin J → Component d) (L : ℕ) :=
  sampling (fun j => (refs j).density) (fun j => (refs j).whitening) L


theorem mixtureLaw_probability (g : Fin k → Component d) (w : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) : IsProbabilityMeasure (mixtureLaw g w) := by
  obtain ⟨hn,hi,hm⟩ := Composition.mix_density volume w (fun i => (g i).density) hw hs
    (fun i => (g i).isDensity.integrable) (fun i => (g i).isDensity.nonnegative)
    (fun i => (g i).isDensity.mass)
  exact under_probability (μ := volume) (b := mix w (fun i => (g i).density)) ⟨hi,hn,hm⟩

theorem envelope_valid (refs : Fin J → Component d) (L : ℕ) (hJ : 0 < J) :
    Density volume (envelopePDF refs L) ∧ Measurable (envelopePDF refs L) ∧
      ∀ x, 0 < envelopePDF refs L x :=
  sampling_valid (μ := volume) (h := fun j => (refs j).density)
    (W := fun j => (refs j).whitening) L hJ (fun j => (refs j).isDensity)
    (fun j => (refs j).measurable) (fun j => (refs j).strictly_positive)
    (fun j => (refs j).whitens)

omit [MeasurableSpace Ξ] in
/-- Recover a Lebesgue density and the same TV guarantee from the output
of the fit relative to the reference envelope. -/
theorem recover {T : Trial (V d) (Component d) Ξ k n n r}
    (refs : Fin J → Component d) (L : ℕ) (g : Fin k → Component d)
    (w : Fin k → ℝ) (hJ : 0 < J)
    (hbase : T.base = under volume (envelopePDF refs L))
    (hcomp : ∀ i, T.p i = ratio (envelopePDF refs L) (g i).density)
    {q : V d → ℝ} {ε : ℝ} (hq : Density T.base q) (ht : tv T.base (mix w T.p) q ≤ ε) :
    Density volume (fun x => envelopePDF refs L x * q x) ∧
    tv volume (mix w (fun i => (g i).density)) (fun x => envelopePDF refs L x * q x) ≤ ε := by
  obtain ⟨_,hm,hp⟩ := envelope_valid refs L hJ
  rw [hbase] at hq ht
  rw [funext hcomp,mix_ratio (envelopePDF refs L) w (fun i => (g i).density),
    tv_under hm hp] at ht
  exact ⟨from_ratio hm hp hq,ht⟩

#print axioms recover

/-- Concrete Gaussian specialization of the envelope construction.
One fixed whitening per reference works for every component. -/
theorem sampled {ν : Measure Ξ} {T : Trial (V d) (Component d) Ξ k n n r}
    {g : Fin k → Component d} {w : Fin k → ℝ} {ys : List (Component d)}
    {P : H r → H r} {η R : ℝ}
    (refs : Fin J → Component d) (hlist : ∀ y ∈ ys, ∃ j, refs j = y)
    (E : Fin r ≃ Coord J ((d+(2*L-1)).choose (2*L-1))) (hJ : 0 < J)
    (hbase : T.base = under volume (envelopePDF refs L))
    (hcomp : ∀ i, T.p i = ratio (envelopePDF refs L) (g i).density)
    (hK : T.K = region E)
    (hZ : T.Z = coordinatesOf E (fun j => ratio (envelopePDF refs L) (refs j).density)
      (basis (fun j => (refs j).whitening) L))
    (hR : T.R = R) (hsize : R = (J:ℝ) * ((d+(2*L-1)).choose (2*L-1)))
    (hP : Projector T.K P (η^2/(16*R^2)))
    (a b : Ξ → Fin n → V d)
    (h₁ : MeasurePreserving a ν (Measure.pi fun _ => T.base))
    (h₂ : MeasurePreserving b ν (Measure.pi fun _ => mixtureLaw g w))
    (hz : ∀ t i, T.z t i = T.Z (a t i)) (hz' : ∀ t i, T.z' t i = T.Z (b t i)) :
    Sampled d L ν (mixtureLaw g w) T g w ys P η R := by
  refine assemble_sampled (μ := volume) (h := fun j => (refs j).density)
    (W := fun j => (refs j).whitening) (p := fun i => (g i).density)
    E hJ (fun j => (refs j).isDensity) (fun j => (refs j).measurable)
    (fun j => (refs j).strictly_positive) (fun j => (refs j).whitens)
    (fun i => (g i).isDensity) (fun i => (g i).measurable) ?_
    hbase hcomp hK hZ hR hsize hP a b h₁ h₂ hz hz'
  intro i y hy _
  obtain ⟨j,rfl⟩ := hlist y hy
  exact ⟨j,(g i).aligned _⟩

#print axioms sampled
end GMM.Gaussian.Component
end
end PartGaussianInputs

section PartDensityLearner
noncomputable section
namespace GMM.Learner
open MeasureTheory Finset GMM.Fit GMM.Blocks GMM.Pipeline GMM.Dimension
open GMM.Gaussian GMM.Gaussian.Component GMM.Adaptive
open GMM.Taylor (basis ratio under)
open GMM.Optimize (H)
variable {d k B n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- A fixed feature dimension at every outcome, including empty lists. -/
def fill (l : List (Component d)) (i : Fin k) : Component d :=
  if hi : i.val < l.length then l[i.val] else ⟨1,0,by simp⟩

theorem fill_covers {l : List (Component d)} (hl : l.length ≤ k)
    {y : Component d} (hy : y ∈ l) : ∃ i : Fin k, fill l i = y := by
  obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp hy
  exact ⟨⟨j,hj.trans_le hl⟩,by simpa [fill,hj] using h⟩

def chosen (B : ℕ) (τ : ℝ) (lists : ℕ → List (Component d)) : Fin k → Component d :=
  fill (run k τ (precision B (10000*k)) lists)

abbrev size (d k : ℕ) := (d+(2*(10000*k)-1)).choose (2*(10000*k)-1)

theorem size_eq (d k : ℕ) : size d k = Dimension.features d k := by
  unfold size Dimension.features degree
  rw [show 2*(10000*k) = 20000*k by omega]

def enum (d k : ℕ) : Fin (coordinates d k) ≃ Coord k (size d k) :=
  (Fintype.equivFinOfCardEq (by rw [coord_card,size_eq]; rfl)).symm

def radius (d k : ℕ) : ℝ := k * (size d k:ℝ)

theorem radii (d : ℕ) (hk : 1 ≤ k) :
    1 ≤ radius d k ∧ radius d k ≤ coordinates d k ∧
      (coordinates d k : ℝ) ≤ (radius d k)^2 := by
  have h := FitCost.dimensions (d := d) hk le_rfl
  unfold radius
  rw [size_eq]
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2.1,by exact_mod_cast h.2.2.2⟩

/-- A mathematical projection oracle. No operation bound is inferred from
this existence result. -/
theorem has_projection (d : ℕ) (hk : 1 ≤ k) (η : ℝ) :
    ∃ P, Projector (region (enum d k)) P (η^2/(16*(radius d k)^2)) := by
  have hr : 0 < radius d k := zero_lt_one.trans_le (radii d hk).1
  exact projector_exists (region_convex _) (region_closed _) (region_nonempty _ hr)
    (by positivity)

/-- The estimator uses the nearest point. Uniqueness makes this a continuous
map, whereas an arbitrary approximately optimal selector could fail even
to be measurable. -/
theorem nearest_exists (d : ℕ) (hk : 1 ≤ k) (u : H (coordinates d k)) :
    ∃ q ∈ Optimize.feasible (region (enum d k)),
      ∀ v ∈ Optimize.feasible (region (enum d k)), ‖u-q‖ ≤ ‖u-v‖ := by
  have hr : 0 < radius d k := zero_lt_one.trans_le (radii d hk).1
  obtain ⟨v,hv⟩ := region_nonempty (enum d k) hr
  exact Optimize.project_exists (Optimize.feasible_convex (region_convex _)) (region_closed _)
    ⟨WithLp.toLp 2 v,hv⟩ u

def project (d : ℕ) (hk : 1 ≤ k) (_η : ℝ) (u : H (coordinates d k)) :=
  Classical.choose (nearest_exists d hk u)

theorem project_spec (d : ℕ) (hk : 1 ≤ k) (η : ℝ) :
    Projector (region (enum d k)) (project d hk η) (η^2/(16*(radius d k)^2)) := by
  intro u
  obtain ⟨hq,hm⟩ := Classical.choose_spec (nearest_exists d hk u)
  refine ⟨hq, project d hk η u,hq,hm,?_⟩
  rw [sub_self,norm_zero]
  positivity

def env (l : Fin k → Component d) := envelopePDF l (10000*k)

def featureMap (l : Fin k → Component d) :=
  coordinatesOf (enum d k) (fun j => ratio (env l) (l j).density)
    (basis (fun j => (l j).whitening) (10000*k))

/-- Given reference and target observations, the estimator only reads the
padded references and the two batches. -/
def fit (l : Fin k → Component d) (hk : 1 ≤ k) (η : ℝ) (a b : Fin n → V d) (x : V d) :=
  let R := radius d k
  let Z := featureMap l
  let A := estimate (coords_pos (d := d) hk) (project d hk η) η R
    (FitCost.scans R η) (FitCost.steps R η) (Z ∘ a) (Z ∘ b)
  env l x * score Z A x

/-- The target appears in the analysis fields of Trial. It is absent from fit. -/
def trial (g : Fin k → Component d) (B : ℕ) (τ : ℝ)
    (lists : ℕ → List (Component d)) (a b : Ξ → Fin n → V d) :
    Trial (V d) (Component d) Ξ k n n (coordinates d k) :=
  let l : Fin k → Component d := chosen B τ lists
  { base := under volume (env l)
    p := fun i => ratio (env l) (g i).density
    H := lists
    Z := featureMap l
    K := region (enum d k)
    z := fun t => featureMap l ∘ a t
    z' := fun t => featureMap l ∘ b t
    output := fun _ => 0
    R := radius d k }

theorem trial_sampled (g : Fin k → Component d) (w : Fin k → ℝ) (hk : 1 ≤ k)
    (B : ℕ) (τ η : ℝ) (lists : ℕ → List (Component d))
    {ν : Measure Ξ} {a b : Ξ → Fin n → V d}
    (ha : MeasurePreserving a ν (Measure.pi fun _ =>
      under volume (env (chosen (k := k) B τ lists))))
    (hb : MeasurePreserving b ν (Measure.pi fun _ => mixtureLaw g w)) :
    Taylor.Sampled d (10000*k) ν (mixtureLaw g w) (trial g B τ lists a b) g w
      (refs (trial g B τ lists a b) τ B) (project d hk η) η (radius d k) := by
  exact Component.sampled (chosen (k := k) B τ lists)
    (fun _ hy => fill_covers (length_run k τ (precision B (10000*k)) lists) hy)
    (enum d k) hk rfl (fun _ => rfl) rfl rfl rfl rfl
    (project_spec d hk η) a b ha hb (fun _ _ => rfl) (fun _ _ => rfl)

#print axioms GMM.Learner.trial_sampled
end GMM.Learner
end
end PartDensityLearner

section PartMainGaussian
noncomputable section
namespace GMM.Learner
open MeasureTheory Finset GMM.Fit GMM.Pipeline GMM.Dimension
open GMM.Gaussian GMM.Gaussian.Component GMM.Adaptive GMM.Schedule
open GMM.Taylor (under)
open GMM.Composition (mix)
variable {k d n B s D : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Conditional theorem for one fixed nonsingular Gaussian mixture.
The estimator is computed from the emitted lists and the two fitting
batches. The laws of the shared batches and the target fitting batch agree.
NodeTrials still requires the per-node event estimates and the deterministic
connection from good local runs to valid tree data. Work charges are explicit
premises, as is measurability of the ratio-model success event. -/
theorem gaussian_tree {W : Type*} [PseudoMetricSpace W]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (g : Fin k → Component d) (w : Fin k → ℝ)
    (U : Ω → ℕ → TreeEvent.Call W (Component d) k)
    (lists : Ω → ℕ → List (Component d))
    (a b : Ω → Ξ → Fin n → V d)
    (pilots : Ω → ℕ → ℕ) (op : Ω → ℕ → ℝ) (pairs fitWork : Ω → ℝ)
    {ε η τ : ℝ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hb : 20001*d*k ≤ B) (hD : D+2+1 ≤ B)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hη : η = ε/(12*coordinates d k)) (hτ : τ = η/(2*k))
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hb₀ : (10:ℝ)^12 ≤ B)
    (hn : n = FitCost.samples (10^11) (radius d k) η (coordinates d k))
    (hlist : ∀ ω, ∀ j < scales τ, lists ω j =
      TreeEvent.output (U ω j) d (precision B (10000*k) j) (threshold τ j))
    (hnodes : ∀ j < scales τ,
      TreeEvent.NodeTrials μ (mixtureLaw g w) (fun ω => U ω j) g w (precision B (10000*k) j)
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
    (hmeas : MeasurableSet (success (fun ω => trial g B τ (lists ω) (a ω) (b ω))
      w (coords_pos hk) (fun _ => project d hk η) η (radius d k) ε)) :
    (9/10 ≤ (μ.prod ν).real {p |
      let q := fit (chosen B τ (lists p.1)) hk η (a p.1 p.2) (b p.1 p.2)
      Density volume q ∧ tv volume (mix w (fun i => (g i).density)) q ≤ ε}) ∧
    ∀ ω, (run k τ (precision B (10000*k)) (lists ω)).length ≤ k ∧
      (∑ j ∈ range (scales τ), ((batch B τ k j : ℝ) + pilots ω j)) + 2 * (n:ℝ) ≤
        (B:ℝ)^(k*(s+400000+(D+2)+7003+80007)) * (1/ε)^2 ∧
      ((∑ j ∈ range (scales τ), op ω j) + pairs ω) + fitWork ω ≤
        (B:ℝ)^(k*(s+400000+(D+2)+7003+120010)) * (1/ε)^2 * Real.log (2/ε) := by
  let T := fun ω => trial g B τ (lists ω) (a ω) (b ω)
  have hlaw := mixtureLaw_probability g w hw hsum
  obtain ⟨hR,hRr,hrR⟩ := radii d hk
  obtain ⟨hp,hcost⟩ := sampled_tree (s := s) (D := D) μ ν (mixtureLaw g w) T g w U
    (fun _ => project d hk η) pilots op pairs fitWork hd hk hb hD (coords_pos hk)
    le_rfl hR hRr hrR he he' hη hτ hw hsum hb₀ hn hlist hnodes hcalls hpr ht₂
    (fun ω _ => trial_sampled g w hk B τ η (lists ω) (ha ω) (hb' ω)) hmeas
  refine ⟨hp.trans (measureReal_mono ?_),hcost⟩
  intro p hp'
  exact Component.recover (T := T p.1) (chosen (k := k) B τ (lists p.1))
    (10000*k) g w hk rfl (fun _ => rfl) hp'.1 hp'.2

#print axioms GMM.Learner.gaussian_tree
end GMM.Learner
end
end PartMainGaussian

