module
public import GMM
public import GMMHeat
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.Card
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

section PartHermiteBasis
noncomputable section
namespace GMM.Hermite
open Polynomial MeasureTheory ProbabilityTheory Finset GMM.Interpolation
local notation "Poly" => Polynomial ℝ
local notation "D" => (Polynomial.derivative (R := ℝ) : Poly → Poly)

/-- Monic probabilists' Hermite polynomials in inverse heat form. -/
def probPoly (n : ℕ) : Poly := W (-1) (X^n)

theorem recurrence (n : ℕ) : probPoly (n+1) = X*probPoly n - D (probPoly n) := by
  unfold probPoly
  rw [pow_succ',W_xmul,derivative_W]
  simp [sub_eq_add_neg]

private theorem dual_step (a p : Poly) :
    (W 1 ((X*a - D a) * p)).eval 0 = (W 1 (a * D p)).eval 0 := by
  rw [sub_mul,mul_assoc,W_sub,W_xmul,derivative_mul,W_add]
  simp only [eval_sub,eval_add,eval_mul,eval_X,eval_C]
  ring

/-- Gaussian integration by parts, iterated n times. -/
theorem duality (n : ℕ) (p : Poly) :
    (W 1 (probPoly n * p)).eval 0 = (D^[n] (W 1 p)).eval 0 := by
  induction n generalizing p with
  | zero => simp [probPoly]
  | succ n ih =>
    rw [recurrence,dual_step,ih,← derivative_W,Function.iterate_succ_apply]

theorem gaussian_pair (n m : ℕ) :
    (W 1 (probPoly n * probPoly m)).eval 0 = if n = m then (n.factorial : ℝ) else 0 := by
  rw [duality,probPoly,W_cancel,← coeff_zero_eq_eval_zero,coeff_iterate_derivative,
    zero_add,Nat.descFactorial_self,nsmul_eq_mul,coeff_X_pow]
  by_cases h : n = m <;> simp [h]

def basis1 (n : ℕ) (y : ℝ) := (probPoly n).eval y / Real.sqrt n.factorial

theorem basis1_orthonormal (n m : ℕ) :
    Integrable (fun y => basis1 n y * basis1 m y) (gaussianReal 0 1) ∧
    (∫ y, basis1 n y * basis1 m y ∂gaussianReal 0 1) = if n = m then 1 else 0 := by
  obtain ⟨hi,he⟩ := polynomial_gaussian (probPoly n * probPoly m) 0 1
  simp only [eval_mul,NNReal.coe_one] at hi he
  simp only [basis1,div_mul_div_comm]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div,he,gaussian_pair]
  split
  · subst m
    rw [Real.mul_self_sqrt (by positivity),div_self (by positivity)]
  · exact zero_div _

variable {d : ℕ}

def standard (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

def tensor (a : Fin d → ℕ) (y : Fin d → ℝ) := ∏ i, basis1 (a i) (y i)

theorem tensor_continuous (a : Fin d → ℕ) : Continuous (tensor a) := by
  unfold tensor basis1
  exact continuous_finsetProd _ fun i _ =>
    ((probPoly (a i)).continuous.comp (continuous_apply i)).div_const _

/-- Orthogonality and unit norms for all tensor Hermite features. -/
theorem tensor_orthonormal (a b : Fin d → ℕ) :
    Integrable (fun y => tensor a y * tensor b y) (standard d) ∧
    (∫ y, tensor a y * tensor b y ∂standard d) = if a = b then 1 else 0 := by
  let f := fun i x => basis1 (a i) x * basis1 (b i) x
  have h (i : Fin d) := basis1_orthonormal (a i) (b i)
  have e : (fun y => tensor a y * tensor b y) = fun y => ∏ i, f i (y i) := by
    funext y
    rw [tensor,tensor,← prod_mul_distrib]
  rw [e,standard]
  refine ⟨Integrable.fintype_prod (f := f) fun i => (h i).1,?_⟩
  rw [integral_fintype_prod_eq_prod f]
  by_cases hab : a = b
  · subst b
    simp [f,(basis1_orthonormal _ _).2]
  · rw [ite_eq_right hab]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hab
    exact prod_eq_zero (mem_univ i) ((h i).2.trans (ite_eq_right hi))

#print axioms GMM.Hermite.tensor_orthonormal

/-- Whitening a reference measure turns its coordinates into independent
standard normals. Its density can be relative to an arbitrary base. -/
def Whitens {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (h : Ω → ℝ)
    (τ : Ω → Fin d → ℝ) : Prop :=
  MeasurePreserving τ (μ.withDensity fun x => ENNReal.ofReal (h x)) (standard d)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {h : Ω → ℝ} {τ : Ω → Fin d → ℝ}

theorem Whitens.pair (hw : Whitens μ h τ) (hm : Measurable h) (hn : ∀ x, 0 ≤ h x)
    (a b : Fin d → ℕ) :
    Integrable (fun x => h x * tensor a (τ x) * tensor b (τ x)) μ ∧
      (∫ x, h x * tensor a (τ x) * tensor b (τ x) ∂μ) = if a = b then 1 else 0 := by
  unfold Whitens at hw
  obtain ⟨hi,he⟩ := tensor_orthonormal a b
  have hmi := hm.ennreal_ofReal
  have hfin : ∀ᵐ x ∂μ, ENNReal.ofReal (h x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hi' := (integrable_withDensity_iff_integrable_smul' hmi hfin).mp
    ((hw.integrable_comp hi.aestronglyMeasurable).mpr hi)
  rw [← hw.map_eq] at he hi
  rw [integral_map hw.measurable.aemeasurable hi.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hmi hfin] at he
  simpa only [Function.comp_apply,ENNReal.toReal_ofReal (hn _),smul_eq_mul,mul_assoc]
    using And.intro hi' he

open GMM.Blocks GMM.Pipeline
variable {J m k r n : ℕ} {Y Ξ : Type*}

def features (a : Fin m → Fin d → ℕ) (w : Fin J → Ω → Fin d → ℝ)
    (j : Fin J) (x : Ω) : Vec m := fun i => tensor (a i) (w j x)

/-- The PSD feature system obtained from any distinct list of Hermite
multi-indices, in the whitened coordinates of each reference. -/
theorem system (T : Trial Ω Y Ξ k n n r) (e : Fin r ≃ Coord J m)
    (ρ : Fin J → Ω → ℝ) (a : Fin m → Fin d → ℕ) (w : Fin J → Ω → Fin d → ℝ)
    (ha : Function.Injective a)
    (hw : ∀ j, Whitens T.base (ρ j) (w j)) (hm : ∀ j, Measurable (ρ j))
    (hn : ∀ j x, 0 ≤ ρ j x) (hK : T.K = region e)
    (hZ : T.Z = coordinatesOf e ρ (features a w)) (hR : T.R = (J:ℝ) * m)
    (hE : ∀ x, envelope (fun j => ρ j x) (fun j => features a w j x) ((J:ℝ) * m) = 1) :
    System T e ρ (features a w) ((J:ℝ) * m) := by
  refine ⟨hK,hZ,hR,rfl,hn,?_,?_,hE⟩
  · intro j i l
    exact ((hw j).pair (hm j) (hn j) (a i) (a l)).1
  · intro j i l
    simpa only [features,ha.eq_iff] using ((hw j).pair (hm j) (hn j) (a i) (a l)).2

#print axioms GMM.Hermite.system
end GMM.Hermite
end
end PartHermiteBasis

section PartLogRatio
noncomputable section
namespace GMM.Taylor
open Finset GMM.Geometry

/-- In common principal coordinates, y is standardized under the reference,
z under the component. This is log of the square root of the density ratio. -/
def logRoot {d : ℕ} (e y z : Fin d → ℝ) : ℝ :=
  ∑ i, ((y i)^2 - (z i)^2 - Real.log (e i)) / 4

private theorem axis {m e y z w u : ℝ}
    (hu : 0 ≤ u) (hs : 9*u ≤ 1) (hm : |m| ≤ 9*u) (he : |e-1| ≤ 9*u)
    (hlo : 1/2 ≤ e) (hy : y = m + Real.sqrt e * z) (hw : w = y ∨ w = z) :
    |(y^2 - z^2 - Real.log e)/4| ≤ 50*u * (1+w^2) := by
  have he0 : 0 < e := by linarith
  have hl : |Real.log e| ≤ 18*u := by
    rw [abs_le]
    constructor
    · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos he0)
      have h : e⁻¹ ≤ 1 + 18*u := by
        rw [inv_le_iff_one_le_mul₀ he0]
        nlinarith [(abs_le.mp he).1]
      linarith
    · linarith [Real.log_le_sub_one_of_pos he0,(abs_le.mp he).2]
  have hsqrt := Real.sq_sqrt he0.le
  have hs0 := Real.sqrt_nonneg e
  have hs1 : 1/2 ≤ Real.sqrt e := by nlinarith
  have hs2 : |Real.sqrt e-1| ≤ 9*u := by
    calc
      _ ≤ |Real.sqrt e - 1| * |Real.sqrt e + 1| :=
        le_mul_of_one_le_right (abs_nonneg _) (by linarith [le_abs_self (Real.sqrt e+1)])
      _ = |e-1| := by rw [← abs_mul,show (Real.sqrt e-1)*(Real.sqrt e+1) = e-1 by nlinarith]
      _ ≤ _ := he
  have hd : |y-z| ≤ 18*u*(1+|w|) := by
    rcases hw with rfl|rfl
    · have h : Real.sqrt e * |w-z| ≤ 9*u * (1+|w|) := by
        rw [← abs_of_nonneg hs0, ← abs_mul,
            show Real.sqrt e * (w-z) = (Real.sqrt e-1)*w+m by linarith]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        linarith [mul_le_mul_of_nonneg_right hs2 (abs_nonneg w)]
      nlinarith [mul_le_mul_of_nonneg_right hs1 (abs_nonneg (w-z))]
    · rw [show y-w = m+(Real.sqrt e-1)*w by linarith]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      nlinarith [mul_le_mul_of_nonneg_right hs2 (abs_nonneg w),abs_nonneg w]
  have hadd : |y+z| ≤ 4*(1+|w|) := by
    have hd' : |y-z| ≤ 2*(1+|w|) := hd.trans (by
      apply mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    rw [abs_le] at hd' ⊢
    rcases hw with rfl|rfl <;> constructor <;> linarith [le_abs_self w,neg_le_abs w]
  have hdiff : |y^2-z^2| ≤ 144*u*(1+w^2) := by
    rw [sq_sub_sq,abs_mul,mul_comm]
    refine (mul_le_mul hd hadd (abs_nonneg _) (by positivity)).trans ?_
    have h : (1+|w|)^2 ≤ 2*(1+w^2) := by nlinarith [sq_nonneg (1-|w|),sq_abs w]
    linarith [mul_le_mul_of_nonneg_left h hu]
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr
  nlinarith [abs_sub (y^2-z^2) (Real.log e),mul_nonneg hu (sq_nonneg w)]

private theorem coordinate {d : ℕ} (a : Fin d → ℝ) (i : Fin d) :
    |a i| ≤ Real.sqrt (∑ j, (a j)^2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (f := fun j => (a j)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i))

theorem logRoot_bound {d : ℕ} (m e y z w : Fin d → ℝ) (he : ∀ i, 0 < e i)
    (hs : 9*spectralH m e ≤ 1)
    (hy : ∀ i, y i = m i + Real.sqrt (e i)*z i) (hw : w = y ∨ w = z) :
    |logRoot e y z| ≤ 50*spectralH m e * ∑ i, (1+(w i)^2) := by
  obtain ⟨lo,_,b⟩ := spectral_geometry m e he (Or.inl (by linarith))
  have h0 : 0 ≤ spectralH m e := Real.sqrt_nonneg _
  have h1 : 0 ≤ meanError m := Real.sqrt_nonneg _
  have h2 : 0 ≤ covarianceError e := Real.sqrt_nonneg _
  unfold logRoot
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have hm : |m i| ≤ meanError m := coordinate m i
  have hc : |e i-1| ≤ covarianceError e := coordinate (fun i => e i-1) i
  exact axis h0 hs (by linarith) (by linarith) (lo i).1 (hy i)
    (hw.imp (fun h => congrFun h i) (fun h => congrFun h i))

#print axioms GMM.Taylor.logRoot_bound
end GMM.Taylor
end
end PartLogRatio

section PartTaylorMoments
noncomputable section
namespace GMM.Taylor
open Polynomial GMM.Interpolation GMM.Geometry GMM.Hermite
open Finset MeasureTheory ProbabilityTheory
variable {d : ℕ}

private theorem heat_even (n : ℕ) :
    (W 1 (X^(2*n))).eval 0 ≤ (2*(n:ℝ))^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega,pow_succ',W_xmul,derivative_X_pow_succ,
        W_cmul,eval_add,eval_mul,eval_X,zero_mul,zero_add,eval_mul,eval_C,one_mul,eval_mul,eval_C]
    push_cast
    rw [pow_succ']
    exact mul_le_mul (by linarith) (ih.trans (pow_le_pow_left₀ (by positivity)
      (by linarith) _)) (by
        obtain ⟨_,hh⟩ := polynomial_gaussian (X^(2*n)) 0 1
        simp only [NNReal.coe_one,eval_pow,eval_X] at hh
        rw [← hh]
        apply integral_nonneg
        intro x
        change 0 ≤ x^(2*n)
        rw [Nat.mul_comm 2 n,pow_mul]
        exact sq_nonneg _) (by positivity)

theorem standard_even (i : Fin d) (n : ℕ) :
    Integrable (fun x => (x i)^(2*n)) (standard d) ∧
    (∫ x, (x i)^(2*n) ∂standard d) ≤ (2*(n:ℝ))^n := by
  obtain ⟨hi,hh⟩ := polynomial_gaussian (X^(2*n)) 0 1
  simp only [NNReal.coe_one,eval_pow,eval_X] at hi hh
  have hm := measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i
  refine ⟨(hm.integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
  have he := hh.le.trans (heat_even n)
  rw [← hm.map_eq] at hi he
  rw [integral_map hm.measurable.aemeasurable hi.aestronglyMeasurable] at he
  exact he

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {p : Ω → ℝ} {w : Ω → Fin d → ℝ}

/-- The change of measure transfers each even moment to a Gaussian moment. -/
theorem axis_moment (hw : Whitens μ p w) (hm : Measurable p) (hn : ∀ x, 0 ≤ p x)
    (i : Fin d) (n : ℕ) :
    Integrable (fun x => p x * (w x i)^(2*n)) μ ∧
    (∫ x, p x * (w x i)^(2*n) ∂μ) ≤ (2*(n:ℝ))^n := by
  unfold Whitens at hw
  obtain ⟨hi,he⟩ := standard_even i n
  have hmi := hm.ennreal_ofReal
  have hfin : ∀ᵐ x ∂μ, ENNReal.ofReal (p x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hi' := (integrable_withDensity_iff_integrable_smul' hmi hfin).mp
    ((hw.integrable_comp hi.aestronglyMeasurable).mpr hi)
  rw [← hw.map_eq] at he hi
  rw [integral_map hw.measurable.aemeasurable hi.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hmi hfin] at he
  simpa only [Function.comp_apply,ENNReal.toReal_ofReal (hn _),smul_eq_mul] using And.intro hi' he

def majorant (n : ℕ) (y : Fin d → ℝ) := 1 + ∑ i, (y i)^(2*n)

theorem majorant_bound (y : Fin d → ℝ) (n : ℕ) (hd : 1 ≤ d) :
    (∑ i, (1+(y i)^2))^n ≤ (2*(d:ℝ))^n * majorant n y := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => (y j)^2) univ_nonempty
  have h : (∑ j, (1+(y j)^2)) ≤ 2*(d:ℝ)*max 1 ((y i)^2) := by
    calc
      _ ≤ ∑ _ : Fin d, 2*max 1 ((y i)^2) := by
        apply sum_le_sum
        intro j hj
        linarith [hi j hj,le_max_left (1:ℝ) ((y i)^2),le_max_right (1:ℝ) ((y i)^2)]
      _ = _ := by simp; ring
  refine (pow_le_pow_left₀ (by positivity) h n).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hnn (j : Fin d) : 0 ≤ (y j)^(2*n) := by rw [Nat.mul_comm 2 n,pow_mul]; exact sq_nonneg _
  have hsi := single_le_sum (f := fun j => (y j)^(2*n)) (fun j _ => hnn j) (mem_univ i)
  unfold majorant
  rcases le_total 1 ((y i)^2) with hle|hle
  · rw [max_eq_right hle,← pow_mul]; linarith
  · rw [max_eq_left hle,one_pow]; linarith [hnn i]

theorem majorant_moment (hw : Whitens μ p w) (hm : Measurable p)
    (hp : Pipeline.Density μ p) (n : ℕ) (hn : 1 ≤ n) :
    Integrable (fun x => p x * majorant n (w x)) μ ∧
    (∫ x, p x * majorant n (w x) ∂μ) ≤ (((d:ℝ)+1)* (2*n))^n := by
  have h := fun i => axis_moment hw hm hp.nonnegative i n
  simp only [majorant,mul_add,mul_one,mul_sum]
  have hi := integrable_finsetSum univ (fun i _ => (h i).1)
  refine ⟨hp.integrable.add hi,?_⟩
  rw [integral_add hp.integrable hi,hp.mass,integral_finsetSum _ (fun i _ => (h i).1),mul_pow]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 1 ≤ (2*(n:ℝ))^n := one_le_pow₀ (by linarith)
  calc
    _ ≤ 1 + ∑ _ : Fin d, (2*(n:ℝ))^n :=
      add_le_add_right (sum_le_sum (fun i _ => (h i).2)) _
    _ ≤ ((d:ℝ)+1) * (2*(n:ℝ))^n := by simp; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀ (by simp) (by omega)) (by positivity)

#print axioms GMM.Taylor.majorant_moment
end GMM.Taylor
end
end PartTaylorMoments

section PartExpApprox
noncomputable section
namespace GMM.Taylor
open Finset Real

/-- Terms of degrees strictly less than n. -/
def partialExp (n : ℕ) (x : ℝ) := ∑ i ∈ range n, x^i / (i.factorial : ℝ)

theorem slope_exp (n : ℕ) (x : ℝ) :
    HasDerivAt (partialExp (n+1)) (partialExp n x) x := by
  induction n with
  | zero =>
    rw [show partialExp (0+1) = (fun _ : ℝ => (1:ℝ)) by ext; simp [partialExp]]
    simpa [partialExp] using (hasDerivAt_const x (1:ℝ))
  | succ n ih =>
    have hstep (m : ℕ) : partialExp (m+1) =
        fun y => partialExp m y + y^m / (m.factorial : ℝ) := by
      ext y
      rw [partialExp,partialExp,sum_range_succ]
    rw [hstep (n+1),congrFun (hstep n) x]
    have hd : HasDerivAt (fun y : ℝ => y^(n+1) / ((n+1).factorial:ℝ))
        (x^n / (n.factorial:ℝ)) x := by
      convert (hasDerivAt_pow (n+1) x).div_const (((n+1).factorial):ℝ) using 1
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      field_simp
    exact ih.add hd

private theorem remainder_step (n : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Set.Ioo a b, |(exp b - partialExp (n+1) b) - (exp a - partialExp (n+1) a)| =
      |exp c - partialExp n c| * (b-a) := by
  have hd (x : ℝ) := (Real.hasDerivAt_exp x).sub (slope_exp n x)
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun x => exp x - partialExp (n+1) x)
    (fun x => exp x - partialExp n x) hab
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  refine ⟨c,hc,?_⟩
  rw [he,abs_div,abs_of_pos (sub_pos.mpr hab),div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]

private theorem at_zero (n : ℕ) : partialExp (n+1) 0 = 1 := by
  rw [partialExp,sum_range_succ']
  simp

/-- The bound uses the right endpoint of the interval to control the
exponential. This keeps the Gaussian weights on the original two laws. -/
theorem remainder (n : ℕ) (x : ℝ) :
    |exp x - partialExp n x| ≤ |x|^n * max 1 (exp x) := by
  induction n generalizing x with
  | zero =>
    simp [partialExp,abs_of_pos (exp_pos x)]
  | succ n ih =>
    rcases lt_trichotomy 0 x with h|h|h
    · obtain ⟨c,hc,he⟩ := remainder_step n h
      rw [exp_zero,at_zero,sub_self,sub_zero,sub_zero] at he
      rw [he, pow_succ, mul_right_comm (|x|^n) |x|,abs_of_pos h]
      refine mul_le_mul_of_nonneg_right ((ih c).trans ?_) h.le
      rw [abs_of_pos hc.1]
      exact mul_le_mul (pow_le_pow_left₀ hc.1.le hc.2.le n)
        (max_le_max le_rfl (exp_le_exp.mpr hc.2.le)) (le_max_of_le_left zero_le_one) (by positivity)
    · subst x
      simp [at_zero]
    · obtain ⟨c,hc,he⟩ := remainder_step n h
      rw [exp_zero,at_zero,sub_self,zero_sub,abs_neg,zero_sub] at he
      rw [he,pow_succ,mul_right_comm (|x|^n) |x|,abs_of_neg h]
      refine mul_le_mul_of_nonneg_right ((ih c).trans ?_) (by linarith)
      rw [abs_of_neg hc.2,max_eq_left (exp_le_one_iff.mpr hc.2.le), max_eq_left (exp_le_one_iff.mpr h.le)]
      simpa using pow_le_pow_left₀ (neg_nonneg.mpr hc.2.le) (neg_le_neg hc.1.le) n

theorem weighted (n : ℕ) (x y : ℝ) :
    (y*exp x - y*partialExp n x)^2 ≤ (y^2 + (y*exp x)^2) * |x|^(2*n) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (remainder n x) 2
  rw [sq_abs,mul_pow] at h
  have hu : max 1 (exp x)^2 ≤ 1 + (exp x)^2 := by
    rcases le_total 1 (exp x) with hh|hh
    · rw [max_eq_right hh]; linarith
    · rw [max_eq_left hh]; nlinarith
  rw [← mul_sub,mul_pow]
  calc
    _ ≤ y^2 * ((|x|^n)^2 * (1 + (exp x)^2)) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))) (sq_nonneg _)
    _ = _ := by rw [Nat.mul_comm 2 n,pow_mul]; ring

#print axioms GMM.Taylor.weighted
end GMM.Taylor
end
end PartExpApprox

section PartTaylorError
noncomputable section
namespace GMM.Taylor
open GMM.Geometry GMM.Hermite GMM.Pipeline MeasureTheory Finset
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {d : ℕ} {p h : Ω → ℝ} {Y Z : Ω → Fin d → ℝ} {m e : Fin d → ℝ}

/-- The log ratio is quadratic in the standardized observation. This moment
bound is available for the coordinate system of either density. -/
theorem log_moment (hd : 1 ≤ d) (hh : Density μ h) (hm : Measurable h)
    {W : Ω → Fin d → ℝ} (hw : Whitens μ h W) (hw' : W = Y ∨ W = Z)
    (he : ∀ i, 0 < e i) (hs : 9*spectralH m e ≤ 1)
    (hy : ∀ x i, Y x i = m i + Real.sqrt (e i)*Z x i)
    (hr : Measurable (fun x => logRoot e (Y x) (Z x)))
    (n : ℕ) (hn : 1 ≤ n) :
    Integrable (fun x => h x * |logRoot e (Y x) (Z x)|^n) μ ∧
    (∫ x, h x * |logRoot e (Y x) (Z x)|^n ∂μ) ≤
      (200*d*((d:ℝ)+1)*n*spectralH m e)^n := by
  have hu : 0 ≤ spectralH m e := Real.sqrt_nonneg _
  obtain ⟨hi,hb⟩ := majorant_moment hw hm hh n hn
  let K := (50*spectralH m e)^n * (2*(d:ℝ))^n
  have hk : 0 ≤ K := by unfold K; positivity
  have hle (x : Ω) : h x * |logRoot e (Y x) (Z x)|^n ≤ K * (h x * majorant n (W x)) := by
    have hlog := logRoot_bound m e (Y x) (Z x) (W x) he hs (hy x)
      (hw'.imp (fun h => congrFun h x) (fun h => congrFun h x))
    rw [mul_left_comm K]
    apply mul_le_mul_of_nonneg_left _ (hh.nonnegative x)
    refine (pow_le_pow_left₀ (abs_nonneg _) hlog n).trans ?_
    unfold K
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (majorant_bound _ n hd) (by positivity)
  have hint := hi.const_mul K
  have ht : Integrable (fun x => h x * |logRoot e (Y x) (Z x)|^n) μ := by
    apply hint.mono' (hm.mul ((continuous_abs.measurable.comp hr).pow_const n)).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun x => ?_
    change ‖h x * |logRoot e (Y x) (Z x)|^n‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hh.nonnegative x) (pow_nonneg (abs_nonneg _) n))]
    exact hle x
  refine ⟨ht,(integral_mono ht hint hle).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hb hk).trans ?_
  unfold K
  rw [← mul_pow,← mul_pow]
  exact le_of_eq (congrArg (fun t : ℝ => t^n) (by ring))

def rootModel (h : Ω → ℝ) (r : Ω → ℝ) (x : Ω) := Real.sqrt (h x) * Real.exp (r x)
def approximant (h : Ω → ℝ) (r : Ω → ℝ) (L : ℕ) (x : Ω) :=
  Real.sqrt (h x) * partialExp L (r x)

theorem partialExp_continuous (n : ℕ) : Continuous (partialExp n) := by
  unfold partialExp
  exact continuous_finsetSum _ (fun i _ => (continuous_id.pow i).div_const _)

theorem l2_error (hd : 1 ≤ d) (hh : Density μ h) (hp : Density μ p)
    (hhm : Measurable h) (hpm : Measurable p)
    (hw : Whitens μ h Y) (hz : Whitens μ p Z)
    (he : ∀ i, 0 < e i) (hs : 9*spectralH m e ≤ 1)
    (hy : ∀ x i, Y x i = m i + Real.sqrt (e i)*Z x i)
    {r : Ω → ℝ} (hr : ∀ x, r x = logRoot e (Y x) (Z x))
    (hrat : p = fun x => (rootModel h r x)^2)
    {L : ℕ} (hL : 1 ≤ L) {C : ℝ} (hc : 3200*d*((d:ℝ)+1)*L ≤ C) :
    Integrable (fun x => (rootModel h r x - approximant h r L x)^2) μ ∧
    (∫ x, (rootModel h r x - approximant h r L x)^2 ∂μ) ≤
      ((C*spectralH m e)^L / 4)^2 := by
  have hYm := (show Measurable Y from hw.measurable)
  have hZm := (show Measurable Z from hz.measurable)
  have hrm : Measurable (fun x => logRoot e (Y x) (Z x)) := by
    unfold logRoot
    exact Finset.measurable_fun_sum _ (fun i _ =>
      ((((measurable_pi_apply i).comp hYm).pow_const 2).sub
        (((measurable_pi_apply i).comp hZm).pow_const 2) |>.sub measurable_const).div_const _)
  have hr' : Measurable r := by rw [funext hr]; exact hrm
  have hu : 0 ≤ spectralH m e := Real.sqrt_nonneg _
  obtain ⟨hi,hb⟩ := log_moment hd hh hhm hw (Or.inl rfl) he hs hy hrm (2*L) (by omega)
  obtain ⟨hj,hb'⟩ := log_moment hd hp hpm hz (Or.inr rfl) he hs hy hrm (2*L) (by omega)
  have hle (x : Ω) : (rootModel h r x - approximant h r L x)^2 ≤
      h x * |logRoot e (Y x) (Z x)|^(2*L) + p x * |logRoot e (Y x) (Z x)|^(2*L) := by
    rw [← add_mul,← hr x,congrFun hrat x]
    simpa only [Real.sq_sqrt (hh.nonnegative x),rootModel,approximant]
      using weighted L (r x) (Real.sqrt (h x))
  have ht : Integrable (fun x => (rootModel h r x - approximant h r L x)^2) μ := by
    have hm : Measurable (fun x => (rootModel h r x - approximant h r L x)^2) :=
      ((hhm.sqrt.mul hr'.exp).sub
        (hhm.sqrt.mul ((partialExp_continuous L).measurable.comp hr'))).pow_const 2
    apply (hi.add hj).mono' hm.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hle x
  refine ⟨ht,(integral_mono ht (hi.add hj) hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi hj]
  refine (add_le_add hb hb').trans ?_
  let a := 200*d*((d:ℝ)+1)*((2*L:ℕ):ℝ)*spectralH m e
  have ha : 0 ≤ a := by unfold a; positivity
  have hm : 8*a ≤ C*spectralH m e := by
    unfold a
    push_cast
    linarith [mul_le_mul_of_nonneg_right hc hu]
  have hpw : 8*a^L ≤ (C*spectralH m e)^L := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 8) (by omega : L ≠ 0)) (pow_nonneg ha L)) ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hm L
  change a^(2*L) + a^(2*L) ≤ _
  rw [Nat.mul_comm 2 L,pow_mul]
  nlinarith [pow_le_pow_left₀ (by positivity) hpw 2, sq_nonneg (a^L)]

#print axioms GMM.Taylor.l2_error
end GMM.Taylor
end
end PartTaylorError

section PartHermiteIndex
noncomputable section
namespace GMM.Hermite
open Finset MeasureTheory GMM.Blocks GMM.Pipeline

/-- Padding a multi-index by its unused degree. -/
def dropSlack (d n : ℕ) :
    {a : Fin (d+1) → ℕ // ∑ i, a i = n} ≃ {a : Fin d → ℕ // ∑ i, a i ≤ n} where
  toFun a := ⟨fun i => a.1 i.succ, by
    have h := a.2
    rw [Fin.sum_univ_succ] at h
    exact (Nat.le_add_left _ _).trans h.le⟩
  invFun b := ⟨(Fin.cons (n - ∑ i, b.1 i) b.1 : Fin (d+1) → ℕ), by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    exact Nat.sub_add_cancel b.2⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      have h := a.2
      rw [Fin.sum_univ_succ] at h
      omega
    | succ i => simp
  right_inv b := by
    apply Subtype.ext
    funext i
    simp


/-- Exact indexing of all total degrees up to n by the binomially many
coordinates used by the PSD family. -/
def enumerate (d n : ℕ) :
    Fin ((d+n).choose n) ≃ {a : Fin d → ℕ // ∑ i, a i ≤ n} := by
  have hc : Fintype.card (Sym (Fin (d+1)) n) = (d+n).choose n := by
    rw [Sym.card_sym_eq_choose,Fintype.card_fin,show d+1+n-1 = d+n by omega]
  exact (Fintype.equivFinOfCardEq hc).symm.trans
    ((Sym.equivNatSumOfFintype (Fin (d+1)) n).trans (dropSlack d n))

def index (d n : ℕ) (i : Fin ((d+n).choose n)) : Fin d → ℕ := (enumerate d n i).1

theorem index_injective (d n : ℕ) : Function.Injective (index d n) :=
  fun _ _ h => (enumerate d n).injective (Subtype.ext h)

theorem index_range (d n : ℕ) :
    Set.range (index d n) = {a | ∑ i, a i ≤ n} := by
  ext a
  constructor
  · rintro ⟨i,rfl⟩
    exact (enumerate d n i).2
  · intro ha
    refine ⟨(enumerate d n).symm ⟨a,ha⟩,?_⟩
    simp [index]

theorem index_constant (d n : ℕ) :
    ∃ i, ∀ y : Fin d → ℝ, tensor (index d n i) y = 1 := by
  have h : (fun _ => 0) ∈ Set.range (index d n) := by
    rw [index_range]
    simp
  obtain ⟨i,hi⟩ := h
  exact ⟨i,fun y => by simp [hi,tensor,basis1,probPoly]⟩

#print axioms GMM.Hermite.index_range
#print axioms GMM.Hermite.index_constant
end GMM.Hermite
end
end PartHermiteIndex

section PartHermiteExpand
noncomputable section
namespace GMM.Hermite
open Polynomial Finset MeasureTheory GMM.Blocks GMM.Interpolation GMM.Taylor

variable {d k n : ℕ}

def vector (n : ℕ) (y : (Fin d → ℝ)) : Vec ((d+n).choose n) := fun i => tensor (index d n i) y

/-- Parseval's identity for finite Hermite expansions in whitened coordinates. -/
theorem Whitens.parseval {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : Ω → ℝ} {τ : Ω → (Fin d → ℝ)} (hw : Whitens μ h τ) (hm : Measurable h)
    (hn : ∀ x, 0 ≤ h x) (n : ℕ) (q : Vec ((d+n).choose n)) :
    Integrable (fun x => h x * (dot q (vector n (τ x)))^2) μ ∧
    (∑ i, (q i)^2) = (∫ x, h x * (dot q (vector n (τ x)))^2 ∂μ) := by
  let P := fun i j x => h x * vector n (τ x) i * vector n (τ x) j
  have orth (i j) : Integrable (P i j) μ ∧
      (∫ x, P i j x ∂μ) = if i = j then 1 else 0 := by
    simpa only [P,vector,(index_injective d n).eq_iff] using
      hw.pair hm hn (index d n i) (index d n j)
  let F := fun i j x => q i * q j * P i j x
  have hi (i j) : Integrable (F i j) μ := (orth i j).1.const_mul _
  have hs (i) : Integrable (fun x => ∑ j, F i j x) μ :=
    integrable_finsetSum _ fun j _ => hi i j
  have he : (fun x => h x * (dot q (vector n (τ x)))^2) = fun x => ∑ i, ∑ j, F i j x := by
    funext x
    simp only [dot,sq,sum_mul,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold F P
    ring
  rw [he]
  refine ⟨integrable_finsetSum _ fun i _ => hs i,?_⟩
  rw [integral_finsetSum _ fun i _ => hs i]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => hi i j]
  simp [F,integral_const_mul,(orth _ _).2,sq]

#print axioms GMM.Hermite.Whitens.parseval

def monicProduct (a : Fin d → ℕ) (x : (Fin d → ℝ)) := ∏ i, (probPoly (a i)).eval (x i)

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

private theorem Raises.power (hf : Raises k f) (m : ℕ) :
    Raises (k*m) (fun x => f x ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using (Raises.const (d := d) (k := k*0) 1)
  | succ m ih =>
    simp only [Nat.mul_succ,pow_succ]
    exact ih.times hf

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

private theorem Raises.taylor (hf : Raises 2 f) (L : ℕ) :
    Expanded (2*L-1) (fun x => partialExp L (f x)) := by
  apply Raises.expanded
  apply Raises.sum (range L) (fun j x => (f x)^j / (j.factorial:ℝ))
  intro j hj n a ha
  have := mem_range.mp hj
  exact (((hf.power j).divided (j.factorial:ℝ)) ha).weaken (by omega)

private theorem logRoot_raises (m e : (Fin d → ℝ)) (A : (Fin d → ℝ) → (Fin d → ℝ))
    (hA : ∀ i, Raises 1 (fun x => A x i)) :
    Raises 2 (fun y => logRoot e (A y) (fun i => (A y i - m i) / Real.sqrt (e i))) := by
  unfold logRoot
  apply Raises.sum univ (fun i y =>
    ((A y i)^2 - ((A y i - m i) / Real.sqrt (e i))^2 - Real.log (e i))/4)
  intro i _
  have h₁ := hA i
  have h₂ := (h₁.minus (Raises.const (m i))).divided (Real.sqrt (e i))
  exact (((h₁.power 2).minus (h₂.power 2)).minus (Raises.const _)).divided _

/-- Taylor approximation in a linearly transformed reference frame. -/
theorem represent_linear (A : Fin d → Fin d → ℝ) (m e : (Fin d → ℝ)) (L : ℕ) :
    ∃ q : Vec ((d+(2*L-1)).choose (2*L-1)), ∀ y,
      dot q (vector (2*L-1) y) = partialExp L (logRoot e
        (fun i => ∑ j, A i j * y j)
        (fun i => ((∑ j, A i j * y j) - m i) / Real.sqrt (e i))) := by
  have hA (i : Fin d) : Raises 1 (fun y : (Fin d → ℝ) => ∑ j, A i j * y j) :=
    Raises.sum univ (fun j y => A i j * y j)
      (fun j _ => (Raises.linear j).scaled _)
  exact ((logRoot_raises m e (fun y i => ∑ j, A i j * y j) hA).taylor L).coeffs

/-- Every finite Taylor approximant of the Gaussian square-root ratio
has a coefficient vector in the announced degree cutoff. -/
theorem represent (m e : (Fin d → ℝ)) (L : ℕ) :
    ∃ q : Vec ((d+(2*L-1)).choose (2*L-1)), ∀ y,
      dot q (vector (2*L-1) y) =
        partialExp L (logRoot e y (fun i => (y i - m i) / Real.sqrt (e i))) :=
  ((logRoot_raises m e id Raises.linear).taylor L).coeffs

#print axioms GMM.Hermite.represent
#print axioms GMM.Hermite.represent_linear
end GMM.Hermite
end
end PartHermiteExpand

section PartTaylorPSD
noncomputable section
namespace GMM.Taylor
open GMM.Geometry GMM.Hermite GMM.Pipeline GMM.Blocks MeasureTheory Finset
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {d L J r : ℕ} {p : Ω → ℝ} {h : Fin J → Ω → ℝ} {u C : ℝ}
  {W : Fin J → Ω → Fin d → ℝ}

def basis (W : Fin J → Ω → Fin d → ℝ) (L : ℕ) :=
  fun j x => vector (2*L-1) (W j x)

/-- Parameters in rotated reference coordinates. The rotation can depend on
the component. The Hermite feature map used for fitting is fixed. -/
def Aligned (μ : Measure Ω) (p h : Ω → ℝ) (w : Ω → Fin d → ℝ) (u : ℝ) : Prop :=
  ∃ (m e : Fin d → ℝ) (A : Fin d → Fin d → ℝ) (Y Z : Ω → Fin d → ℝ),
    (∀ i, 0 < e i) ∧ u = spectralH m e ∧ Whitens μ h Y ∧ Whitens μ p Z ∧
    (∀ x i, Y x i = ∑ j, A i j * w x j) ∧
    (∀ x i, Y x i = m i + Real.sqrt (e i)*Z x i) ∧
    p = fun x => (rootModel h (fun t => logRoot e (Y t) (Z t)) x)^2

theorem Aligned.exact {g : Ω → ℝ} {w : Ω → Fin d → ℝ} (ha : Aligned μ p g w 0)
    (hg : ∀ x, 0 ≤ g x) : p = g := by
  obtain ⟨m,e,A,Y,Z,he,hu,_,_,_,hy,hr⟩ := ha
  funext x
  have hb := logRoot_bound m e (Y x) (Z x) (Y x) he (by linarith) (hy x) (Or.inl rfl)
  rw [← hu,mul_zero,zero_mul] at hb
  rw [congrFun hr x,rootModel,abs_nonpos_iff.mp hb,Real.exp_zero,mul_one,Real.sq_sqrt (hg x)]

theorem approximate_rank_one
    (E : Fin r ≃ Coord J ((d+(2*L-1)).choose (2*L-1))) (j : Fin J)
    (hd : 1 ≤ d) (hL : 1 ≤ L) (hc : 3200*d*((d:ℝ)+1)*L ≤ C)
    (hh : Density μ (h j)) (hp : Density μ p)
    (hhm : Measurable (h j)) (hpm : Measurable p) (hw : Whitens μ (h j) (W j))
    (ha : Aligned μ p (h j) (W j) u)
    (hu : 0 < u) (hs : C*u < 1) :
    ∃ a ∈ region E, Fit.tv μ p (Fit.score (coordinatesOf E h (basis W L)) a) ≤ (C*u)^L := by
  obtain ⟨m,e,A,Y,Z,he,rfl,hY,hZ,hrot,hy,hrat⟩ := ha
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have h9 : 9 ≤ C := by
    refine le_trans ?_ hc
    have ht : 1 ≤ (d:ℝ)*((d:ℝ)+1)*L :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd' (by simp)) hl'
    linarith
  have hs' : 9*spectralH m e ≤ 1 := (mul_le_mul_of_nonneg_right h9 hu.le).trans hs.le
  let t := fun x => logRoot e (Y x) (Z x)
  let f := rootModel (h j) t
  let P := approximant (h j) t L
  obtain ⟨q,hq⟩ := represent_linear A m e L
  have hpq (x : Ω) : P x ^ 2 = h j x * (dot q (basis W L j x)) ^ 2 := by
    have hx : (fun i => ∑ k, A i k * W j x k) = Y x := (funext (hrot x)).symm
    have hz : (fun i => (Y x i - m i)/Real.sqrt (e i)) = Z x := by
      funext i
      rw [hy x i,add_sub_cancel_left,mul_comm,mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (he i)).ne']
    rw [basis,hq,hx]
    simp_rw [← hrot x]
    rw [hz]
    exact (mul_pow _ _ 2).trans (congrArg (fun b => b * (partialExp L (t x))^2)
      (Real.sq_sqrt (hh.nonnegative x)))
  obtain ⟨hi,hm⟩ := hw.parseval hhm hh.nonnegative (2*L-1) q
  have hpoly : (fun x => P x^2) =
      fun x => h j x * (dot q (vector (2*L-1) (W j x)))^2 := funext hpq
  rw [← hpoly] at hi hm
  have hC : 0 < C := by linarith
  have hc1 := pow_le_one₀ (show 0 ≤ C*spectralH m e by positivity) hs.le (n := L)
  obtain ⟨hint,herr⟩ := l2_error hd hh hp hhm hpm hY hZ he hs' hy
    (r := t) (fun _ => rfl) hrat hL hc
  have hf : Density μ (fun x => f x^2) := hrat ▸ hp
  have hsq := Normalize.normalized_square (f := f) (g := P) (t := (C*spectralH m e)^L / 4)
    (by positivity) (by linarith) hf.integrable hi hint hf.mass herr
  obtain ⟨a,ha,hscore⟩ := normalized_rank_one E h (basis W L) j q P hsq.1 hm hpq
  refine ⟨a,ha,?_⟩
  rw [hscore,hrat]
  exact hsq.2.2.2.trans (by linarith [show 0 ≤ (C*spectralH m e)^L by positivity])

#print axioms GMM.Taylor.approximate_rank_one
end GMM.Taylor
end
end PartTaylorPSD

section PartDirect
noncomputable section
namespace GMM.Pipeline
open MeasureTheory Finset GMM.Adaptive GMM.Schedule GMM.Dimension GMM.Fit
open GMM.Composition (mix comparator_bound mix_integrable)
open GMM.Optimize (H)
variable {k d n m r B s D a L N : ℕ} {X Y Ω Ξ : Type*}
  [MeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Model conditions when the TV approximations have been constructed
directly. No bound on infinite Hermite series enters this route. -/
structure DirectFamily (T : Trial X Y Ξ k n m r) (g : Fin k → Y)
    (ys : List Y) (C : ℝ) (L : ℕ) : Prop where
  components : ∀ i, Density T.base (T.p i)
  density : ∀ A ∈ T.K, Density T.base (score T.Z A)
  convex : Convex ℝ T.K
  unit : ∀ A ∈ T.K, A ⬝ᵥ A ≤ 1
  correct : ∀ i, ∀ y ∈ ys, ∃ A ∈ T.K,
    tv T.base (T.p i) (score T.Z A) ≤ min 1 ((C * dist (g i) y)^L)

omit [MeasurableSpace Ξ] in
theorem DirectFamily.comparator {T : Trial X Y Ξ k n m r} {g : Fin k → Y}
    {ys : List Y} {C τ η B : ℝ} {w : Fin k → ℝ}
    (fam : DirectFamily T g ys C L) (ok : AdaptiveOK g w τ B L ys)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hk : 1 ≤ k) (heta : 0 < η) (ht : τ = η / (2*k)) (hB : 0 < B)
    (hC : 0 < C) (hscale : 6*C ≤ B^5) (hL : 5 ≤ L) :
    ∃ A ∈ T.K, tv T.base (mix w T.p) (score T.Z A) ≤ η/2 := by
  obtain ⟨h,hmem,hnear⟩ := ok.select
  choose a ha herr using fun i => fam.correct i (h i) (hmem i)
  refine ⟨∑ i, w i • a i, fam.convex.sum_mem (fun i _ => hw i) hsum (fun i _ => ha i), ?_⟩
  rw [Reduction.score_barycenter]
  exact comparator_bound T.base w (fun i => dist (g i) (h i)) T.p
    (fun i => score T.Z (a i)) hw (fun _ => dist_nonneg)
    (fun i => (fam.components i).integrable) (fun i => (fam.density _ (ha i)).integrable)
    hk heta ht hB (by linarith) hscale hL hnear herr

omit [MeasurableSpace Ξ] in
theorem fit_direct {T : Trial X Y Ξ k n m r} {g : Fin k → Y}
    {ys : List Y} {C τ η B ε : ℝ} {w : Fin k → ℝ} {P : H r → H r}
    {r₀ : ℕ} {F : Set Ξ}
    (fam : DirectFamily T g ys C L) (ok : AdaptiveOK g w τ B L ys)
    (fresh : Fresh T w P η a N F) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hk : 1 ≤ k) (hn : 0 < n) (hr : 0 < r) (hr' : r ≤ r₀)
    (he : 0 < ε) (hη : η = ε / (12 * r₀)) (ht : τ = η / (2*k))
    (hB : 0 < B) (hC : 0 < C) (hscale : 6*C ≤ B^5) (hL : 5 ≤ L)
    (t : Ξ) (hs : t ∉ F) :
    let Q := score T.Z ((fitted T hr P η a N).output t)
    Density T.base Q ∧ tv T.base (mix w T.p) Q ≤ ε := by
  have hr₀ : 0 < r₀ := hr.trans_le hr'
  have hηp : 0 < η := by rw [hη]; positivity
  have hc := fam.comparator ok hw hsum hk hηp ht hB hC hscale hL
  have ho := estimate_correct hr fam.convex fam.unit fresh.projector hηp fresh.radius
    fresh.dimension fresh.budget fresh.steps hn (fresh.bounded t hs) (T.z' t)
  have hfit := Reduction.accuracy_on_empirical_event T.base (mix w T.p) T.Z T.K (T.z t) (T.z' t)
    ((fitted T hr P η a N).output t) hr hr' he hη fresh.radius fresh.dimension fresh.budget
    hn (fun i => Optimize.sample_coord (fresh.bounded t hs i))
    (mix_integrable _ _ _ fun i => (fam.components i).integrable)
    fresh.measurable (fun A ha => (fam.density A ha).integrable) fam.unit
    (fun A ha => (fam.density A ha).nonnegative) (fun A ha => (fam.density A ha).mass)
    (fresh.event t hs) hc ho.1 ho.2
  exact ⟨fam.density _ ho.1, hfit.2.2.2⟩

theorem main_direct
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : Ω → Trial X Y Ξ k n n r) (g : Fin k → Y) (w : Fin k → ℝ)
    (P : Ω → H r → H r) (pilots : Ω → ℕ → ℕ) (op : Ω → ℕ → ℝ)
    (pairs fitWork : Ω → ℝ)
    {ε η τ C C₀ A Cf R : ℝ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hb : 20001*d*k ≤ B) (hD : D+1 ≤ B)
    (hr : 0 < r) (hr' : r ≤ coordinates d k) (hR : 1 ≤ R) (hRr : R ≤ r)
    (hdim : (r:ℝ) ≤ R^2)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hη : η = ε/(12*coordinates d k)) (hτ : τ = η/(2*k))
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hC : 0 ≤ C) (hCB : 100*C ≤ B) (hC₀ : 0 < C₀) (hscale : 6*C₀ ≤ (B:ℝ)^5)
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
      DirectFamily (T ω) g (refs (T ω) τ B) C₀ (10000*k) ∧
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
      exact ht' (fit_direct fam hok hfresh hw hsum hk hn' hr hr' he hη hτ
        (by linarith) hC₀ hscale (by omega) t h)
    rw [probReal_compl_eq_one_sub (show MeasurableSet G from hmeas)] at hb'
    change 9/10 ≤ (μ.prod ν).real G
    linarith
  · intro ω
    refine ⟨hlen ω, ?_⟩
    have hcost := cost_from_calls (s := s) (T ω).H (pilots ω) (op ω) hd hk hb hD he he'
      hC hCB hη hτ (hsize ω) (hp ω) (hop ω) (hpr ω) hr' hR hRr hCf hCfB (ht₂ ω)
    simpa only [← hn] using hcost

#print axioms GMM.Pipeline.main_direct
end GMM.Pipeline
end
end PartDirect

section PartTaylorSetup
noncomputable section
namespace GMM.Taylor
open GMM.Geometry GMM.Hermite GMM.Pipeline GMM.Blocks GMM.Fit MeasureTheory Finset
open GMM.Optimize (H)
open GMM.Composition (mix)
variable {X Y Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ξ] [PseudoMetricSpace Y]
  {k n r d L J : ℕ}

/-- Scaling the finite Taylor comparator in the schedule. -/
def scale (d L : ℕ) : ℝ := 3200*d*((d:ℝ)+1)*L

theorem scale_pos {d L : ℕ} (hd : 1 ≤ d) (hl : 1 ≤ L) : 0 < scale d L := by
  unfold scale
  positivity

theorem fits {d k B : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hb : 20001*d*k ≤ B) :
    6*scale d (10000*k) ≤ (B:ℝ)^5 := by
  have hb' : (20001:ℝ)*d*k ≤ B := by exact_mod_cast hb
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hg : 1 ≤ (20001:ℝ)*d*k := by
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hd') hk'
  calc
    6*scale d (10000*k) ≤ (20001*d*(k:ℝ))^2 := by
      unfold scale
      push_cast
      have h : (d:ℝ)+1 ≤ 2*d*k := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (d:ℝ)*k by positivity),
        sq_nonneg ((d:ℝ)*k)]
    _ ≤ _ := (pow_le_pow_right₀ hg (by decide : 2 ≤ 5)).trans
      (pow_le_pow_left₀ (by positivity) hb' _)

omit [MeasurableSpace X] in
theorem reference (E : Fin r ≃ Coord J ((d+(2*L-1)).choose (2*L-1)))
    (h : Fin J → X → ℝ) (W : Fin J → X → Fin d → ℝ) (j : Fin J) :
    ∃ a ∈ region E, score (coordinatesOf E h (basis W L)) a = h j := by
  obtain ⟨i,hi⟩ := index_constant d (2*L-1)
  let c : Vec ((d+(2*L-1)).choose (2*L-1)) := fun b => if i = b then 1 else 0
  have h1 : ∑ b, c b^2 = 1 := by simp [c,ite_pow]
  obtain ⟨a,ha,hscore⟩ := rank_one_score E h (basis W L) j c h1
  refine ⟨a,ha,hscore.trans ?_⟩
  funext x
  simp [dot,c,ite_mul,basis,vector,hi]

/-- The input concerns density ratios under the sampling envelope, whitening
maps and their relations to the components. The finite polynomial, its
coefficients, and its error are constructed by the proof. -/
def Inputs (d L : ℕ) (ν : Measure Ξ) (T : Trial X Y Ξ k n n r)
    (g : Fin k → Y) (w : Fin k → ℝ) (ys : List Y) (P : H r → H r)
    (η R A : ℝ) : Prop :=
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
    (∀ u, Measurable (score T.Z u)) ∧ (∀ t i, ∃ x, T.z t i = T.Z x) ∧
    Projector T.K P (η^2/(16*R^2)) ∧ Concentration.Expected ν T.base (mix w T.p) T.Z T.z T.z' R A

theorem Inputs.reduce {ν : Measure Ξ} {T : Trial X Y Ξ k n n r}
    {g : Fin k → Y} {w : Fin k → ℝ} {ys : List Y} {P : H r → H r} {η R A : ℝ}
    (hi : Inputs d L ν T g w ys P η R A) (hr : 0 < R) (hd : 1 ≤ d) (hl : 1 ≤ L) :
    DirectFamily T g ys (scale d L) L ∧ FitInputs ν T w P η R A := by
  obtain ⟨J,E,h,W,hK,hZ,hR,hsize,hE,hh,hm,hw,hp,hpm,ha,hmeas,hz,hP,hcon⟩ := hi
  have sys : System T E h (basis W L) R := by
    rw [hsize] at hR hE ⊢
    exact Hermite.system T E h (index d (2*L-1)) W (index_injective _ _)
      hw hm (fun j => (hh j).nonnegative) hK hZ hR hE
  have hm' : 0 < (J:ℝ) * ((d+(2*L-1)).choose (2*L-1)) := hsize ▸ hr
  refine ⟨⟨hp,fun _ ha => sys.density ha,by rw [hK]; exact region_convex _,
    by rw [hK]; exact region_unit _,?_⟩,⟨hR,hmeas,?_,hP,hcon⟩⟩
  · intro i y hy
    by_cases hs : scale d L * dist (g i) y < 1
    · obtain ⟨j,hj⟩ := ha i y hy hs
      rcases eq_or_lt_of_le (dist_nonneg (x := g i) (y := y)) with hz'|hu
      · rw [← hz'] at hj
        obtain ⟨a,ha',he⟩ := reference E h W j
        rw [← hZ] at he
        rw [← hK] at ha'
        refine ⟨a,ha',le_min ((hp i).tv_le_one (sys.density ha')) ?_⟩
        rw [he,hj.exact (hh j).nonnegative,← hz']
        simp [tv]
      · obtain ⟨a,ha',he⟩ := approximate_rank_one E j hd hl (le_refl (scale d L))
          (hh j) (hp i) (hm j) (hpm i) (hw j) hj hu hs
        rw [← hZ] at he
        rw [← hK] at ha'
        exact ⟨a,ha',le_min ((hp i).tv_le_one (sys.density ha')) he⟩
    · obtain ⟨a,ha'⟩ := region_nonempty E hm'
      rw [← hK] at ha'
      have he := (hp i).tv_le_one (sys.density ha')
      exact ⟨a,ha',le_min he (he.trans (one_le_pow₀ (le_of_not_gt hs)))⟩
  · intro t i
    obtain ⟨x,hx⟩ := hz t i
    rw [hx]
    exact sys.bound hr x

#print axioms GMM.Taylor.Inputs.reduce
end GMM.Taylor
end
end PartTaylorSetup

section PartTaylorTree
namespace GMM.Pipeline
noncomputable section
open MeasureTheory Finset GMM.Adaptive GMM.Schedule GMM.Dimension GMM.Fit
open GMM.Optimize (H)
variable {k d n r B s D : ℕ} {X Y Ω Ξ : Type*}
  [MeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Probability and resource reduction via Taylor approximation in the
rotated reference coordinates. This version has no spectral-series or
Parseval hypotheses. See Taylor.Inputs for the precise model assumptions. -/
theorem tree_taylor {W : Type*} [PseudoMetricSpace W]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : Ω → Trial X Y Ξ k n n r) (g : Fin k → Y) (w : Fin k → ℝ)
    (U : Ω → ℕ → TreeEvent.Call W Y k)
    (P : Ω → H r → H r) (pilots : Ω → ℕ → ℕ) (op : Ω → ℕ → ℝ)
    (pairs fitWork : Ω → ℝ)
    {ε η τ C c A Cf R : ℝ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hb : 20001*d*k ≤ B) (hD : D+2+1 ≤ B)
    (hr : 0 < r) (hr' : r ≤ coordinates d k) (hR : 1 ≤ R) (hRr : R ≤ r)
    (hdim : (r:ℝ) ≤ R^2)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hη : η = ε/(12*coordinates d k)) (hτ : τ = η/(2*k))
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hc' : 0 ≤ c) (hC : 267 ≤ C) (hcoeff : 89*(c+1) ≤ C) (hCB : 100*C ≤ B)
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
      Taylor.Inputs d (10000*k) ν (T ω) g w (refs (T ω) τ B) (P ω) η R A)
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
  refine main_direct (s := s) (D := D+2) μ ν T g w P pilots op pairs fitWork
    hd hk hb hD hr hr' hR hRr hdim he he' hη hτ hw hsum (by linarith) hCB (Taylor.scale_pos hd (by omega : 1 ≤ 10000*k)) (Taylor.fits hd hk hb)
    hA hc hCf hCfB hn ?_ ?_ (fun ω j hj => (cost ω j hj).1) (fun ω j hj => (cost ω j hj).2)
    hpr ht₂ (fun ω ok => (hmodel ω ok).reduce (by linarith) hd (by omega)) hmeas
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
#print axioms GMM.Pipeline.tree_taylor
end PartTaylorTree

