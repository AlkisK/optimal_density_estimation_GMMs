module
public import GMM
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

section PartBranch
noncomputable section
namespace GMM.Branch
open Set Finset Polynomial
local notation "Poly" => Polynomial ℝ
local notation "D" => (Polynomial.derivative (R := ℝ) : Poly → Poly)

/-- Either direction of monotonicity is allowed on the smooth piece. -/
def Ordered (S : Set ℝ) (v : ℝ → ℝ) : Prop :=
  MonotoneOn v S ∨ AntitoneOn v S

def trim (a b δ : ℝ) (j : ℕ) := Set.Ioo (a + j*δ) (b - j*δ)

theorem trim_mono {a b δ : ℝ} {i j : ℕ} (hδ : 0 ≤ δ) (h : i ≤ j) :
    trim a b δ j ⊆ trim a b δ i := by
  have h' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hδ
  intro x hx
  rw [trim, Set.mem_Ioo] at hx ⊢
  exact ⟨by linarith,by linarith⟩

theorem trim_subset {a b δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) :
    trim a b δ j ⊆ Set.Ioo a b := by
  simpa only [trim, Nat.cast_zero, zero_mul, add_zero, sub_zero] using
    trim_mono (a := a) (b := b) hδ (Nat.zero_le j)

theorem interior {a b δ t : ℝ} {j : ℕ} (ht : t ∈ trim a b δ (j+1)) :
    Set.Icc (t-δ) (t+δ) ⊆ trim a b δ j := by
  intro x hx
  rw [trim, Set.mem_Ioo] at ht ⊢
  rw [Set.mem_Icc] at hx
  push_cast at ht
  exact ⟨by linarith,by linarith⟩

private theorem slope_bound {S : Set ℝ} {f v : ℝ → ℝ} {B a b : ℝ}
    (h : ∀ u ∈ S, HasDerivAt f (v u) u)
    (ho : ∀ u ∈ S, ∀ w ∈ S, |f u - f w| ≤ B)
    (hab : a < b) (hs : Set.Icc a b ⊆ S) :
    ∃ c ∈ Set.Ioo a b, |v c| ≤ B / (b-a) := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f v hab
    (fun u hu => (h u (hs hu)).continuousAt.continuousWithinAt)
    (fun u hu => h u (hs (Set.Ioo_subset_Icc_self hu)))
  refine ⟨c,hc,?_⟩
  rw [he, abs_div, abs_of_pos (sub_pos.mpr hab)]
  exact div_le_div_of_nonneg_right (ho b (hs ⟨hab.le,le_rfl⟩) a (hs ⟨le_rfl,hab.le⟩))
    (sub_nonneg.mpr hab.le)

/-- Oscillation controls a monotone derivative in the trimmed interval.
The mean value theorem is used on both sides to handle either sign. -/
theorem trim_bound {a b δ t B : ℝ} {j : ℕ} {f v : ℝ → ℝ}
    (hδ : 0 < δ) (h : ∀ u ∈ Set.Ioo a b, HasDerivAt f (v u) u)
    (hm : Ordered (Set.Ioo a b) v)
    (ho : ∀ u ∈ trim a b δ j, ∀ w ∈ trim a b δ j, |f u - f w| ≤ B)
    (ht : t ∈ trim a b δ (j+1)) :
    |v t| ≤ B / δ := by
  have hi := interior ht
  have left : Set.Icc (t-δ) t ⊆ trim a b δ j :=
    fun _ hw => hi ⟨hw.1,hw.2.trans (le_add_of_nonneg_right hδ.le)⟩
  have right : Set.Icc t (t+δ) ⊆ trim a b δ j :=
    fun _ hw => hi ⟨(sub_le_self t hδ.le).trans hw.1,hw.2⟩
  have hd (u : ℝ) (hu : u ∈ trim a b δ j) := h u (trim_subset hδ.le _ hu)
  obtain ⟨l,hl,hl'⟩ := slope_bound hd ho (sub_lt_self t hδ) left
  obtain ⟨r,hr,hr'⟩ := slope_bound hd ho (lt_add_of_pos_right t hδ) right
  rw [show t - (t-δ) = δ by ring,abs_le] at hl'
  rw [show t + δ - t = δ by ring,abs_le] at hr'
  have hlm := trim_subset hδ.le _ (left (Set.Ioo_subset_Icc_self hl))
  have hrm := trim_subset hδ.le _ (right (Set.Ioo_subset_Icc_self hr))
  have htm := trim_subset hδ.le _ ht
  rw [abs_le]
  rcases hm with hm|hm
  · exact ⟨hl'.1.trans (hm hlm htm hl.2.le),(hm htm hrm hr.1.le).trans hr'.2⟩
  · exact ⟨hr'.1.trans (hm htm hrm hr.1.le),(hm hlm htm hl.2.le).trans hl'.2⟩

/-- Derivative data on a smooth branch, including the identities
induced by the heat equation. -/
structure Path (a b η M : ℝ) (n : ℕ) (x v : ℝ → ℝ) (f d : ℕ → ℝ → ℝ) : Prop where
  derivX : ∀ u ∈ Set.Ioo a b, HasDerivAt x (v u) u
  orderedX : Ordered (Set.Ioo a b) v
  osc : ∀ u ∈ Set.Ioo a b, ∀ w ∈ Set.Ioo a b, |x u - x w| ≤ M
  zero : ∀ u ∈ Set.Ioo a b, |f 0 u| ≤ η
  critical : ∀ u ∈ Set.Ioo a b, f 1 u = 0
  deriv : ∀ j, j+2 ≤ n → ∀ u ∈ Set.Ioo a b, HasDerivAt (f j) (d j u) u
  ordered : ∀ j, j+2 ≤ n → Ordered (Set.Ioo a b) (d j)
  recurrence : ∀ j, j+2 ≤ n → ∀ u ∈ Set.Ioo a b,
    f (j+2) u = 2 * (d j u - v u * f (j+1) u)

variable {a b η M δ Λ : ℝ} {n : ℕ} {x v : ℝ → ℝ} {f d : ℕ → ℝ → ℝ}

theorem Path.jet (p : Path a b η M n x v f d) (hη : 0 ≤ η) (hδ : 0 < δ)
    (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hscale : 4 + 2*M*Λ ≤ δ * Λ^2) :
    ∀ j ≤ n, ∀ t ∈ trim a b δ j, |f j t| ≤ η * Λ^j := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero =>
    intro _ t ht
    simpa using p.zero t (trim_subset hδ.le _ ht)
  | one =>
    intro _ t ht
    rw [p.critical t (trim_subset hδ.le _ ht),abs_zero]
    positivity
  | more j ih ih' =>
    intro hj t ht
    have ho (u : ℝ) (hu : u ∈ trim a b δ j) (w : ℝ) (hw : w ∈ trim a b δ j) :
        |f j u - f j w| ≤ 2 * (η * Λ^j) := by
      exact (abs_sub _ _).trans ((add_le_add (ih (by omega) _ hu)
        (ih (by omega) _ hw)).trans_eq (two_mul _).symm)
    have h₁ := trim_mono hδ.le (show j+1 ≤ j+2 by omega) ht
    have hv : |v t| ≤ M / δ := by
      refine trim_bound (j := 0) hδ p.derivX p.orderedX ?_ (trim_mono hδ.le (by omega) ht)
      exact fun u hu w hw => p.osc u (trim_subset hδ.le _ hu) w (trim_subset hδ.le _ hw)
    have hd := trim_bound hδ (p.deriv _ hj) (p.ordered _ hj) ho h₁
    rw [p.recurrence _ hj _ (trim_subset hδ.le _ ht), abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ 2 * (|d j t| + |v t * f (j+1) t|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
      _ ≤ 2 * (2 * (η * Λ^j) / δ + M / δ * (η * Λ^(j+1))) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add hd (mul_le_mul hv
          (ih' (by omega) _ h₁) (abs_nonneg _) (by positivity))) (by norm_num)
      _ = (4 + 2*M*Λ) * (η * Λ^j) / δ := by rw [pow_succ]; ring
      _ ≤ (δ * Λ^2) * (η * Λ^j) / δ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hscale (by positivity)) hδ.le
      _ = _ := by rw [pow_add]; field_simp

def step (n : ℕ) (ℓ : ℝ) := ℓ / (8 * ((n:ℝ)+1))
def speed (n : ℕ) (ℓ : ℝ) := 1000 * ((n:ℝ)+1)^3 / Real.sqrt ℓ
def variation (n : ℕ) (ℓ : ℝ) := 8 * (n:ℝ)^2 * Real.sqrt ℓ

theorem parameters (n : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    4 + 2*variation n ℓ*speed n ℓ ≤ step n ℓ * (speed n ℓ)^2 := by
  have h : 0 < Real.sqrt ℓ := by positivity
  unfold variation speed step
  rw [div_pow,Real.sq_sqrt hℓ.le]
  field_simp
  nlinarith [show 0 ≤ (n:ℝ)^5 by positivity,show 0 ≤ (n:ℝ)^3 by positivity]

theorem Path.midpoint (p : Path a b η (variation n (b-a)) n x v f d)
    (hη : 0 ≤ η) (hab : a < b) :
    ∀ j ≤ n, |f j ((a+b)/2)| ≤ η * speed n (b-a)^j := by
  intro j hj
  have hℓ := sub_pos.mpr hab
  apply p.jet hη (show 0 < step n (b-a) by unfold step; positivity)
    (by unfold speed; positivity) (by unfold variation; positivity) (parameters n hℓ) j hj
  have hj' : (j:ℝ) ≤ n := by exact_mod_cast hj
  have h : (j:ℝ) * step n (b-a) < (b-a)/2 := by
    unfold step
    rw [← mul_div_assoc]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hj' hℓ.le, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hℓ.le]
  rw [trim,Set.mem_Ioo]
  exact ⟨by linarith, by linarith⟩

/-- Moving the evaluation point changes a polynomial by at most the
length of the movement times a bound for the first derivative. -/
private theorem polynomial_change {p : Poly} {z y K : ℝ}
    (h : ∀ u : ℝ, |u-z| ≤ 2 → |(D p).eval u| ≤ K) (hy : |y-z| ≤ 2) :
    |p.eval y - p.eval z| ≤ 2*K := by
  have same (a b : ℝ) (hab : a < b) (hl : b-a ≤ 2)
      (hs : ∀ c ∈ Set.Ioo a b, |c-z| ≤ 2) :
      |p.eval b - p.eval a| ≤ 2*K := by
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope
      (fun r => p.eval r) (fun r => (D p).eval r) hab
      (fun r _ => (p.hasDerivAt r).continuousAt.continuousWithinAt)
      (fun r _ => p.hasDerivAt r)
    have he' : (D p).eval c * (b-a) = p.eval b - p.eval a :=
      (eq_div_iff (sub_pos.mpr hab).ne').mp he
    rw [← he',abs_mul,abs_of_pos (sub_pos.mpr hab),mul_comm]
    exact mul_le_mul hl (h c (hs c hc)) (abs_nonneg _) (by norm_num)
  rw [abs_le] at hy
  rcases lt_trichotomy z y with hyz|rfl|hyz
  · exact same z y hyz hy.2 fun c hc => abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
  · have hK := (abs_nonneg _).trans (h z (by norm_num))
    rw [sub_self,abs_zero]
    positivity
  · rw [abs_sub_comm]
    exact same y z hyz (by linarith) fun c hc =>
      abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩

/-- Every derivative at zero is controlled by a common bound on the jet at z.
An elementary exponential bound suffices, avoiding any infinite series. -/
theorem move_jet {p : Poly} {z : ℝ} (hp : p.natDegree ≤ n) (hz : |z| ≤ 2)
    (hM : 0 ≤ M) (h : ∀ j ≤ n, |(D^[j] p).eval z| ≤ M) (i : ℕ) :
    |(D^[i] p).eval 0| ≤ 3^(n+1)*M := by
  have aux (m j : ℕ) (hj : n < j+m) (y : ℝ) (hy : |y-z| ≤ 2) :
      |(D^[j] p).eval y| ≤ 3^m*M := by
    induction m generalizing j y with
    | zero =>
      rw [iterate_derivative_eq_zero (by omega : p.natDegree < j),eval_zero,abs_zero]
      positivity
    | succ m ih =>
      by_cases hj' : j ≤ n
      · have hdy : ∀ u : ℝ, |u-z| ≤ 2 → |(D (D^[j] p)).eval u| ≤ 3^m*M := by
          intro u hu
          rw [← Function.iterate_succ_apply' D j p]
          exact ih (j+1) (by omega) u hu
        have had := polynomial_change hdy hy
        have hlow : M ≤ (3:ℝ)^m*M :=
          le_mul_of_one_le_left hM (one_le_pow₀ (by norm_num))
        calc
          _ ≤ |(D^[j] p).eval y - (D^[j] p).eval z| + |(D^[j] p).eval z| := by
            simpa using abs_add_le ((D^[j] p).eval y - (D^[j] p).eval z) ((D^[j] p).eval z)
          _ ≤ 2*(3^m*M) + 3^m*M := add_le_add had ((h j hj').trans hlow)
          _ = _ := by rw [pow_succ]; ring
      · rw [iterate_derivative_eq_zero (by omega : p.natDegree < j),eval_zero,abs_zero]
        positivity
  exact aux (n+1) i (by omega) 0 (by simpa using hz)

theorem eval_zero_derivative (p : Poly) (i : ℕ) :
    |p.coeff i| ≤ |(D^[i] p).eval 0| := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative,zero_add,Nat.descFactorial_self,
      nsmul_eq_mul,abs_mul,(show |(i.factorial:ℝ)| = i.factorial from abs_of_nonneg (Nat.cast_nonneg _))]
  exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos i)

/-- At bounded times each value of the heat operator at zero is
controlled by (n+1) times a bound on derivatives there. -/
theorem heat_value {p : Poly} {s : ℝ} (hp : p.natDegree ≤ n)
    (hs : |s| ≤ 2) (h : ∀ j, |(D^[j] p).eval 0| ≤ M) :
    |(Interpolation.W s p).eval 0| ≤ ((n:ℝ)+1)*M := by
  rw [Interpolation.W_eq_heat s hp, Interpolation.heat, eval_finsetSum]
  apply (abs_sum_le_sum_abs _ _).trans
  have hf (j : ℕ) : |((s/2)^j/(j.factorial:ℝ))| ≤ 1 := by
    rw [abs_div,abs_pow,(show |(j.factorial:ℝ)| = j.factorial from abs_of_nonneg (Nat.cast_nonneg _))]
    have ha : |s/2| ≤ 1 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
    exact div_le_one_of_le₀
      ((pow_le_one₀ (abs_nonneg _) ha).trans (show (1:ℝ) ≤ j.factorial by
        exact_mod_cast Nat.factorial_pos j)) (by positivity)
  calc
    _ ≤ ∑ _j ∈ Finset.range (n+1), M := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [eval_mul,eval_C,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf j)).trans (h _)
    _ = _ := by simp

#print axioms GMM.Branch.Path.midpoint
#print axioms GMM.Branch.move_jet
end GMM.Branch
end
end PartBranch

section PartHeatFlow
noncomputable section
namespace GMM.Interpolation
open Polynomial Finset
local notation "Poly" => Polynomial ℝ
local notation "D" => (Polynomial.derivative (R := ℝ) : Poly → Poly)

/-! The finite heat operator. Its action on X times a polynomial closes
under differentiation, which gives a common proof by induction of the group
law and the heat equation along a differentiable spatial path. -/

@[simp] theorem W_zero (p : Poly) : W 0 p = p := by
  unfold W heat
  rw [sum_range_succ']
  simp

@[simp] theorem W_apply_zero (t : ℝ) : W t 0 = 0 := heat_zero _ _

@[simp] theorem W_one (t : ℝ) : W t 1 = 1 := heat_one _ _

theorem W_sub (t : ℝ) (p q : Poly) : W t (p-q) = W t p - W t q := by
  rw [W_eq_heat t (natDegree_sub_le _ _), heat_sub,
    ← W_eq_heat t (le_max_left _ _), ← W_eq_heat t (le_max_right _ _)]

theorem W_add (t : ℝ) (p q : Poly) : W t (p+q) = W t p + W t q := by
  have he := W_sub t (p+q) q
  rw [add_sub_cancel_right] at he
  exact (eq_sub_iff_add_eq.mp he).symm

theorem W_cmul (t a : ℝ) (p : Poly) : W t (C a*p) = C a * W t p := by
  have h : (C a * p).natDegree ≤ p.natDegree := natDegree_mul_le.trans (by simp)
  rw [W_eq_heat t h, heat_cmul]
  rfl

theorem W_smul (t a : ℝ) (p : Poly) : W t (a • p) = a • W t p := by
  rw [smul_eq_C_mul, smul_eq_C_mul, W_cmul]

@[simp] theorem W_C (t a : ℝ) : W t (C a) = C a := by
  simpa using W_cmul t a 1

/-- Heat flow as a linear map at a fixed time. -/
def Wlin (t : ℝ) : Poly →ₗ[ℝ] Poly where
  toFun := W t
  map_add' := W_add t
  map_smul' := W_smul t

theorem W_xmul (t : ℝ) (p : Poly) : W t (X*p) = X*W t p + C t*W t (derivative p) := by
  have hx : (X*p).natDegree ≤ p.natDegree+1 :=
    natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  have hd : (derivative p).natDegree ≤ p.natDegree :=
    (natDegree_derivative_le p).trans (Nat.sub_le _ _)
  rw [W_eq_heat t hx, heat_xmul, heat_stable _ _ le_rfl, W_eq_heat t hd]
  rfl

theorem derivative_W (t : ℝ) (p : Poly) : derivative (W t p) = W t (derivative p) := by
  have hd : (derivative p).natDegree ≤ p.natDegree :=
    (natDegree_derivative_le p).trans (Nat.sub_le _ _)
  rw [W_eq_heat t hd, W_eq_heat t (le_refl p.natDegree), heat, heat, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [derivative_C_mul]
  rw [← Function.iterate_succ_apply' D (2*j) p, Function.iterate_succ_apply D (2*j) p]

theorem iter_derivative_W (t : ℝ) (p : Poly) (j : ℕ) : D^[j] (W t p) = W t (D^[j] p) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact derivative_W _ _

/-- The multiplication step may use the predicate for the derivative as well. -/
theorem induction_flow {P : Poly → Prop} (h0 : P 0) (h1 : P 1)
    (hadd : ∀ p q, P p → P q → P (p+q)) (hc : ∀ a : ℝ, ∀ p, P p → P (C a * p))
    (hx : ∀ p, P p → P (derivative p) → P (X*p)) (p : Poly) : P p := by
  have hn (n : ℕ) : P (X^n) := by
    induction n using Nat.twoStepInduction with
    | zero => simpa using h1
    | one => simpa using hx 1 h1 (by simpa using h0)
    | more n ih ih' =>
      rw [pow_succ']
      apply hx _ ih'
      rw [derivative_X_pow_succ]
      exact hc _ _ ih
  have hsum (n : ℕ) : P (∑ i ∈ range n, C (p.coeff i) * X^i) := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [sum_range_succ]
      exact hadd _ _ ih (hc _ _ (hn n))
  rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self p.natDegree)]
  exact hsum _

theorem W_comp (s t : ℝ) (p : Poly) : W s (W t p) = W (s+t) p := by
  induction p using induction_flow with
  | h0 => simp
  | h1 => simp
  | hadd p q hp hq => rw [W_add, W_add, hp, hq, W_add]
  | hc a p hp => rw [W_cmul, W_cmul, hp, W_cmul]
  | hx p hp hd =>
    rw [W_xmul, W_add, W_xmul, derivative_W, W_cmul, hp, hd, W_xmul, map_add]
    ring

@[simp] theorem W_inv (t : ℝ) (p : Poly) : W (-t) (W t p) = p := by
  rw [W_comp, neg_add_cancel, W_zero]

@[simp] theorem W_cancel (t : ℝ) (p : Poly) : W t (W (-t) p) = p := by
  rw [W_comp, add_neg_cancel, W_zero]

/-- Polynomial heat evolution along a differentiable trajectory. -/
theorem along_deriv (p : Poly) {x : ℝ → ℝ} {t v : ℝ} (h : HasDerivAt x v t) :
    HasDerivAt (fun u => (W u p).eval (x u))
      ((derivative (derivative (W t p))).eval (x t) / 2 +
       v * (derivative (W t p)).eval (x t)) t := by
  induction p using induction_flow with
  | h0 => simpa using (hasDerivAt_const t (0:ℝ))
  | h1 => simpa using (hasDerivAt_const t (1:ℝ))
  | hadd p q hp hq =>
    simp only [W_add, map_add, eval_add]
    convert hp.add hq using 1
    ring
  | hc a p hp =>
    simp only [W_cmul, derivative_C_mul, eval_mul, eval_C]
    convert hp.const_mul a using 1
    ring
  | hx p hp hd =>
    simp only [W_xmul, map_add, derivative_mul, derivative_X, derivative_C,
      zero_mul, one_mul, zero_add, eval_add, eval_mul, eval_C, eval_X]
    convert (h.mul hp).add ((hasDerivAt_id' t).mul hd) using 1
    simp only [derivative_W]
    ring

theorem time_deriv (p : Poly) (x t : ℝ) :
    HasDerivAt (fun u => (W u p).eval x)
      ((derivative (derivative (W t p))).eval x / 2) t := by
  simpa using along_deriv p (hasDerivAt_const t x)

#print axioms GMM.Interpolation.W_comp
#print axioms GMM.Interpolation.along_deriv

end GMM.Interpolation
end
end PartHeatFlow

section PartBranchHeat
noncomputable section
namespace GMM.Branch
open Polynomial Finset GMM.Interpolation GMM.MixedTime
local notation "Poly" => Polynomial ℝ
local notation "D" => (Polynomial.derivative (R := ℝ) : Poly → Poly)

private theorem iter_degree (p : Poly) (i : ℕ) : (D^[i] p).natDegree ≤ p.natDegree := by
  induction i with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans ih)

/-- The finite inverse heat operator and mean value theorem give a
coefficient bound from the jet at one space-time point. -/
theorem recover {p : Poly} {n : ℕ} {z t M : ℝ} (hp : p.natDegree ≤ n)
    (hz : |z| ≤ 2) (ht : |t| ≤ 2) (hM : 0 ≤ M)
    (h : ∀ j ≤ n, |(D^[j] (W t p)).eval z| ≤ M) :
    coeffNorm p ≤ ((n:ℝ)+1)^2 * 3^(n+1) * M := by
  have hd : (W t p).natDegree ≤ n := (heat_top p t p.natDegree).1.trans hp
  have hc (i : ℕ) : |p.coeff i| ≤ ((n:ℝ)+1) * (3^(n+1)*M) := by
    apply (eval_zero_derivative p i).trans
    have hi : D^[i] p = W (-t) (D^[i] (W t p)) := by
      rw [iter_derivative_W,W_inv]
    rw [hi]
    apply heat_value ((iter_degree _ _).trans hd) (by simpa using ht)
    intro j
    rw [← Function.iterate_add_apply D j i (W t p)]
    exact move_jet hd hz hM h _
  exact (coeffNorm_le hp hc).trans_eq (by ring)

def jet (p : Poly) (x : ℝ → ℝ) (j : ℕ) (t : ℝ) :=
  (D^[j] (W t p)).eval (x t)

def rate (p : Poly) (x v : ℝ → ℝ) (j : ℕ) (t : ℝ) :=
  jet p x (j+2) t / 2 + v t * jet p x (j+1) t

theorem jet_deriv (p : Poly) (x v : ℝ → ℝ) {t : ℝ}
    (hx : HasDerivAt x (v t) t) (j : ℕ) :
    HasDerivAt (jet p x j) (rate p x v j t) t := by
  unfold rate jet
  simp only [Function.iterate_succ_apply',iter_derivative_W]
  simpa only [derivative_W] using along_deriv (D^[j] p) hx

/-- A piece of a critical point branch on which its value is small
and the relevant derivatives are monotone. -/
structure Critical (p : Poly) (a b η : ℝ) (n : ℕ) (x v : ℝ → ℝ) : Prop where
  deriv : ∀ u ∈ Set.Ioo a b, HasDerivAt x (v u) u
  ordered : Ordered (Set.Ioo a b) v
  range : ∀ u ∈ Set.Ioo a b, |x u| ≤ 2
  small : ∀ u ∈ Set.Ioo a b, |(W u p).eval (x u)| ≤ η
  root : ∀ u ∈ Set.Ioo a b, (D (W u p)).eval (x u) = 0
  monotone : ∀ j, j+2 ≤ n → Ordered (Set.Ioo a b) (rate p x v j)

variable {p : Poly} {a b η : ℝ} {n : ℕ} {x v : ℝ → ℝ}

theorem Critical.path (h : Critical p a b η n x v)
    (ho : ∀ u ∈ Set.Ioo a b, ∀ w ∈ Set.Ioo a b,
      |x u - x w| ≤ variation n (b-a)) :
    Path a b η (variation n (b-a)) n x v (jet p x) (rate p x v) where
  derivX := h.deriv
  orderedX := h.ordered
  osc := ho
  zero := h.small
  critical := h.root
  deriv := fun j _ u hu => jet_deriv p x v (h.deriv u hu) j
  ordered := h.monotone
  recurrence := by intro j _ u _; unfold rate; ring

/-- Small values along an entire piece of a critical branch imply that
the original coefficients are all quantitatively small. -/
theorem Critical.bound (h : Critical p a b η n x v) (hp : p.natDegree ≤ n)
    (ha : -2 ≤ a) (hab : a < b) (hb : b ≤ 2) (hη : 0 ≤ η)
    (ho : ∀ u ∈ Set.Ioo a b, ∀ w ∈ Set.Ioo a b, |x u - x w| ≤ variation n (b-a)) :
    coeffNorm p ≤ ((n:ℝ)+1)^2 * 3^(n+1) * (η * speed n (b-a)^n) := by
  have hu : (a+b)/2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hℓ : 0 < b-a := by linarith
  have hS : 1 ≤ speed n (b-a) := by
    unfold speed
    rw [le_div_iff₀ (by positivity),one_mul]
    have hroot : Real.sqrt (b-a) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    linarith [one_le_pow₀ (show (1:ℝ) ≤ n+1 by simp) (n := 3)]
  apply recover (t := (a+b)/2) hp (h.range _ hu) (abs_le.mpr ⟨by linarith,by linarith⟩) (by positivity)
  intro j hj
  exact ((h.path ho).midpoint hη hab j hj).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS hj) hη)

/-- Any n+1 derivative values cost at most the crude factor 36^n in
the reconstruction. This suffices for the manuscript's exponent. -/
theorem overhead (hn : 1 ≤ n) : ((n:ℝ)+1)^2 * 3^(n+1) ≤ (36:ℝ)^n := by
  have h : (n:ℝ)+1 ≤ 2^n := by
    clear hn
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    _ ≤ ((2:ℝ)^n)^2 * 3^(2*n) := mul_le_mul
      (pow_le_pow_left₀ (by positivity) h _)
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
    _ = _ := by
      rw [← pow_mul, Nat.mul_comm n, pow_mul, pow_mul, ← mul_pow]
      norm_num

/-- The loss from passing to a branch of length at least h/(K n³)
is covered by the quantitative threshold in the time-selection lemma. -/
theorem margin {K h ℓ : ℝ} (hK : 1 ≤ K) (hn : 1 ≤ n) (hh : 0 < h)
    (hℓ : 0 < ℓ) (hlen : h ≤ K * (n:ℝ)^3 * ℓ) :
    36 * speed n ℓ * (Real.sqrt h / (100*K*n)^6) < 1 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hk : 0 < K := by linarith
  have hnp : (0:ℝ) < n := by linarith
  have hroot : Real.sqrt h ≤ K * (n:ℝ)^2 * Real.sqrt ℓ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, hlen.trans ?_⟩
    rw [mul_pow,mul_pow,Real.sq_sqrt hℓ.le, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by nlinarith : K ≤ K^2)
      (pow_le_pow_right₀ hn' (by decide)) (by positivity) (by positivity)) hℓ.le
  have hscale : ((n:ℝ)+1)^3 ≤ 8 * (n:ℝ)^3 := by
    have h := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)+1 by positivity)
      (show (n:ℝ)+1 ≤ 2*n by linarith) 3
    rwa [mul_pow, show (2:ℝ)^3 = 8 by norm_num] at h
  calc
    _ ≤ 36 * (1000 * (8 * (n:ℝ)^3) / Real.sqrt ℓ) *
        ((K * (n:ℝ)^2 * Real.sqrt ℓ) / (100*K*n)^6) := by
      unfold speed
      gcongr
    _ = (288000 * K * (n:ℝ)^5) / (100*K*n)^6 := by field_simp; norm_num
    _ < 1 := by
      rw [div_lt_one (by positivity),mul_pow,mul_pow]
      have h₁ : (288000:ℝ) * K < 100^6 * K^6 :=
        (mul_lt_mul_of_pos_right (by norm_num : (288000:ℝ) < 100^6) hk).trans_le
          (mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hK (by decide : 1 ≤ 6))
            (by positivity))
      exact (mul_lt_mul_of_pos_right h₁ (show 0 < (n:ℝ)^5 by positivity)).trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn' (by decide)) (by positivity))

theorem no_small_branch {K h : ℝ} (crit : Critical p a b η n x v)
    (hp : p.natDegree ≤ n) (hn : 1 ≤ n) (hc : coeffNorm p = 1)
    (ha : -2 ≤ a) (hab : a < b) (hb : b ≤ 2)
    (hK : 1 ≤ K) (hh : 0 < h) (hlen : h ≤ K * (n:ℝ)^3 * (b-a))
    (hη : 0 ≤ η) (hsmall : η ≤ (Real.sqrt h / (100*K*n)^6)^n)
    (ho : ∀ u ∈ Set.Ioo a b, ∀ w ∈ Set.Ioo a b, |x u - x w| ≤ variation n (b-a)) :
    False := by
  have hℓ := sub_pos.mpr hab
  have hs : 0 < speed n (b-a) := by unfold speed; positivity
  have hin := crit.bound hp ha hab hb hη ho
  rw [hc] at hin
  refine (not_lt_of_ge hin) ?_
  calc
    _ ≤ 36^n * ((Real.sqrt h / (100*K*n)^6)^n * speed n (b-a)^n) :=
      mul_le_mul (overhead hn) (mul_le_mul_of_nonneg_right hsmall (by positivity))
        (by positivity) (by positivity)
    _ = (36 * speed n (b-a) * (Real.sqrt h / (100*K*n)^6))^n := by
      rw [← mul_pow,← mul_pow,mul_comm (Real.sqrt h / (100*K*n)^6),← mul_assoc]
    _ < 1 := pow_lt_one₀ (by positivity) (margin hK hn hh hℓ hlen) (by omega)

#print axioms GMM.Branch.recover
#print axioms GMM.Branch.no_small_branch
end GMM.Branch
end
end PartBranchHeat

section PartVertical
noncomputable section
namespace GMM.Cuts
open Polynomial Finset GMM.Interpolation
local notation "Poly" => Polynomial ℝ
local notation "D" => (Polynomial.derivative (R := ℝ) : Poly → Poly)

/-! A discrete alternative to the complex-root argument.
Interpolate on an equally spaced grid, and maximize the absolute value of
the coefficients of the unnormalized nodal basis. At the maximizer, the
diagonal product is large relative to all the derivatives from the other
basis elements. This controls subsequent heat flow on one vertical line. -/

def prodP (s : Finset ℝ) : Poly := ∏ i ∈ s, (X - C i)
def weight (s : Finset ℝ) (p : Poly) (x : ℝ) :=
  p.eval x / (prodP (s.erase x)).eval x

theorem prodP_factor {s : Finset ℝ} {i : ℝ} (hi : i ∈ s) :
    prodP s = (X - C i) * prodP (s.erase i) :=
  (Finset.mul_prod_erase _ (fun j => X - C j) hi).symm

theorem prodP_degree (s : Finset ℝ) : (prodP s).natDegree ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [prodP]
  | @insert a s ha ih =>
    have h : prodP (insert a s) = (X-C a) * prodP s := by rw [prodP,prod_insert ha]; rfl
    rw [h,card_insert_of_notMem ha]
    exact natDegree_mul_le.trans (by rw [natDegree_X_sub_C]; omega)

theorem prodP_ne {s : Finset ℝ} {x : ℝ} (hx : x ∉ s) :
    (prodP s).eval x ≠ 0 := by
  unfold prodP
  rw [eval_prod]
  apply prod_ne_zero_iff.mpr
  intro i hi
  rw [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr fun he => hx (he.symm ▸ hi)

theorem unique {s : Finset ℝ} {p : Poly} (hd : p.natDegree < s.card)
    (hz : ∀ x ∈ s, p.eval x = 0) : p = 0 := by
  by_contra hp
  have hi : s ⊆ p.roots.toFinset := fun x hx =>
    Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hz x hx))
  exact (not_le_of_gt hd) ((card_le_card hi).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)))

theorem representation {s : Finset ℝ} {p : Poly} (hd : p.natDegree < s.card) :
    p = ∑ i ∈ s, C (weight s p i) * prodP (s.erase i) := by
  apply sub_eq_zero.mp
  apply unique (s := s)
  · apply lt_of_le_of_lt (natDegree_sub_le _ _)
    refine max_lt hd ?_
    suffices (∑ i ∈ s, C (weight s p i) * prodP (s.erase i)).natDegree ≤ s.card-1 by omega
    apply natDegree_sum_le_of_forall_le
    intro i hi
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add, ← card_erase_of_mem hi]
    exact prodP_degree _
  intro x hx
  rw [eval_sub, eval_finsetSum, sum_eq_single_of_mem x hx]
  · rw [eval_mul,eval_C,weight,div_mul_cancel₀ _ (prodP_ne (notMem_erase _ _)),sub_self]
  intro i hi hix
  have hex : x ∈ s.erase i := mem_erase.mpr ⟨Ne.symm hix,hx⟩
  rw [prodP_factor hex]
  simp

theorem sparse_grid (a L : ℝ) (n : ℕ) (hL : 0 < L) :
    ∃ s : Finset ℝ, s.card = n+1 ∧
      (∀ x ∈ s, a < x ∧ x < a+L) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → L/(2*((n:ℝ)+1)) ≤ |x-y| := by
  let δ := L/(2*((n:ℝ)+1))
  have hδ : 0 < δ := by unfold δ; positivity
  let f (j : ℕ) := a + ((j:ℝ)+1)*δ
  have hstep (i j : ℕ) (hij : i < j) : δ ≤ f j - f i := by
    have h : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    unfold f
    linarith [mul_le_mul_of_nonneg_right h hδ.le]
  have hinc : StrictMono f := by
    intro i j hij
    have h := hstep i j hij
    linarith
  refine ⟨(range (n+1)).image f,by rw [card_image_of_injective _ hinc.injective,card_range],?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have h : (i:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast (mem_range.mp hi)
    have he : ((n:ℝ)+1)*δ = L/2 := by unfold δ; field_simp
    unfold f
    constructor
    · exact lt_add_of_pos_right _ (by positivity)
    · linarith [mul_le_mul_of_nonneg_right h hδ.le]
  intro x hx y hy hxy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rcases lt_or_gt_of_ne (show i ≠ j from fun h => hxy (congrArg f h)) with h|h
  · rw [abs_sub_comm]
    exact (hstep i j h).trans (le_abs_self _)
  · exact (hstep j i h).trans (le_abs_self _)

private theorem bineq {b y : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y) (j : ℕ) :
    b^(j+1) + ((j:ℝ)+1)*y*b^j ≤ (b+y)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    calc
      _ = b * (b^(j+1) + ((j:ℝ)+1)*y*b^j) + y*b^(j+1) := by ring
      _ ≤ b * (b+y)^(j+1) + y*(b+y)^(j+1) :=
        add_le_add (mul_le_mul_of_nonneg_left ih hb)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb (le_add_of_nonneg_right hy) _) hy)
      _ = _ := by ring

theorem iter_factor (a : ℝ) (p : Poly) (j : ℕ) :
    D^[j+1] ((X-C a)*p) = (X-C a)*D^[j+1] p + C ((j:ℝ)+1)*D^[j] p := by
  induction j with
  | zero => simp [derivative_mul,add_comm]
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,map_add,derivative_mul,derivative_C_mul]
    simp only [map_sub,derivative_X,derivative_C,sub_zero,one_mul,
      Function.iterate_succ_apply',Nat.cast_succ,map_add,map_one]
    ring

/-- Every factor that is differentiated can cost at most one reciprocal gap. -/
theorem far {s : Finset ℝ} {x δ : ℝ} (hδ : 0 < δ) (h : ∀ y ∈ s, δ ≤ |x-y|) (j : ℕ) :
    |(D^[j] (prodP s)).eval x| ≤ ((s.card:ℝ)/δ)^j * |(prodP s).eval x| := by
  induction s using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp
    | succ j =>
      rw [show prodP ∅ = 1 by simp [prodP],iterate_derivative_one (by omega)]
      simp
  | @insert i s hi ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hs : ∀ y ∈ s, δ ≤ |x-y| := fun y hy => h y (mem_insert_of_mem hy)
      have hg := h i (mem_insert_self i s)
      have he : prodP (insert i s) = (X-C i) * prodP s := by
        rw [prodP, prod_insert hi]; rfl
      rw [he,iter_factor,eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_mul,eval_C,
        eval_mul,eval_sub,eval_X,eval_C,abs_mul,card_insert_of_notMem hi,Nat.cast_succ]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < j + 1 by positivity)]
      let b := (s.card:ℝ)/δ
      let V := |(prodP s).eval x|
      calc
        _ ≤ |x-i| * (b^(j+1)*V) + ((j:ℝ)+1)*(b^j*V) :=
          add_le_add (mul_le_mul_of_nonneg_left (ih hs _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (ih hs _) (by positivity))
        _ ≤ |x-i| * (b^(j+1)*V) + ((j:ℝ)+1)*(b^j*V)*(|x-i|/δ) := by
          have hv : 0 ≤ V := abs_nonneg _
          have hb : 0 ≤ b := by unfold b; positivity
          exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) ((one_le_div hδ).mpr hg))
        _ = (b^(j+1) + ((j:ℝ)+1)*(1/δ)*b^j) * (|x-i| * V) := by ring
        _ ≤ (b+1/δ)^(j+1) * (|x-i| * V) :=
          mul_le_mul_of_nonneg_right (bineq (by unfold b; positivity) (by positivity) _)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = _ := by rw [show b + 1/δ = ((s.card:ℝ)+1)/δ from (add_div _ _ _).symm]

theorem far_bound {s : Finset ℝ} {x δ N : ℝ} (hδ : 0 < δ)
    (h : ∀ y ∈ s, δ ≤ |x-y|) (hs : (s.card : ℝ) ≤ N) (j : ℕ) :
    |(D^[j] (prodP s)).eval x| ≤ (N/δ)^j * |(prodP s).eval x| := by
  apply (far hδ h j).trans
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hs hδ.le) _) (abs_nonneg _)

private theorem off_diag {s : Finset ℝ} {x i δ : ℝ} (hδ : 0 < δ)
    (h : ∀ y ∈ s.erase x, δ ≤ |x-y|) (hx : x ∈ s) (hi : i ∈ s.erase x) (j : ℕ) :
    |(D^[j+1] (prodP (s.erase i))).eval x| ≤
    ((j:ℝ)+1)*((s.card:ℝ)/δ)^j * (|(prodP (s.erase x)).eval x|/δ) := by
  let q := (s.erase x).erase i
  have hx' : x ∈ s.erase i := mem_erase.mpr ⟨Ne.symm (mem_erase.mp hi).1,hx⟩
  have he : prodP (s.erase i) = (X-C x)*prodP q := by
    rw [prodP_factor hx', Finset.erase_right_comm]
  have he' : |(prodP q).eval x| ≤ |(prodP (s.erase x)).eval x|/δ := by
    rw [prodP_factor hi,eval_mul,eval_sub,eval_X,eval_C,abs_mul,le_div_iff₀ hδ,mul_comm]
    exact mul_le_mul_of_nonneg_right (h i hi) (abs_nonneg _)
  have hq : q ⊆ s.erase x := erase_subset _ _
  have hc : (q.card : ℝ) ≤ s.card := by
    exact_mod_cast card_le_card (hq.trans (erase_subset _ _))
  rw [he,iter_factor,eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,zero_add,
    eval_mul,eval_C,abs_mul,abs_of_pos (show (0:ℝ) < j+1 by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (far_bound hδ (fun y hy => h y (hq hy)) hc j).trans
    (mul_le_mul_of_nonneg_left he' (by positivity))

private theorem sum_derivative (s : Finset ℝ) (f : ℝ → Poly) (j : ℕ) :
    D^[j] (∑ i ∈ s, f i) = ∑ i ∈ s, D^[j] (f i) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [Function.iterate_succ_apply',map_sum]

theorem at_max {s : Finset ℝ} {p : Poly} {x δ : ℝ}
    (hd : p.natDegree < s.card) (hδ : 0 < δ)
    (h : ∀ y ∈ s.erase x, δ ≤ |x-y|) (hx : x ∈ s)
    (hmax : ∀ i ∈ s, |weight s p i| ≤ |weight s p x|) (j : ℕ) :
    |(D^[j] p).eval x| ≤ (2*((s.card:ℝ)/δ))^j * |p.eval x| := by
  have hnorm : |weight s p x| * |(prodP (s.erase x)).eval x| = |p.eval x| := by
    rw [← abs_mul,weight,div_mul_cancel₀ _ (prodP_ne (notMem_erase _ _))]
  cases j with
  | zero => simp
  | succ j =>
    let B := (s.card:ℝ)/δ
    have hB : 0 ≤ B := by unfold B; positivity
    let d (i : ℝ) := |weight s p i| * |(D^[j+1] (prodP (s.erase i))).eval x|
    have hsum : |(D^[j+1] p).eval x| ≤ ∑ i ∈ s, d i := by
      conv_lhs => rw [representation hd]
      rw [sum_derivative,eval_finsetSum]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      refine le_of_eq (sum_congr rfl fun i _ => ?_)
      rw [iterate_derivative_C_mul,eval_mul,eval_C,abs_mul]
    have hxs : d x ≤ B^(j+1) * |p.eval x| := by
      have hc : ((s.erase x).card:ℝ) ≤ s.card :=
        Nat.cast_le.mpr (card_le_card (erase_subset _ _))
      refine (mul_le_mul_of_nonneg_left (far_bound hδ h hc (j+1)) (abs_nonneg (weight s p x))).trans ?_
      rw [mul_left_comm, hnorm]
    have hsum' : (∑ i ∈ s.erase x, d i) ≤ ((j:ℝ)+1) * B^(j+1) * |p.eval x| := by
      let M := ((j:ℝ)+1)*B^j*(|p.eval x|/δ)
      have hM : 0 ≤ M := by unfold M; positivity
      calc
        _ ≤ ∑ _i ∈ s.erase x, M := by
          refine sum_le_sum fun i hi => ?_
          apply (mul_le_mul (hmax _ (mem_of_mem_erase hi)) (off_diag hδ h hx hi j)
            (abs_nonneg _) (abs_nonneg _)).trans
          unfold M B
          rw [← hnorm]
          exact le_of_eq (by ring)
        _ = ((s.erase x).card:ℝ)*M := by rw [sum_const,nsmul_eq_mul]
        _ ≤ (s.card:ℝ)*M :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _))) hM
        _ = _ := by unfold M B; ring
    rw [← Finset.sum_erase_add _ d hx] at hsum
    calc
      _ ≤ ((j:ℝ)+1)*B^(j+1)*|p.eval x| + B^(j+1)*|p.eval x| :=
        hsum.trans (add_le_add hsum' hxs)
      _ = (((j:ℝ)+1)+1)*B^(j+1)*|p.eval x| := by ring
      _ ≤ 2^(j+1)*B^(j+1)*|p.eval x| := by
        have hh : ((j:ℝ)+1)+1 ≤ 2^(j+1) := by
          exact_mod_cast (show j+1+1 ≤ 2^(j+1) from Nat.lt_two_pow_self)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) (abs_nonneg _)
      _ = _ := by rw [← mul_pow]


/-- A point with all derivative-to-value ratios controlled exponentially in
the derivative order and quadratically in the degree. The interval may lie
anywhere on the real axis. -/
theorem good_point {p : Poly} {n : ℕ} {a L : ℝ} (hp : p.natDegree ≤ n)
    (hn : p ≠ 0) (hL : 0 < L) :
    ∃ x, a < x ∧ x < a + L ∧ p.eval x ≠ 0 ∧
      ∀ j : ℕ, |(D^[j] p).eval x| ≤ (4*((n:ℝ)+1)^2/L)^j * |p.eval x| := by
  obtain ⟨s,hs,hsin,hgap⟩ := sparse_grid a L n hL
  have hne : s.Nonempty := card_pos.mp (by omega)
  have hd : p.natDegree < s.card := by omega
  obtain ⟨x,hx,hmax⟩ := s.exists_max_image (fun i => |weight s p i|) hne
  refine ⟨x,(hsin x hx).1,(hsin x hx).2,?_,?_⟩
  · intro hz
    apply hn
    apply unique hd
    intro y hy
    have ht := hmax y hy
    have hw : weight s p x = 0 := by rw [weight,hz,zero_div]
    rw [hw,abs_zero,abs_nonpos_iff,weight] at ht
    exact (div_eq_zero_iff.mp ht).resolve_right (prodP_ne (notMem_erase _ _))
  · intro j
    have ha := at_max hd (show 0 < L/(2*((n:ℝ)+1)) by positivity)
      (fun y hy => hgap x hx y (mem_of_mem_erase hy) (Ne.symm (mem_erase.mp hy).1)) hx hmax j
    rw [hs,Nat.cast_add,Nat.cast_one,
      show 2 * (((n:ℝ)+1)/(L/(2*((n:ℝ)+1)))) = 4*((n:ℝ)+1)^2/L by field_simp; ring] at ha
    exact ha

private theorem geometric (n : ℕ) : ∑ j ∈ range n, (1/4:ℝ)^(j+1) ≤ 1/2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ (1/4:ℝ) (_+1)]
    rw [← sum_mul]
    norm_num
    linarith

/-- The same point avoids all zeros during a time strip of length O(M⁻²). -/
theorem stable {p : Poly} {x M t : ℝ}
    (h : ∀ j : ℕ, |(D^[j] p).eval x| ≤ M^j * |p.eval x|)
    (ht : 0 ≤ t) (hM : t/2 * M^2 ≤ 1/4) :
    |p.eval x|/2 ≤ |(W t p).eval x| := by
  have hsum : |(W t p).eval x - p.eval x| ≤ 1/2 * |p.eval x| := by
    rw [W,heat,eval_finsetSum,sum_range_succ']
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,map_one,
      Nat.mul_zero,Function.iterate_zero_apply,one_mul,add_sub_cancel_right]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ range p.natDegree, (1/4:ℝ)^(j+1)*|p.eval x| := by
        apply sum_le_sum
        intro j _
        let k := j+1
        have hk : (1:ℝ) ≤ (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
        rw [eval_mul,eval_C,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (t/2)^k/(k.factorial:ℝ))]
        calc
          _ ≤ (t/2)^k * (M^(2*k)*|p.eval x|) :=
            mul_le_mul (div_le_self (by positivity) hk) (h (2*k)) (abs_nonneg _) (by positivity)
          _ = (t/2*M^2)^k * |p.eval x| := by rw [pow_mul,mul_pow,mul_assoc]
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hM k) (abs_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (geometric _) (abs_nonneg _)
  have ht' := abs_sub_abs_le_abs_sub (p.eval x) ((W t p).eval x)
  rw [abs_sub_comm] at ht'
  linarith

theorem clear_line {p : Poly} {n : ℕ} {A a L h : ℝ} (hp : p.natDegree ≤ n)
    (hn : p ≠ 0) (hL : 0 < L) (hstep : h * (4*((n:ℝ)+1)^2/L)^2 ≤ 1/4) :
    ∃ x, a < x ∧ x < a + L ∧ ∀ t, A ≤ t → t ≤ A+2*h → (W t p).eval x ≠ 0 := by
  have hd : (W A p).natDegree ≤ n := (MixedTime.heat_top p A p.natDegree).1.trans hp
  obtain ⟨x,ha,hb,hx,hdx⟩ := good_point (a := a) hd (MixedTime.W_ne_zero hn A) hL
  refine ⟨x,ha,hb,?_⟩
  intro t ht hu
  have hm := stable hdx (sub_nonneg.mpr ht)
    ((mul_le_mul_of_nonneg_right (show (t-A)/2 ≤ h by linarith) (sq_nonneg _)).trans hstep)
  rw [W_comp,sub_add_cancel] at hm
  have hx' := abs_pos.mpr hx
  exact abs_pos.mp (by linarith)

#print axioms GMM.Cuts.clear_line
end GMM.Cuts
end
end PartVertical

section PartSelector
noncomputable section
namespace GMM.Branch
open Polynomial Finset GMM.Interpolation GMM.MixedTime
local notation "Poly" => Polynomial ℝ
local notation "D" => (Polynomial.derivative (R := ℝ) : Poly → Poly)

/-- One of the open gaps cut out by S has at least the average length.
Points outside the interval and at its boundary are permitted. -/
theorem long_gap (S : Finset ℝ) (a b : ℝ) (hab : a < b) :
    ∃ l r : ℝ, a ≤ l ∧ l < r ∧ r ≤ b ∧ (∀ u ∈ Set.Ioo l r, u ∉ S) ∧
      b - a ≤ ((S.card:ℝ)+1)*(r-l) := by
  classical
  suffices ∀ m : ℕ, ∀ T : Finset ℝ, T.card ≤ m → ∀ y : ℝ, a < y →
      ∃ l r : ℝ, a ≤ l ∧ l < r ∧ r ≤ y ∧ (∀ u ∈ Set.Ioo l r, u ∉ T) ∧
        y - a ≤ ((m:ℝ)+1)*(r-l) from this S.card S le_rfl b hab
  intro m
  induction m with
  | zero =>
    intro T hT y hy
    have he : T = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨a,y,le_rfl,hy,le_rfl,by simp [he],by simp⟩
  | succ m ih =>
    intro T hT y hy
    let U := T.filter (fun t => t ∈ Set.Ioo a y)
    by_cases hU : U.Nonempty
    · obtain ⟨z,hz,hmax⟩ := U.exists_max_image id hU
      have hzt := (mem_filter.mp hz).1
      have hzy := (mem_filter.mp hz).2
      have hlast (u : ℝ) (hu : u ∈ Set.Ioo z y) : u ∉ T :=
        fun huT => (not_le_of_gt hu.1)
          (hmax u (mem_filter.mpr ⟨huT,hzy.1.trans hu.1,hu.2⟩))
      have hcard : (T.erase z).card ≤ m := by
        rw [Finset.card_erase_of_mem hzt]
        omega
      obtain ⟨l,r,hal,hlr,hrz,gap,hbound⟩ := ih _ hcard z hzy.1
      by_cases hw : y-z ≤ r-l
      · refine ⟨l,r,hal,hlr,hrz.trans hzy.2.le,?_,?_⟩
        · intro u hu hut
          exact gap u hu (mem_erase.mpr ⟨(hu.2.trans_le hrz).ne,hut⟩)
        · push_cast
          linarith
      · refine ⟨z,y,hzy.1.le,hzy.2,le_rfl,hlast,?_⟩
        push_cast
        linarith [mul_le_mul_of_nonneg_left (not_le.mp hw).le
          (show (0:ℝ) ≤ m+1 by positivity)]
    · refine ⟨a,y,le_rfl,hy,le_rfl,fun u hu hut => hU ⟨u,mem_filter.mpr ⟨hut,hu⟩⟩,?_⟩
      exact le_mul_of_one_le_left (sub_nonneg.mpr hy.le) (le_add_of_nonneg_left (Nat.cast_nonneg _))

/-- The algebraic decomposition needed for the quantitative lemma.
On each open piece, one witness of a small critical value is sufficient
to select such a smooth branch on the entire piece. -/
def Decomposition (p : Poly) (n : ℕ) (K η h : ℝ) : Prop :=
  ∀ a : ℝ, -2 ≤ a → a+h ≤ 2 →
    ∃ S : Finset ℝ, (S.card:ℝ)+1 ≤ K * (n:ℝ)^3 ∧
      ∀ l r, a ≤ l → l < r → r ≤ a+h → (∀ u ∈ Set.Ioo l r, u ∉ S) →
      ∀ u ∈ Set.Ioo l r, ∀ z : ℝ, |z| ≤ 2 → (D (W u p)).eval z = 0 →
      |(W u p).eval z| ≤ η → ∃ x v, Critical p l r η n x v

def Oscillation (p : Poly) (n : ℕ) (η : ℝ) : Prop :=
  ∀ l r : ℝ, l < r → ∀ x v, Critical p l r η n x v →
    ∀ u ∈ Set.Ioo l r, ∀ w ∈ Set.Ioo l r, |x u - x w| ≤ variation n (r-l)

theorem timeSelector_of_osc {p : Poly} {n : ℕ} {K η h : ℝ}
    (hd : p.natDegree = n) (hn : 1 ≤ n) (hc : coeffNorm p = 1)
    (hK : 1 ≤ K) (hh : 0 < h) (hη : 0 ≤ η) (hsmall : η ≤ (Real.sqrt h / (100*K*n)^6)^n)
    (decomp : Decomposition p n K η h) (osc : Oscillation p n η) :
    TimeSelector p η h := by
  intro T a ha hb
  obtain ⟨S,hsize,hpiece⟩ := decomp a ha hb
  obtain ⟨l,r,hal,hlr,hr,gap,hbnd⟩ := long_gap S a (a+h) (by linarith)
  obtain ⟨l',r',hll,hlt,hrr,gap',_⟩ := long_gap T l r hlr
  obtain ⟨u,hl,hu⟩ := exists_between hlt
  have hul : l < u := hll.trans_lt hl
  have hur : u < r := hu.trans_le hrr
  refine ⟨u,hal.trans_lt hul,hur.trans_le hr,gap' _ ⟨hl,hu⟩,?_⟩
  intro z hz hz'
  by_contra hbad
  obtain ⟨x,v,crit⟩ := hpiece l r hal hlr hr gap u ⟨hul,hur⟩ z hz hz' (le_of_not_gt hbad)
  have hlen : h ≤ K * (n:ℝ)^3 * (r-l) := by
    rw [show a+h-a = h by ring] at hbnd
    exact hbnd.trans (mul_le_mul_of_nonneg_right hsize (sub_nonneg.mpr hlr.le))
  exact no_small_branch crit hd.le hn hc (ha.trans hal) hlr (hr.trans hb) hK hh hlen hη
    hsmall (osc l r hlr x v crit)


/-- A continuous critical point cannot cross a vertical segment on which
the spatial derivative never vanishes. -/
theorem oscillation {p : Poly} {n : ℕ} {η : ℝ} (hd : p.natDegree = n)
    (hn : 1 ≤ n) : Oscillation p n η := by
  intro l r hlr x v crit
  have hder : D p ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hdeg : (D p).natDegree ≤ n-1 := (natDegree_derivative_le _).trans (by omega)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hℓ := sub_pos.mpr hlr
  have hlen : 0 < variation n (r-l) := by unfold variation; positivity
  have hstep : (r-l) * (4*((↑(n-1 : ℕ):ℝ)+1)^2/variation n (r-l))^2 ≤ 1/4 := by
    unfold variation
    rw [Nat.cast_sub hn,Nat.cast_one,sub_add_cancel,div_pow,
        mul_pow (8 * (n:ℝ)^2) (Real.sqrt (r-l)), Real.sq_sqrt hℓ.le]
    field_simp
    ring_nf
    norm_num
  have bound (a : ℝ) (ha : a ∈ Set.Ioo l r) (b : ℝ) (hb : b ∈ Set.Ioo l r) :
      x b - x a ≤ variation n (r-l) := by
    by_contra! h
    obtain ⟨z,hz,hz',hclear⟩ :=
      Cuts.clear_line (a := x a) (A := l) hdeg hder hlen hstep
    have hzb : z < x b := by linarith
    have hc (i j : ℝ) (hi : i ∈ Set.Ioo l r) (hj : j ∈ Set.Ioo l r) :
        ContinuousOn x (Set.Icc i j) := by
      intro t ht
      exact (crit.deriv t ⟨hi.1.trans_le ht.1,ht.2.trans_lt hj.2⟩).continuousAt.continuousWithinAt
    have hzroot : ∃ t ∈ Set.Ioo l r, x t = z := by
      rcases le_total a b with hab|hba
      · obtain ⟨t,ht,hzt⟩ := intermediate_value_Icc hab (hc _ _ ha hb) ⟨hz.le,hzb.le⟩
        exact ⟨t,⟨ha.1.trans_le ht.1,ht.2.trans_lt hb.2⟩,hzt⟩
      · obtain ⟨t,ht,hzt⟩ := intermediate_value_Icc' hba (hc _ _ hb ha) ⟨hz.le,hzb.le⟩
        exact ⟨t,⟨hb.1.trans_le ht.1,ht.2.trans_lt ha.2⟩,hzt⟩
    obtain ⟨t,ht,hzt⟩ := hzroot
    apply hclear t ht.1.le (by linarith [ht.2])
    rw [← derivative_W,← hzt]
    exact crit.root _ ht
  intro u hu w hw
  exact abs_le.mpr ⟨by linarith [bound u hu w hw],bound w hw u hu⟩

/-- The only remaining input for time selection here is the bounded
algebraic decomposition of the critical curves. -/
theorem timeSelector {p : Poly} {n : ℕ} {K η h : ℝ}
    (hd : p.natDegree = n) (hn : 1 ≤ n) (hc : coeffNorm p = 1)
    (hK : 1 ≤ K) (hh : 0 < h) (hη : 0 ≤ η) (hsmall : η ≤ (Real.sqrt h / (100*K*n)^6)^n)
    (decomp : Decomposition p n K η h) :
    TimeSelector p η h :=
  timeSelector_of_osc hd hn hc hK hh hη hsmall decomp (oscillation hd hn)

#print axioms GMM.Branch.oscillation
#print axioms GMM.Branch.timeSelector
end GMM.Branch
end
end PartSelector

section PartSignTests
noncomputable section
namespace GMM.Branch
open Polynomial Finset GMM.Interpolation GMM.MixedTime
open scoped Topology
local notation "Poly" => Polynomial ℝ
local notation "D" => (Polynomial.derivative (R := ℝ) : Poly → Poly)

/-- On the open interval the function vanishes identically or never
vanishes. This is the elementary sign test supplied by elimination. -/
def ZeroTest (l r : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ioo l r, f t = 0) ∨ (∀ t ∈ Set.Ioo l r, f t ≠ 0)

variable {l r : ℝ} {f g : ℝ → ℝ}

private theorem subinterval {a b : ℝ} (ha : a ∈ Set.Ioo l r) (hb : b ∈ Set.Ioo l r) :
    Set.Icc a b ⊆ Set.Ioo l r :=
  fun _ ht => ⟨ha.1.trans_le ht.1,ht.2.trans_lt hb.2⟩

theorem ZeroTest.propagate (test : ZeroTest l r f) (hc : ContinuousOn f (Set.Ioo l r))
    {a : ℝ} (ha : a ∈ Set.Ioo l r) (h : f a ≤ 0) :
    ∀ t ∈ Set.Ioo l r, f t ≤ 0 := by
  rcases test with test|test
  · exact fun t ht => (test _ ht).le
  intro t ht
  by_contra! hp
  rcases le_total a t with hat|hta
  · obtain ⟨u,hu,he⟩ := intermediate_value_Icc hat (hc.mono (subinterval ha ht)) ⟨h,hp.le⟩
    exact test u (subinterval ha ht hu) he
  · obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hta (hc.mono (subinterval ht ha)) ⟨h,hp.le⟩
    exact test u (subinterval ht ha hu) he

theorem ZeroTest.pull {w : ℝ → ℝ} (test : ZeroTest l r g)
    (hw : ∀ t ∈ Set.Ioo l r, w t ≠ 0)
    (he : ∀ t ∈ Set.Ioo l r, w t * f t = g t) :
    ZeroTest l r f := by
  rcases test with h|h
  · exact Or.inl fun t ht => (mul_eq_zero.mp ((he t ht).trans (h t ht))).resolve_left (hw t ht)
  · exact Or.inr fun t ht hzero => h t ht (by rw [← he t ht,hzero,mul_zero])

private theorem nearby_zero (h : ∀ t ∈ Set.Ioo l r, f t = 0)
    {u v : ℝ} (hu : u ∈ Set.Ioo l r) (hd : HasDerivAt f v u) : v = 0 := by
  apply hd.unique
  apply (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
  exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun t ht => h t ht

theorem ZeroTest.ordered (test : ZeroTest l r g) (hc : ContinuousOn g (Set.Ioo l r))
    (hd : ∀ t ∈ Set.Ioo l r, HasDerivAt f (g t) t) : Ordered (Set.Ioo l r) f := by
  have secant {a b : ℝ} (ha : a ∈ Set.Ioo l r) (hb : b ∈ Set.Ioo l r) (hab : a < b) :
      ∃ u ∈ Set.Ioo l r, g u = (f b - f a)/(b-a) := by
    have hsub := subinterval ha hb
    obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f g hab
      (fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => hd t (hsub (Set.Ioo_subset_Icc_self ht)))
    exact ⟨u,hsub (Set.Ioo_subset_Icc_self hu),he⟩
  by_cases he : ∃ u ∈ Set.Ioo l r, g u ≤ 0
  · obtain ⟨u,hu,h⟩ := he
    right
    intro a ha b hb hab
    rcases hab.eq_or_lt with rfl|hab
    · exact le_rfl
    obtain ⟨c,hc',hsec⟩ := secant ha hb hab
    have hneg := test.propagate hc hu h c hc'
    rw [hsec,div_le_iff₀ (sub_pos.mpr hab),zero_mul] at hneg
    exact sub_nonpos.mp hneg
  · left
    intro a ha b hb hab
    rcases hab.eq_or_lt with rfl|hab
    · exact le_rfl
    obtain ⟨c,hc',hsec⟩ := secant ha hb hab
    have hpos : 0 < g c := lt_of_not_ge fun h => he ⟨c,hc',h⟩
    rw [hsec,lt_div_iff₀ (sub_pos.mpr hab),zero_mul] at hpos
    exact (sub_pos.mp hpos).le

/-- A smooth branch of a spatially simple zero of the first derivative. -/
structure Smooth (p : Poly) (l r : ℝ) (x v w : ℝ → ℝ) : Prop where
  root : ∀ t ∈ Set.Ioo l r, jet p x 1 t = 0
  simple : ∀ t ∈ Set.Ioo l r, jet p x 2 t ≠ 0
  dx : ∀ t ∈ Set.Ioo l r, HasDerivAt x (v t) t
  dv : ∀ t ∈ Set.Ioo l r, HasDerivAt v (w t) t
  cont : ContinuousOn w (Set.Ioo l r)

def second (p : Poly) (x v w : ℝ → ℝ) (j : ℕ) (t : ℝ) :=
  jet p x (j+4) t / 4 + v t * jet p x (j+3) t +
    (v t)^2 * jet p x (j+2) t + w t * jet p x (j+1) t

/-- The acceleration numerator and the numerator for the second time
derivative of jet j are polynomials in the jet entries. -/
def accelNum (q : ℕ → ℝ) := -q 5 * (q 2)^2 + 2*q 2*q 3*q 4 - (q 3)^3
def jetNum (q : ℕ → ℝ) (j : ℕ) :=
  (q 2)^3*q (j+4) - 2*(q 2)^2*q 3*q (j+3) +
    q 2*(q 3)^2*q (j+2) + accelNum q*q (j+1)

variable {p : Poly} {x v w : ℝ → ℝ}

theorem Smooth.rate_deriv (s : Smooth p l r x v w) (j : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo l r) : HasDerivAt (rate p x v j) (second p x v w j t) t := by
  have hd (i : ℕ) := jet_deriv p x v (s.dx t ht) i
  unfold rate
  convert ((hd (j+2)).div_const 2).add ((s.dv t ht).mul (hd (j+1))) using 1
  unfold rate second
  ring

theorem Smooth.numerators (s : Smooth p l r x v w) {t : ℝ}
    (ht : t ∈ Set.Ioo l r) :
    let q := fun i => jet p x i t
    4*(q 2)^3*w t = accelNum q ∧
    ∀ j, 4*(q 2)^3*second p x v w j t = jetNum q j := by
  let q := fun i => jet p x i t
  have hz (u : ℝ) (hu : u ∈ Set.Ioo l r) : rate p x v 1 u = 0 :=
    nearby_zero s.root hu (jet_deriv p x v (s.dx u hu) 1)
  have hv : q 3 / 2 + v t * q 2 = 0 := hz t ht
  have hw : q 5/4 + v t*q 4 + (v t)^2*q 3 + w t*q 2 = 0 :=
    nearby_zero hz ht (s.rate_deriv 1 ht)
  have ha : 4*(q 2)^3*w t = accelNum q := by
    unfold accelNum
    linear_combination 4*(q 2)^2*hw +
      (-4*q 2*q 4 - 4*v t*q 2*q 3 + 2*(q 3)^2)*hv
  refine ⟨ha,?_⟩
  intro j
  change 4*(q 2)^3*(q (j+4)/4 + v t*q (j+3) +
    (v t)^2*q (j+2) + w t*q (j+1)) = jetNum q j
  unfold jetNum
  linear_combination q (j+1)*ha +
    (4*(q 2)^2*q (j+3) + (4*v t*q 2 - 2*q 3)*q 2*q (j+2))*hv

/-- Four boundary tests, the numerator for spatial acceleration, and
one second-derivative numerator per jet. -/
def test (p : Poly) (η : ℝ) (x : ℝ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  let q := fun i => jet p x i t
  match j with
  | 0 => x t - 2
  | 1 => -x t - 2
  | 2 => q 0 - η
  | 3 => -q 0 - η
  | 4 => accelNum q
  | i+5 => jetNum q i

private theorem within_bound {η t : ℝ} (ht : t ∈ Set.Ioo l r) (hc : ContinuousOn f (Set.Ioo l r))
    (h : |f t| ≤ η) (h₁ : ZeroTest l r (fun u => f u - η))
    (h₂ : ZeroTest l r (fun u => -f u - η)) :
    ∀ u ∈ Set.Ioo l r, |f u| ≤ η := by
  have hr := h₁.propagate (hc.sub continuousOn_const) ht (sub_nonpos.mpr (abs_le.mp h).2)
  have hl := h₂.propagate (hc.neg.sub continuousOn_const) ht
    (sub_nonpos.mpr (neg_le.mpr (abs_le.mp h).1))
  intro u hu
  exact abs_le.mpr ⟨by linarith [hl u hu], by linarith [hr u hu]⟩

theorem Smooth.critical {t η : ℝ} {n : ℕ} (s : Smooth p l r x v w)
    (ht : t ∈ Set.Ioo l r) (hx : |x t| ≤ 2) (hy : |jet p x 0 t| ≤ η)
    (tests : ∀ i < n+5, ZeroTest l r (test p η x i)) :
    Critical p l r η n x v := by
  have hx' : ContinuousOn x (Set.Ioo l r) :=
    fun u hu => (s.dx _ hu).continuousAt.continuousWithinAt
  have hv : ContinuousOn v (Set.Ioo l r) :=
    fun u hu => (s.dv _ hu).continuousAt.continuousWithinAt
  have hj (j : ℕ) : ContinuousOn (jet p x j) (Set.Ioo l r) :=
    fun u hu => (jet_deriv p x v (s.dx _ hu) j).continuousAt.continuousWithinAt
  have hnz (u : ℝ) (hu : u ∈ Set.Ioo l r) : 4 * (jet p x 2 u)^3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (s.simple _ hu))
  have hz : ZeroTest l r w :=
    (tests 4 (by omega)).pull hnz (fun u hu => (s.numerators hu).1)
  have ho : Ordered (Set.Ioo l r) v := hz.ordered s.cont s.dv
  refine ⟨s.dx,ho,within_bound ht hx' hx (tests 0 (by omega)) (tests 1 (by omega)),
    within_bound ht (hj 0) hy (tests 2 (by omega)) (tests 3 (by omega)),s.root,?_⟩
  intro j hj'
  have hsec : ZeroTest l r (second p x v w j) :=
    (tests (j+5) (by omega)).pull hnz (fun u hu => (s.numerators hu).2 j)
  apply hsec.ordered _ (fun _ hu => s.rate_deriv j hu)
  exact ((((hj (j+4)).div_const 4).add (hv.mul (hj (j+3)))).add
    ((hv.pow 2).mul (hj (j+2)))).add (s.cont.mul (hj (j+1)))

/-- The only inputs required from real algebraic geometry are smooth
continuation on intervals avoiding the first exceptional set and an
intersection bound for each explicit scalar test. Both allow exceptional
times to be shared between branches and to depend on the polynomial. -/
def SignTests (p : Poly) (n : ℕ) (K η h : ℝ) : Prop :=
  ∀ a : ℝ, -2 ≤ a → a+h ≤ 2 → ∃ S : ℕ → Finset ℝ,
    (∀ i < n+6, ((S i).card:ℝ) ≤ K * (n:ℝ)^2) ∧
    (∀ l r, a ≤ l → l < r → r ≤ a+h →
      (∀ u ∈ Set.Ioo l r, u ∉ S 0) →
      ∀ u ∈ Set.Ioo l r, ∀ z : ℝ, (D (W u p)).eval z = 0 →
      ∃ x v w, x u = z ∧ Smooth p l r x v w) ∧
    (∀ i < n+5, ∀ l r, a ≤ l → l < r → r ≤ a+h →
      (∀ u ∈ Set.Ioo l r, u ∉ S (i+1)) →
      ∀ x v w, Smooth p l r x v w → ZeroTest l r (test p η x i))

theorem SignTests.decomposition {n : ℕ} {K η h : ℝ} (hyp : SignTests p n K η h)
    (hn : 1 ≤ n) (hK : 1 ≤ K) : Decomposition p n (10*K) η h := by
  classical
  intro a ha hb
  obtain ⟨S,hsize,hs,hz⟩ := hyp a ha hb
  let U := (Finset.range (n+6)).biUnion S
  refine ⟨U,?_,?_⟩
  · have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hcard : (U.card:ℝ) ≤ ∑ i ∈ Finset.range (n+6), ((S i).card:ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := Finset.range (n+6)) (t := S))
    have hsum := hcard.trans (Finset.sum_le_sum fun i hi => hsize i (mem_range.mp hi))
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
    push_cast at hsum
    have hk' : 1 ≤ K * (n:ℝ)^2 := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hn')
    have hscale := mul_le_mul_of_nonneg_right hn' (show 0 ≤ K * (n:ℝ)^2 by positivity)
    linarith
  · intro l r hal hlr hr hfree t ht z hx hzero hy
    have hf (i : ℕ) (hi : i < n+6) (u : ℝ) (hu : u ∈ Set.Ioo l r) : u ∉ S i :=
      fun hu' => hfree u hu (mem_biUnion.mpr ⟨i,mem_range.mpr hi,hu'⟩)
    obtain ⟨x,v,w,hxt,sm⟩ := hs l r hal hlr hr (hf 0 (by omega)) t ht z hzero
    subst z
    exact ⟨x,v,sm.critical ht hx hy fun i hi =>
      hz i hi l r hal hlr hr (hf (i+1) (by omega)) x v w sm⟩

#print axioms GMM.Branch.SignTests.decomposition
end GMM.Branch
end
end PartSignTests

section PartJetBox
noncomputable section
namespace GMM.Branch
open Polynomial Finset GMM.Interpolation
local notation "Poly" => Polynomial ℝ
local notation "Bi" => Polynomial (Polynomial ℝ)
local notation "D" => (Polynomial.derivative (R := ℝ) : Poly → Poly)

/-- The outer variable is space and the inner variable is time. -/
def Bideg (f : Bi) (d e : ℕ) : Prop :=
  f.natDegree ≤ d ∧ ∀ i, (f.coeff i).natDegree ≤ e

namespace Bideg
variable {f g : Bi} {d e a b : ℕ}

theorem mono (hf : Bideg f d e) (ha : d ≤ a) (hb : e ≤ b) : Bideg f a b :=
  ⟨hf.1.trans ha,fun i => (hf.2 i).trans hb⟩

theorem add (hf : Bideg f d e) (hg : Bideg g d e) : Bideg (f+g) d e := by
  refine ⟨(natDegree_add_le _ _).trans (max_le hf.1 hg.1), fun i => ?_⟩
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le (hf.2 i) (hg.2 i))

theorem neg (hf : Bideg f d e) : Bideg (-f) d e := by
  simpa [Bideg] using hf

theorem sub (hf : Bideg f d e) (hg : Bideg g d e) : Bideg (f-g) d e := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mul (hf : Bideg f d e) (hg : Bideg g a b) : Bideg (f*g) (d+a) (e+b) := by
  refine ⟨natDegree_mul_le_of_le hf.1 hg.1, fun i => ?_⟩
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  exact fun _ _ => natDegree_mul_le_of_le (hf.2 _) (hg.2 _)

theorem pow (hf : Bideg f d e) (k : ℕ) : Bideg (f^k) (k*d) (k*e) := by
  induction k with
  | zero =>
    simp only [pow_zero,zero_mul]
    refine ⟨by simp,fun i => ?_⟩
    rw [coeff_one]
    split <;> simp
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul,Nat.succ_mul]
    exact ih.mul hf

theorem const (z : Poly) (hz : z.natDegree ≤ e) : Bideg (C z) d e := by
  refine ⟨by simp,fun i => ?_⟩
  rw [coeff_C]
  split
  · exact hz
  · simp

theorem real (z : ℝ) : Bideg (C (C z)) d e := const _ (by simp)

theorem variableX (hd : 1 ≤ d) : Bideg X d e := by
  refine ⟨by simpa using hd,fun i => ?_⟩
  rw [coeff_X]
  split <;> simp

theorem sums {ι : Type} (s : Finset ι) (f : ι → Bi) (h : ∀ i ∈ s, Bideg (f i) d e) :
    Bideg (∑ i ∈ s, f i) d e := by
  refine ⟨natDegree_sum_le_of_forall_le s f (fun i hi => (h i hi).1),fun j => ?_⟩
  rw [finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ (fun i hi => (h i hi).2 j)
end Bideg

def flow (p : Poly) : Bi :=
  ∑ i ∈ range (p.natDegree+1),
    C ((X : Poly)^i * C ((1/2:ℝ)^i / (i.factorial:ℝ))) * (D^[2*i] p).map C

theorem flow_spec (p : Poly) (t : ℝ) : (flow p).map (evalRingHom t) = W t p := by
  have hid : (evalRingHom t).comp (C : ℝ →+* Poly) = RingHom.id ℝ := by
    ext z
    exact eval_C
  unfold flow W heat
  rw [Polynomial.map_sum]
  apply sum_congr rfl
  intro i _
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, hid, Polynomial.map_id]
  change C (eval t _) * _ = _
  rw [eval_mul,eval_pow,eval_X,eval_C,show t^i * ((1/2:ℝ)^i / (i.factorial:ℝ)) =
      (t/2)^i / (i.factorial:ℝ) by rw [← mul_div_assoc, ← mul_pow]; ring_nf]

theorem iterdeg (p : Poly) (i : ℕ) : (D^[i] p).natDegree ≤ p.natDegree := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',natDegree_derivative]
    omega

theorem flow_deg (p : Poly) : Bideg (flow p) p.natDegree p.natDegree := by
  apply Bideg.sums
  intro i hi
  have hi' : i ≤ p.natDegree := Nat.le_of_lt_succ (mem_range.mp hi)
  have hl : Bideg (C ((X : Poly)^i * C ((1/2:ℝ)^i / (i.factorial:ℝ)))) 0 p.natDegree :=
    Bideg.const _ (natDegree_mul_le.trans (by simpa using hi'))
  have hr : Bideg ((D^[2*i] p).map C) p.natDegree 0 :=
    ⟨natDegree_map_le.trans (iterdeg p _),by intro j; rw [coeff_map]; simp⟩
  simpa only [zero_add,add_zero] using hl.mul hr

theorem flow_degree (p : Poly) : (flow p).natDegree = p.natDegree := by
  refine le_antisymm (flow_deg p).1 ?_
  have h : ((flow p).map (evalRingHom 0)).natDegree ≤ (flow p).natDegree := natDegree_map_le
  simpa only [flow_spec,W_zero] using h

def atPair (t x : ℝ) : Bi →+* ℝ :=
  (evalRingHom x).comp (Polynomial.mapRingHom (evalRingHom t))

@[simp] theorem atPair_C (t x z : ℝ) : atPair t x (C (C z)) = z := by
  change eval x ((C (C z)).map (evalRingHom t)) = _
  rw [Polynomial.map_C,eval_C]
  exact eval_C

@[simp] theorem atPair_X (t x : ℝ) : atPair t x X = x := by
  change eval x (X.map (evalRingHom t)) = _
  rw [Polynomial.map_X,eval_X]

theorem atPair_jet (p : Poly) (x : ℝ → ℝ) (i : ℕ) (t : ℝ) :
    atPair t (x t) (flow (D^[i] p)) = jet p x i t := by
  change eval (x t) ((flow _).map (evalRingHom t)) = _
  rw [flow_spec,jet,iter_derivative_W]
end GMM.Branch
end
end PartJetBox

section PartTestPoly
noncomputable section
namespace GMM.Branch
open Polynomial GMM.Interpolation
local notation "Poly" => Polynomial ℝ
local notation "Bi" => Polynomial (Polynomial ℝ)
local notation "D" => (Polynomial.derivative (R := ℝ) : Poly → Poly)
def accP (q : ℕ → Bi) : Bi :=
  -q 5 * (q 2)^2 + C (C 2)*q 2*q 3*q 4 - (q 3)^3
def numP (q : ℕ → Bi) (j : ℕ) : Bi :=
  (q 2)^3*q (j+4) - C (C 2)*(q 2)^2*q 3*q (j+3) +
    q 2*(q 3)^2*q (j+2) + accP q*q (j+1)

def testPoly (p : Poly) (η : ℝ) (j : ℕ) : Bi :=
  let q := fun i => flow (D^[i] p)
  match j with
  | 0 => X - C (C 2)
  | 1 => -X - C (C 2)
  | 2 => q 0 - C (C η)
  | 3 => -q 0 - C (C η)
  | 4 => accP q
  | i+5 => numP q i

private theorem accP_bound {q : ℕ → Bi} {n : ℕ} (h : ∀ i, Bideg (q i) n n) :
    Bideg (accP q) (3*n) (3*n) := by
  have h2 : Bideg (C (C 2)) 0 0 := Bideg.real _
  exact ((((h 5).neg.mul ((h 2).pow 2)).mono (by omega) (by omega)).add
    ((((h2.mul (h 2)).mul (h 3)).mul (h 4)).mono (by omega) (by omega))).sub ((h 3).pow 3)

private theorem numP_bound {q : ℕ → Bi} {n : ℕ} (h : ∀ i, Bideg (q i) n n) (i : ℕ) :
    Bideg (numP q i) (4*n) (4*n) := by
  have h2 : Bideg (C (C 2)) 0 0 := Bideg.real _
  refine Bideg.add (Bideg.add (Bideg.sub ?_ ?_) ?_) ?_
  · exact (((h 2).pow 3).mul (h _)).mono (by omega) (by omega)
  · exact (((h2.mul ((h 2).pow 2)).mul (h 3)).mul (h _)).mono (by omega) (by omega)
  · exact (((h 2).mul ((h 3).pow 2)).mul (h _)).mono (by omega) (by omega)
  · exact ((accP_bound h).mul (h _)).mono (by omega) (by omega)

theorem testPoly_bound (p : Poly) (hp : 0 < p.natDegree) (η : ℝ) (i : ℕ) :
    Bideg (testPoly p η i) (4*p.natDegree) (4*p.natDegree) := by
  have hf (k : ℕ) : Bideg (flow (D^[k] p)) p.natDegree p.natDegree :=
    (flow_deg _).mono (iterdeg _ _) (iterdeg _ _)
  have hv : Bideg X (4*p.natDegree) (4*p.natDegree) := Bideg.variableX (by omega)
  have h0 := (hf 0).mono (show p.natDegree ≤ 4*p.natDegree by omega)
    (show p.natDegree ≤ 4*p.natDegree by omega)
  match i with
  | 0 => exact hv.sub (Bideg.real _)
  | 1 => exact hv.neg.sub (Bideg.real _)
  | 2 => exact h0.sub (Bideg.real _)
  | 3 => exact h0.neg.sub (Bideg.real _)
  | 4 => exact (accP_bound hf).mono (by omega) (by omega)
  | j+5 => exact numP_bound hf j

theorem testPoly_spec (p : Poly) (η : ℝ) (x : ℝ → ℝ) (i : ℕ) (t : ℝ) :
    atPair t (x t) (testPoly p η i) = test p η x i t := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | _+5 =>
    simp only [testPoly,test,numP,accP,jetNum,accelNum, _root_.map_sub, _root_.map_neg,
      _root_.map_pow, _root_.map_add, _root_.map_mul, atPair_X, atPair_C, atPair_jet]

theorem Smooth.test_cont {p : Poly} {l r : ℝ} {x v w : ℝ → ℝ} (s : Smooth p l r x v w)
    (η : ℝ) (i : ℕ) : ContinuousOn (test p η x i) (Set.Ioo l r) := by
  have hx : ContinuousOn x (Set.Ioo l r) :=
    fun _ ht => (s.dx _ ht).continuousAt.continuousWithinAt
  have hj (j : ℕ) : ContinuousOn (jet p x j) (Set.Ioo l r) :=
    fun _ ht => (jet_deriv p x v (s.dx _ ht) j).continuousAt.continuousWithinAt
  have ha : ContinuousOn (fun t => accelNum (fun k => jet p x k t)) (Set.Ioo l r) :=
    ((((hj 5).neg.mul ((hj 2).pow 2))).add
      (((continuousOn_const.mul (hj 2)).mul (hj 3)).mul (hj 4))).sub ((hj 3).pow 3)
  match i with
  | 0 => exact hx.sub continuousOn_const
  | 1 => exact hx.neg.sub continuousOn_const
  | 2 => exact (hj 0).sub continuousOn_const
  | 3 => exact (hj 0).neg.sub continuousOn_const
  | 4 => exact ha
  | j+5 =>
    exact (((((hj 2).pow 3).mul (hj (j+4))).sub
      (((continuousOn_const.mul ((hj 2).pow 2)).mul (hj 3)).mul (hj (j+3)))).add
        (((hj 2).mul ((hj 3).pow 2)).mul (hj (j+2)))).add (ha.mul (hj (j+1)))
end GMM.Branch
end
end PartTestPoly

section PartResultant
noncomputable section
namespace GMM.Branch
open Polynomial Finset
local notation "Poly" => Polynomial ℝ
local notation "Bi" => Polynomial (Polynomial ℝ)

def eval2 (F : Bi) (t x : ℝ) := (F.map (Polynomial.evalRingHom t)).eval x


private theorem sylvester_bound {F Q : Bi} {N : ℕ} (hF : F.natDegree ≤ N)
    (hfc : ∀ i, (F.coeff i).natDegree ≤ N)
    (hqc : ∀ i, (Q.coeff i).natDegree ≤ N) :
    (F.resultant Q F.natDegree N).natDegree ≤ 2*N^2 := by
  have entry (i j : Fin (F.natDegree + N)) :
      ((F.sylvester Q F.natDegree N) i j).natDegree ≤ N := by
    induction j using Fin.addCases
    · simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split
      · exact hqc _
      · simp
    · simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split
      · exact hfc _
      · simp
  rw [resultant, Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have hprod :
      (∏ i, (F.sylvester Q F.natDegree N) (σ i) i).natDegree ≤ 2*N^2 := by
    refine (natDegree_prod_le _ _).trans ?_
    refine (sum_le_sum (fun i _ => entry (σ i) i)).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith
  exact (natDegree_smul_le _ _).trans hprod

private theorem resultant_root {F Q : Bi} {N : ℕ} (hpos : 0 < N)
    (hQ : Q.natDegree ≤ N) {t x : ℝ} (hf : eval2 F t x = 0) (hq : eval2 Q t x = 0) :
    (F.resultant Q F.natDegree N).eval t = 0 := by
  obtain ⟨p,q,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant F Q le_rfl hQ
    (Or.inr hpos.ne')
  have e := congrArg (fun U => eval2 U t x) he
  unfold eval2 at hf hq e
  simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, hf, hq,
    zero_mul, add_zero, Polynomial.map_C, eval_C] at e
  exact e.symm

private def special (F : Bi) : Polynomial ℂ :=
  (F.map (evalRingHom (0:ℝ))).map Complex.ofRealHom

private theorem res_nonzero {F Q : Bi} {N : ℕ} (hQ : Q.natDegree ≤ N)
    (h0 : (F.map (evalRingHom (0:ℝ))).natDegree = F.natDegree)
    (hne : F.map (evalRingHom (0:ℝ)) ≠ 0)
    (avoid : ∀ z ∈ (special F).roots, (special Q).eval z ≠ 0) :
    F.resultant Q F.natDegree N ≠ 0 := by
  have hd : (special F).natDegree = F.natDegree := by
    rw [special,natDegree_map,h0]
  have hd' : (special Q).natDegree ≤ N :=
    natDegree_map_le.trans (natDegree_map_le.trans hQ)
  have hF : special F ≠ 0 := Polynomial.map_ne_zero hne
  have hr : (special F).resultant (special Q) F.natDegree N ≠ 0 := by
    rw [← hd, resultant_eq_prod_eval _ _ _ hd' (IsAlgClosed.splits _)]
    apply mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hF))
    intro hz
    obtain ⟨z,hz',he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
    exact avoid z hz' he
  intro h
  apply hr
  rw [special,special,resultant_map_map,resultant_map_map,h,map_zero,map_zero]

/-- Generic levels avoid common factors without a transversality assumption.
The two signs each cost at most the degree of a Sylvester determinant. -/
theorem resultant_bound {F Q : Bi} {N : ℕ} (hF : F.natDegree ≤ N) (hQ : Q.natDegree ≤ N)
    (hfc : ∀ i, (F.coeff i).natDegree ≤ N) (hqc : ∀ i, (Q.coeff i).natDegree ≤ N)
    (h0 : (F.map (evalRingHom (0:ℝ))).natDegree = F.natDegree)
    (hne : F.map (evalRingHom (0:ℝ)) ≠ 0) :
    ∀ b : ℝ, 0 < b → ∃ δ : ℝ, 0 < δ ∧ δ < b ∧ ∃ S : Finset ℝ, S.card ≤ 4*N^2 ∧
      ∀ t x, eval2 F t x = 0 → |eval2 Q t x| = δ → t ∈ S := by
  classical
  intro b hb
  by_cases hpos : 0 < N
  case neg =>
    have he := eq_C_of_natDegree_eq_zero (show F.natDegree = 0 by omega)
    have hc := eq_C_of_natDegree_eq_zero (show (F.coeff 0).natDegree = 0 by
      have := hfc 0
      omega)
    refine ⟨b/2, half_pos hb, half_lt_self hb, ∅, by simp, ?_⟩
    intro t x hf _
    exfalso
    apply hne
    rw [he, hc]
    rw [eval2, he, hc] at hf
    simp at hf
    simp [hf]
  let T := (special F).roots.toFinset.image (fun z => |((special Q).eval z).re|)
  obtain ⟨δ,hδ,havoid⟩ := (Set.Ioo_infinite hb).exists_notMem_finset T
  have key (a : ℝ) (ha : |a| = δ) : ∃ S : Finset ℝ, S.card ≤ 2*N^2 ∧
      ∀ t x, eval2 F t x = 0 → eval2 Q t x = a → t ∈ S := by
    let G : Bi := Q - C (C a)
    have hg : G.natDegree ≤ N := natDegree_sub_le _ _ |>.trans (max_le hQ (by simp))
    have hgc (i : ℕ) : (G.coeff i).natDegree ≤ N := by
      unfold G
      rw [coeff_sub]
      refine (natDegree_sub_le _ _).trans (max_le (hqc i) ?_)
      rw [coeff_C]
      split <;> simp
    have hne : F.resultant G F.natDegree N ≠ 0 := by
      apply res_nonzero hg h0 hne
      intro z hz he
      apply havoid
      refine mem_image.mpr ⟨z,Multiset.mem_toFinset.mpr hz,?_⟩
      simp only [special,G,Polynomial.map_sub,Polynomial.map_C,eval_sub,eval_C] at he
      rw [show evalRingHom (0:ℝ) (C a) = a from eval_C] at he
      have he' : (special Q).eval z = (a:ℂ) := sub_eq_zero.mp he
      rw [he',Complex.ofReal_re,ha]
    refine ⟨(F.resultant G F.natDegree N).roots.toFinset,
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (sylvester_bound hF hfc hgc)),?_⟩
    intro t x hf hq
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hne).mpr
    apply resultant_root hpos hg hf
    simp only [eval2,G,Polynomial.map_sub,Polynomial.map_C,eval_sub,eval_C]
    rw [show evalRingHom t (C a) = a from eval_C]
    exact sub_eq_zero.mpr hq
  obtain ⟨S,hS,h₁⟩ := key δ (abs_of_pos hδ.1)
  obtain ⟨U,hU,h₂⟩ := key (-δ) (by rw [abs_neg,abs_of_pos hδ.1])
  refine ⟨δ,hδ.1,hδ.2,S ∪ U,(card_union_le _ _).trans (by omega),?_⟩
  intro t x hf hq
  exact mem_union.mpr ((abs_eq hδ.1.le).mp hq |>.imp (h₁ t x hf) (h₂ t x hf))

end GMM.Branch
end
end PartResultant

section PartEliminate
noncomputable section
namespace GMM.Branch
open Filter Finset
open scoped Topology

/-! Eliminating persistent zero factors using nearby nonzero levels.
An exceptional time is approached by solutions at every sufficiently small
positive absolute level. Distinct exceptional times can be separated in
disjoint intervals. The uniform bound for nearby levels therefore bounds
their total number, with no assumptions about common polynomial factors. -/

def Transition (F Q : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ b : ℝ, 0 < b ∧ ∀ δ : ℝ, 0 < δ → δ < b →
    ∃ u : ℝ, |u-t| < ρ ∧ ∃ z, F u z = 0 ∧ |Q u z| = δ

private theorem uniform_radius (s : Finset ℝ) (P : ℝ → ℝ → Prop)
    (h : ∀ x ∈ s, ∃ b : ℝ, 0 < b ∧ ∀ d : ℝ, 0 < d → d < b → P x d) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ s, ∀ d : ℝ, 0 < d → d < b → P x d := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨b,hb,hr⟩ := ih (fun x hx => h x (mem_insert_of_mem hx))
    obtain ⟨c,hc,hs⟩ := h a (mem_insert_self _ _)
    refine ⟨min b c,lt_min hb hc,?_⟩
    intro x hx d hd hdb
    rcases mem_insert.mp hx with rfl|hx'
    · exact hs d hd (lt_min_iff.mp hdb).2
    · exact hr x hx' d hd (lt_min_iff.mp hdb).1

private theorem separation (s : Finset ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2*ρ < |x-y| := by
  let P := fun x d : ℝ => ∀ y ∈ s, x ≠ y → 2*d < |x-y|
  have hx (x : ℝ) : ∃ b : ℝ, 0 < b ∧ ∀ d : ℝ, 0 < d → d < b → P x d := by
    obtain ⟨b,hb,h⟩ := uniform_radius s (fun y d => x ≠ y → 2*d < |x-y|) (by
      intro y _
      by_cases he : x = y
      · exact ⟨1,one_pos,fun _ _ _ hne => False.elim (hne he)⟩
      · have hp := abs_pos.mpr (sub_ne_zero.mpr he)
        exact ⟨|x-y|/2,by positivity,fun _ _ hd _ => by linarith⟩)
    exact ⟨b,hb,fun d hd hdb y hy => h y hy d hd hdb⟩
  obtain ⟨b,hb,h⟩ := uniform_radius s P (fun x _ => hx x)
  exact ⟨b/2,by positivity,fun x hxs => h x hxs (b/2) (by positivity) (by linarith)⟩

def LevelCount (F Q : ℝ → ℝ → ℝ) (N : ℕ) : Prop :=
  ∀ b : ℝ, 0 < b → ∃ δ : ℝ, 0 < δ ∧ δ < b ∧ ∃ S : Finset ℝ,
    S.card ≤ N ∧ ∀ t x, F t x = 0 → |Q t x| = δ → t ∈ S

variable {F Q : ℝ → ℝ → ℝ} {N : ℕ}

theorem transition_bound (h : LevelCount F Q N) (s : Finset ℝ)
    (hs : ∀ x ∈ s, Transition F Q x) : s.card ≤ N := by
  classical
  obtain ⟨ρ,hρ,hsep⟩ := separation s
  obtain ⟨b,hb,hall⟩ := uniform_radius s
    (fun x δ => ∃ u : ℝ, |u-x| < ρ ∧ ∃ z, F u z = 0 ∧ |Q u z| = δ)
    (fun x hx => hs x hx ρ hρ)
  obtain ⟨δ,hδ,hδb,S,hN,hS⟩ := h b hb
  choose! u hu hz using fun x hx => hall x hx δ hδ hδb
  have him : s.image u ⊆ S := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨z,hz₁,hz₂⟩ := hz x hx
    exact hS _ _ hz₁ hz₂
  have hin : Set.InjOn u s := by
    intro x hx y hy he
    by_contra hne
    have h₁ := hu x hx
    have h₂ := hu y hy
    have h₃ := hsep x hx y hy hne
    rw [he,abs_sub_comm] at h₁
    linarith [abs_sub_le x (u y) y]
  rw [← card_image_iff.mpr hin]
  exact (card_le_card him).trans hN

theorem transition_cover (h : LevelCount F Q N) :
    ∃ S : Finset ℝ, S.card ≤ N ∧ ∀ x, Transition F Q x → x ∈ S := by
  by_contra! hf
  have hh (j : ℕ) (hj : j ≤ N+1) :
      ∃ s : Finset ℝ, s.card = j ∧ ∀ x ∈ s, Transition F Q x := by
    induction j with
    | zero => exact ⟨∅,rfl,by simp⟩
    | succ j ih =>
      obtain ⟨s,hs,hs'⟩ := ih (by omega)
      obtain ⟨x,hx,hxs⟩ := hf s (by omega)
      refine ⟨insert x s,by rw [card_insert_of_notMem hxs,hs],?_⟩
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact hx
      · exact hs' y hy
  obtain ⟨s,hs,hs'⟩ := hh (N+1) le_rfl
  have := transition_bound h s hs'
  omega

/-- Leaving a zero level forces a transition, by the intermediate value theorem. -/
theorem zero_local {l r t : ℝ} {x : ℝ → ℝ}
    (hF : ∀ u ∈ Set.Ioo l r, F u (x u) = 0)
    (hQ : ContinuousOn (fun u => Q u (x u)) (Set.Ioo l r)) (ht : t ∈ Set.Ioo l r)
    (hz : Q t (x t) = 0) (hn : ¬Transition F Q t) :
    ∀ᶠ u in 𝓝 t, Q u (x u) = 0 := by
  by_contra hbad
  apply hn
  intro ρ hρ
  let I := Set.Ioo (max l (t-ρ)) (min r (t+ρ))
  have hit : t ∈ I := ⟨max_lt ht.1 (by linarith),lt_min ht.2 (by linarith)⟩
  have hsub : I ⊆ Set.Ioo l r := fun _ hu =>
    ⟨(max_lt_iff.mp hu.1).1,(lt_min_iff.mp hu.2).1⟩
  have hw : ∃ u ∈ I, Q u (x u) ≠ 0 := by
    by_contra! hzero
    exact hbad (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hit) hzero)
  obtain ⟨u,hu,huz⟩ := hw
  refine ⟨|Q u (x u)|,abs_pos.mpr huz,?_⟩
  intro δ hδ hδu
  have hrange : δ ∈ Set.Icc |Q t (x t)| |Q u (x u)| := by
    rw [hz,abs_zero]
    exact ⟨hδ.le,hδu.le⟩
  obtain ⟨y,hy,hye⟩ := isPreconnected_Ioo.intermediate_value hit hu
    (hQ.abs.mono hsub) hrange
  have hy₁ := (max_lt_iff.mp hy.1).2
  have hy₂ := (lt_min_iff.mp hy.2).2
  exact ⟨y,abs_lt.mpr ⟨by linarith,by linarith⟩,x y,hF y (hsub hy),hye⟩

theorem eliminate (h : LevelCount F Q N) :
    ∃ S : Finset ℝ, S.card ≤ N ∧ ∀ l r : ℝ, (∀ t ∈ Set.Ioo l r, t ∉ S) →
    ∀ x : ℝ → ℝ, (∀ t ∈ Set.Ioo l r, F t (x t) = 0) →
      ContinuousOn (fun t => Q t (x t)) (Set.Ioo l r) →
      ZeroTest l r (fun t => Q t (x t)) := by
  obtain ⟨S,hS,hs⟩ := transition_cover h
  refine ⟨S,hS,?_⟩
  intro l r hf x hF hQ
  let Z (u : Set.Ioo l r) := Q u (x u) = 0
  have hl : IsLocallyConstant Z := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr ?_
    intro u
    have hsub : Tendsto (fun s : Set.Ioo l r => s.1) (𝓝 u) (𝓝 u.1) :=
      continuous_subtype_val.continuousAt
    by_cases hz : Q u (x u) = 0
    · have hni : ¬ Transition F Q u := fun ht => hf _ u.2 (hs _ ht)
      have hnear := zero_local hF hQ u.2 hz hni
      exact (hsub.eventually hnear).mono fun _ ht => propext (iff_of_true ht hz)
    · have hc := hQ.continuousAt (isOpen_Ioo.mem_nhds u.2)
      have hnear := hc.eventually_ne hz
      exact (hsub.eventually hnear).mono fun _ ht => propext (iff_of_false ht hz)
  have : PreconnectedSpace (Set.Ioo l r) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  by_cases hzero : ∀ t ∈ Set.Ioo l r, Q t (x t) = 0
  · exact Or.inl hzero
  push Not at hzero
  obtain ⟨u,hu,hne⟩ := hzero
  right
  intro t ht hzt
  exact hne ((hl.apply_eq_of_preconnectedSpace ⟨t,ht⟩ ⟨u,hu⟩).mp hzt)

#print axioms GMM.Branch.eliminate
end GMM.Branch
end
end PartEliminate

section PartTestCert
noncomputable section
namespace GMM.Branch
open Polynomial GMM.Interpolation
local notation "Poly" => Polynomial ℝ

/-- Each test has one exceptional set of times common to all smooth branches.
The cardinal bound is uniform in the index of the differentiated jet. -/
theorem test_cert (p : Poly) (hp : 0 < p.natDegree) (η : ℝ) (i : ℕ) :
    ∃ S : Finset ℝ, S.card ≤ 64 * p.natDegree^2 ∧ ∀ l r : ℝ,
      (∀ t ∈ Set.Ioo l r, t ∉ S) → ∀ x v w, Smooth p l r x v w →
        ZeroTest l r (test p η x i) := by
  let q := derivative p
  let F := flow q
  have hq : q ≠ 0 := derivative_ne_zero.mpr hp.ne'
  have hdeg : q.natDegree ≤ 4*p.natDegree := by
    rw [show q = derivative p from rfl, natDegree_derivative]
    omega
  have hF := (flow_deg q).mono hdeg hdeg
  have hQ := testPoly_bound p hp η i
  have hzero : F.map (evalRingHom 0) = q := by rw [show F = flow q from rfl, flow_spec,W_zero]
  have hb : LevelCount (eval2 F) (eval2 (testPoly p η i)) (4*(4*p.natDegree)^2) :=
    resultant_bound hF.1 hQ.1 hF.2 hQ.2 (by rw [hzero]; exact (flow_degree q).symm)
      (by rw [hzero]; exact hq)
  obtain ⟨S,hS,he⟩ := eliminate hb
  refine ⟨S,hS.trans (by ring_nf; exact le_rfl),?_⟩
  intro l r hfree x v w hs
  have hroot : ∀ t ∈ Set.Ioo l r, eval2 F t (x t) = 0 := by
    intro t ht
    change eval (x t) ((flow (derivative p)).map (evalRingHom t)) = 0
    rw [flow_spec, ← derivative_W]
    exact hs.root t ht
  have htst : (fun t => eval2 (testPoly p η i) t (x t)) = test p η x i :=
    funext (testPoly_spec p η x i)
  have hc := hs.test_cont η i
  rw [← htst] at hc ⊢
  exact he l r hfree x hroot hc

#print axioms GMM.Branch.test_cert
end GMM.Branch
end
end PartTestCert

section PartImplicit
noncomputable section
namespace GMM.Branch
open Polynomial Filter GMM.Interpolation
open scoped Topology
local notation "Poly" => Polynomial ℝ
local notation "D" => (Polynomial.derivative (R := ℝ) : Poly → Poly)

/-!
Implicit differentiation for the heat polynomial. For a continuous path x,
the spatial difference quotient extends continuously at the center, with
value equal to the spatial derivative. The identity below follows by
polynomial induction and also holds at points where x(s) = x(t).
-/

theorem spatial_factor (p : Poly) {x : ℝ → ℝ} {t : ℝ}
    (hx : ContinuousAt x t) :
    ∃ g : ℝ → ℝ, ContinuousAt g t ∧ g t = (D (W t p)).eval (x t) ∧
      ∀ s, (W s p).eval (x s) - (W s p).eval (x t) = (x s - x t)*g s := by
  induction p using induction_flow with
  | h0 => exact ⟨fun _ => 0, continuousAt_const, by simp, by simp⟩
  | h1 => exact ⟨fun _ => 0, continuousAt_const, by simp, by simp⟩
  | hadd p q hp hq =>
    obtain ⟨a,ha,hda,hea⟩ := hp
    obtain ⟨b,hb,hdb,heb⟩ := hq
    refine ⟨fun s => a s + b s,ha.add hb,?_,?_⟩
    · simp only [hda,hdb,W_add,map_add,eval_add]
    · intro s
      simp only [W_add,eval_add]
      linear_combination hea s + heb s
  | hc c p hp =>
    obtain ⟨a,ha,hda,hea⟩ := hp
    refine ⟨fun s => c * a s,continuousAt_const.mul ha,?_,?_⟩
    · simp only [hda,W_cmul,derivative_C_mul,eval_mul,eval_C]
    · intro s
      simp only [W_cmul,eval_mul,eval_C]
      linear_combination c * hea s
  | hx p hp hd =>
    obtain ⟨a,ha,hda,hea⟩ := hp
    obtain ⟨b,hb,hdb,heb⟩ := hd
    have he := (time_deriv p (x t) t).continuousAt
    refine ⟨fun s => x s * a s + (W s p).eval (x t) + s * b s,
      ((hx.mul ha).add he).add (continuousAt_id.mul hb),?_,?_⟩
    · simp only [hda,hdb,W_xmul,map_add,derivative_mul,derivative_X,derivative_C,
        one_mul,zero_mul,zero_add,eval_add,eval_mul,eval_X,eval_C]
      ring
    · intro s
      simp only [W_xmul,eval_add,eval_mul,eval_X,eval_C]
      linear_combination x s * hea s + s * heb s

/-- The first derivative of a continuous branch of simple roots. -/
theorem implicit_heat (p : Poly) {x : ℝ → ℝ} {t : ℝ} (hx : ContinuousAt x t)
    (hroot : ∀ᶠ s in 𝓝 t, (W s p).eval (x s) = 0)
    (hs : (D (W t p)).eval (x t) ≠ 0) :
    HasDerivAt x (-((D (D (W t p))).eval (x t) / 2) / (D (W t p)).eval (x t)) t := by
  obtain ⟨g,hg,hder,hfac⟩ := spatial_factor p hx
  have hne : g t ≠ 0 := by rwa [hder]
  rw [← hder,hasDerivAt_iff_tendsto_slope]
  have hlim := hasDerivAt_iff_tendsto_slope.mp (time_deriv p (x t) t)
  refine (hlim.neg.div (hg.tendsto.mono_left nhdsWithin_le_nhds) hne).congr' ?_
  have hf := hroot.and (hg.eventually_ne hne)
  filter_upwards [hf.filter_mono nhdsWithin_le_nhds] with s h
  have he : (x s - x t) * g s = -(W s p).eval (x t) := by
    rw [← hfac, h.1, zero_sub]
  simp only [Pi.div_apply, slope_def_field, hroot.self_of_nhds, sub_zero]
  rw [← neg_div, div_right_comm, ← he, mul_div_cancel_right₀ _ h.2]

/-- Every continuous branch avoiding multiple critical points is twice
differentiable with continuous second derivative on the open interval. -/
theorem smooth_of_continuous {p : Poly} {l r : ℝ} {x : ℝ → ℝ}
    (hx : ContinuousOn x (Set.Ioo l r))
    (h : ∀ t ∈ Set.Ioo l r, (W t (D p)).eval (x t) = 0)
    (hs : ∀ t ∈ Set.Ioo l r, (D (W t (D p))).eval (x t) ≠ 0) :
    ∃ v w, Smooth p l r x v w := by
  let I := Set.Ioo l r
  have h₁ : ∀ t ∈ I, jet p x 1 t = 0 := by
    intro t ht
    change (D (W t p)).eval (x t) = 0
    rw [derivative_W]
    exact h t ht
  have h₂ : ∀ t ∈ I, jet p x 2 t ≠ 0 := by
    intro t ht
    change (D (D (W t p))).eval (x t) ≠ 0
    rw [derivative_W t p]
    exact hs t ht
  let v := fun t => -(jet p x 3 t / 2) / jet p x 2 t
  let w := fun t => ((-(rate p x v 3 t / 2)) * jet p x 2 t -
    (-(jet p x 3 t / 2)) * rate p x v 2 t) / (jet p x 2 t)^2
  have dx (t : ℝ) (ht : t ∈ I) : HasDerivAt x (v t) t := by
    have hN := isOpen_Ioo.mem_nhds (show t ∈ Set.Ioo l r from ht)
    have ha := implicit_heat (D p) (hx.continuousAt hN)
      (eventually_of_mem hN h) (hs t ht)
    rw [← derivative_W] at ha
    exact ha
  have dv (t : ℝ) (ht : t ∈ I) : HasDerivAt v (w t) t := by
    have hj := jet_deriv p x v (dx t ht)
    exact ((hj 3).div_const 2).neg.div (hj 2) (h₂ t ht)
  refine ⟨v,w,h₁,h₂,dx,dv,?_⟩
  have hc (j : ℕ) : ContinuousOn (jet p x j) I :=
    fun t ht => (jet_deriv p x v (dx t ht) j).continuousAt.continuousWithinAt
  have hv : ContinuousOn v I := fun t ht => (dv t ht).continuousAt.continuousWithinAt
  have hr (j : ℕ) : ContinuousOn (rate p x v j) I :=
    ((hc (j+2)).div_const 2).add (hv.mul (hc (j+1)))
  exact ((((hr 3).div_const 2).neg.mul (hc 2)).sub
    (((hc 3).div_const 2).neg.mul (hr 2))).div
      ((hc 2).pow 2) (fun t ht => pow_ne_zero _ (h₂ t ht))

#print axioms GMM.Branch.smooth_of_continuous
end GMM.Branch
end
end PartImplicit

section PartCount
/-! Parity count of real roots and the charge of a simultaneous collision. -/
noncomputable section
namespace GMM.Roots
open Polynomial Finset
local notation "Poly" => Polynomial ℝ

def crossing (p : Poly) : Finset ℝ :=
  p.roots.toFinset.filter fun a => ¬ Even (rootMultiplicity a p)

theorem mem_crossing {p : Poly} {x : ℝ} :
    x ∈ crossing p ↔ ¬ Even (rootMultiplicity x p) := by
  rw [crossing, mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rw [Multiset.mem_toFinset, ← Multiset.count_pos, count_roots]
  exact Nat.pos_of_ne_zero (fun hz => h (by rw [hz]; exact ⟨0,rfl⟩))

theorem crossing_le (p : Poly) : (crossing p).card ≤ p.roots.toFinset.card :=
  card_le_card (filter_subset _ _)

theorem crossing_step {p : Poly} {a : ℝ} (hp : p ≠ 0) (ha : a ∈ crossing p) :
    crossing ((X-C a)*p) = (crossing p).erase a := by
  have hm := mul_ne_zero (X_sub_C_ne_zero a) hp
  ext x
  rw [mem_erase, mem_crossing, mem_crossing, rootMultiplicity_mul hm, rootMultiplicity_X_sub_C]
  by_cases hx : x = a
  · subst x
    have ho := mem_crossing.mp ha
    rw [ite_eq_left (rfl : a = a), add_comm, Nat.even_add_one]
    simp [ho]
  · rw [ite_eq_right hx, zero_add]
    simp [hx]

/-- An even root costs its full multiplicity. An odd root of multiplicity
at least three costs at least two beyond the single surviving sign change. -/
theorem charge (p : Poly) (hp : p ≠ 0) (U : Finset ℝ)
    (hu : ∀ x ∈ U, p.eval x = 0 ∧ (derivative p).eval x = 0) :
    2*U.card + (crossing p).card ≤ p.roots.card ∧
    U.card + p.roots.toFinset.card ≤ p.roots.card := by
  let S := p.roots.toFinset
  have hsub : U ⊆ S := fun x hx =>
    Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hu x hx).1)
  have hs : ∑ x ∈ S, rootMultiplicity x p = p.roots.card := by
    simp only [S, ← count_roots, Multiset.toFinset_sum_count_eq]
  have huc : ∑ x ∈ S, (if x ∈ U then 1 else 0 : ℕ) = U.card := by
    rw [sum_ite_mem, inter_eq_right.mpr hsub]; simp
  have hmc (x : ℝ) (hx : x ∈ S) : 0 < rootMultiplicity x p :=
    (rootMultiplicity_pos hp).mpr ((mem_roots hp).mp (Multiset.mem_toFinset.mp hx))
  have hlarge (x : ℝ) (hx : x ∈ U) : 1 < rootMultiplicity x p :=
    (one_lt_rootMultiplicity_iff_isRoot hp).mpr (hu x hx)
  constructor
  · change 2*U.card + (S.filter (fun a => ¬ Even (rootMultiplicity a p))).card ≤ _
    rw [← hs, ← huc, mul_sum, card_filter, ← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    have := hmc x hx
    by_cases h : x ∈ U
    · have h' := hlarge x h
      rw [ite_eq_left h]
      split
      next ho =>
        have hh : rootMultiplicity x p ≠ 2 := fun he => ho (by rw [he]; decide)
        omega
      next => omega
    · rw [ite_eq_right h]
      split <;> omega
  · have he : ∑ _x ∈ S, (1:ℕ) = p.roots.toFinset.card := by simp [S]
    rw [← hs, ← huc, ← he, ← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    split
    next h => exact hlarge x h
    next => exact hmc x hx

end GMM.Roots
end
#print axioms GMM.Roots.charge
end PartCount

section PartOdd
namespace GMM.Roots
noncomputable section
open Polynomial Finset Filter GMM.Interpolation
open scoped Topology

/-! Persistence of sign changes. We factor at an odd root and select a
pair of witnesses in an arbitrarily small neighborhood. Only continuity
in the parameter at those two fixed points is needed. -/

/-- An odd-multiplicity root has opposite signs arbitrarily close on each side. -/
theorem opposite_near {p : Polynomial ℝ} {x δ : ℝ}
    (hx : x ∈ crossing p) (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧ p.eval (x-r) * p.eval (x+r) < 0 := by
  have ho := Nat.not_even_iff_odd.mp (mem_crossing.mp hx)
  have hp : p ≠ 0 := by
    intro hz
    have he := mem_crossing.mp hx
    rw [hz, rootMultiplicity_zero] at he
    exact he ⟨0,rfl⟩
  let m := rootMultiplicity x p
  obtain ⟨q,hq⟩ := (le_rootMultiplicity_iff hp).mp (le_refl m)
  have hq0 : q.eval x ≠ 0 := by
    intro hz
    obtain ⟨z,hz'⟩ := dvd_iff_isRoot.mpr (show q.IsRoot x from hz)
    have h : (X - C x)^(m+1) ∣ p := by
      refine ⟨z, ?_⟩
      calc
        p = (X - C x)^m * q := hq
        _ = _ := by rw [hz', pow_succ, mul_assoc]
    exact (Nat.not_succ_le_self m) ((le_rootMultiplicity_iff hp).mpr h)
  have hcont : Continuous (fun r : ℝ => q.eval (x-r) * q.eval (x+r)) :=
    (q.continuous.comp (continuous_const.sub continuous_id)).mul
      (q.continuous.comp (continuous_const.add continuous_id))
  have hnear : ∀ᶠ r in 𝓝 (0:ℝ), 0 < q.eval (x-r) * q.eval (x+r) :=
    hcont.continuousAt.eventually (Ioi_mem_nhds
      (show 0 < q.eval (x - 0) * q.eval (x + 0) by
        simp only [sub_zero, add_zero]
        exact mul_self_pos.mpr hq0))
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hnear
  let r := min δ ε / 2
  have hr : 0 < r := by unfold r; positivity
  have hsmall : r < min δ ε := half_lt_self (lt_min hd hε)
  have hdist : dist r (0:ℝ) < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr]
    exact hsmall.trans_le (min_le_right _ _)
  have hprod := hball hdist
  refine ⟨r,hr,hsmall.trans_le (min_le_left _ _),?_⟩
  have ht : (-r)^m = -(r^m) := ho.neg_pow r
  rw [hq, eval_mul,eval_mul,eval_pow,eval_pow,eval_sub,eval_sub,eval_X,eval_X,eval_C,eval_C,
    show x-r-x = -r by ring, show x+r-x = r by ring, ht]
  have hpr : 0 < (r^m)^2 * (q.eval (x-r) * q.eval (x+r)) :=
    mul_pos (by positivity) hprod
  linarith

/-- Persistence for a one-parameter family of slice polynomials. -/
theorem odd_local_family {P : ℝ → Polynomial ℝ} {x t : ℝ}
    (hcont : ∀ a : ℝ, ContinuousAt (fun s => (P s).eval a) t)
    (hx : x ∈ crossing (P t)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ s in 𝓝 t, ∃ y ∈ (P s).roots.toFinset, |y-x| < δ := by
  obtain ⟨r,hr,hδ,hxy⟩ := opposite_near hx hd
  have he : ∀ᶠ s in 𝓝 t, (P s).eval (x-r) * (P s).eval (x+r) < 0 :=
    ((hcont (x-r)).mul (hcont (x+r))).eventually (Iio_mem_nhds hxy)
  filter_upwards [he] with s hs
  have hp : P s ≠ 0 := by intro hz; simp [hz] at hs
  have ht : x-r ≤ x+r := by linarith
  have hmem : (0:ℝ) ∈ (fun y => (P s).eval y) '' Set.Icc (x-r) (x+r) := by
    rcases mul_neg_iff.mp hs with h|h
    · exact intermediate_value_Icc' ht (P s).continuous.continuousOn ⟨h.2.le,h.1.le⟩
    · exact intermediate_value_Icc ht (P s).continuous.continuousOn ⟨h.1.le,h.2.le⟩
  obtain ⟨y,⟨ha,hb⟩,hy⟩ := hmem
  exact ⟨y,Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hy),
    abs_lt.mpr ⟨by linarith,by linarith⟩⟩

/-- Odd roots remain represented under small changes of heat time. -/
theorem odd_local {p : Polynomial ℝ} {x t : ℝ} (_hp : p ≠ 0)
    (hx : x ∈ crossing (W t p)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ s in 𝓝 t, ∃ y ∈ (W s p).roots.toFinset, |y-x| < δ :=
  odd_local_family (P := fun s => W s p) (fun a => (time_deriv p a t).continuousAt) hx hd

/-- Number of distinct roots lying in the set S. -/
def tally (S : Set ℝ) (p : Polynomial ℝ) : ℕ := by
  classical
  exact (p.roots.toFinset.filter fun x => x ∈ S).card

/-- Number of odd-multiplicity roots lying in the set S. -/
def changes (S : Set ℝ) (p : Polynomial ℝ) : ℕ := by
  classical
  exact ((crossing p).filter fun x => x ∈ S).card

private theorem finite_together (T : Finset ℝ) {t : ℝ} (cond : ℝ → ℝ → Prop)
    (h : ∀ x ∈ T, ∀ᶠ s in 𝓝 t, cond s x) :
    ∀ᶠ s in 𝓝 t, ∀ x ∈ T, cond s x := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T _ha ih =>
    have h₁ := h a (mem_insert_self _ _)
    have h₂ := ih (fun x hx => h x (mem_insert_of_mem hx))
    filter_upwards [h₁,h₂] with s hs ht
    intro x hx
    rcases mem_insert.mp hx with rfl | hmem
    · exact hs
    · exact ht _ hmem

private theorem nearest {x : ℝ} (T : Finset ℝ) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ T, x ≠ z → dist y x < dist y z := by
  refine finite_together T (fun y z => x ≠ z → dist y x < dist y z) ?_
  intro z _
  by_cases hx : x = z
  · exact Eventually.of_forall (fun _ h => False.elim (h hx))
  have h : ∀ᶠ y in 𝓝 x, dist y x < dist y z := by
    have ht : 0 < dist x z / 2 := half_pos (dist_pos.mpr hx)
    filter_upwards [Metric.ball_mem_nhds x ht] with y hy
    have hr : dist y x < dist x z / 2 := Metric.mem_ball.mp hy
    linarith [dist_triangle x y z, dist_comm x y]
  exact h.mono (fun _ h' _ => h')

/-- Simultaneous persistence of all sign-changing roots in a cell. A
closest-root condition makes the witnesses for different roots disjoint. -/
theorem lower_cell {P : ℝ → Polynomial ℝ} {t : ℝ}
    (hcont : ∀ a : ℝ, ContinuousAt (fun s => (P s).eval a) t)
    {S : Set ℝ} (hS : ∀ x ∈ (P t).roots.toFinset, x ∈ S → S ∈ 𝓝 x) :
    ∀ᶠ s in 𝓝 t, changes S (P t) ≤ tally S (P s) := by
  classical
  let T := (crossing (P t)).filter (fun x => x ∈ S)
  let U := fun s => (P s).roots.toFinset.filter (fun x => x ∈ S)
  let owns := fun x y => ∀ z ∈ T, x ≠ z → dist y x < dist y z
  have hnear (x : ℝ) (hx : x ∈ T) :
      ∀ᶠ s in 𝓝 t, ∃ y ∈ U s, owns x y := by
    obtain ⟨hc,hxS⟩ := mem_filter.mp hx
    have hcell : ∀ᶠ y in 𝓝 x, y ∈ S := hS x (mem_filter.mp hc).1 hxS
    obtain ⟨δ,hδ,hB⟩ := Metric.eventually_nhds_iff.mp (hcell.and (nearest T))
    filter_upwards [odd_local_family hcont hc hδ] with s hs
    obtain ⟨y,hy,hd⟩ := hs
    have h := hB (show dist y x < δ by rwa [Real.dist_eq])
    exact ⟨y,mem_filter.mpr ⟨hy,h.1⟩,h.2⟩
  filter_upwards [finite_together T (fun s x => ∃ y ∈ U s, owns x y) hnear] with s hs
  choose! y hy howns using hs
  have hinj : Set.InjOn y (↑T : Set ℝ) := by
    intro a ha b hb he
    by_contra h
    have h₁ := howns a ha b hb h
    have h₂ := howns b hb a ha (Ne.symm h)
    rw [he] at h₁
    exact (lt_asymm h₁ h₂)
  change T.card ≤ (U s).card
  rw [← card_image_of_injOn hinj]
  refine card_le_card ?_
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  exact hy u hu

end
end GMM.Roots
#print axioms GMM.Roots.odd_local_family
#print axioms GMM.Roots.odd_local

#print axioms GMM.Roots.lower_cell
end PartOdd

section PartUpper
noncomputable section
namespace GMM.Roots
open Polynomial Finset Filter GMM.Interpolation
open scoped Topology
local notation "D" => (Polynomial.derivative (R := ℝ) : Polynomial ℝ → Polynomial ℝ)

/-- Joint continuity in time and space. -/
theorem heat_continuous (p : Polynomial ℝ) :
    Continuous (fun z : ℝ × ℝ => (W z.1 p).eval z.2) := by
  induction p using induction_flow with
  | h0 => simp only [W_apply_zero,eval_zero]; exact continuous_const
  | h1 => simp only [W_one,eval_one]; exact continuous_const
  | hadd p q hp hq =>
    simp only [W_add,eval_add]
    exact hp.add hq
  | hc a p hp =>
    simp only [W_cmul,eval_mul,eval_C]
    exact continuous_const.mul hp
  | hx p hp hd =>
    simp only [W_xmul,eval_add,eval_mul,eval_C,eval_X]
    exact (continuous_snd.mul hp).add (continuous_fst.mul hd)

/-- Iterated Rolle on an open interval, counting distinct zeros. -/
theorem distinct_le_order {p : Polynomial ℝ} {n : ℕ} {x δ : ℝ} (hd : 0 < δ)
    (h : ∀ y : ℝ, |y-x| < δ → (D^[n] p).eval y ≠ 0)
    (S : Finset ℝ) (hS : ∀ y ∈ S, |y-x| < δ ∧ p.eval y = 0) :
    S.card ≤ n := by
  induction n generalizing p S with
  | zero =>
    have he : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy =>
      h y (hS y hy).1 (hS y hy).2
    simp [he]
  | succ n ih =>
    simp only [Function.iterate_succ_apply] at h
    have hne : D p ≠ 0 := by
      intro he
      have hz : D^[n] (0 : Polynomial ℝ) = 0 := Function.iterate_fixed (f := D) (show D 0 = 0 from derivative_zero) _
      have hh := h x (by simpa using hd)
      rw [he,hz,eval_zero] at hh
      exact hh rfl
    let T := (D p).roots.toFinset.filter (fun y => |y-x| < δ)
    have ht : T.card ≤ n := by
      refine ih h T ?_
      intro y hy
      have hh := Finset.mem_filter.mp hy
      exact ⟨hh.2, (Polynomial.mem_roots hne).mp (Multiset.mem_toFinset.mp hh.1)⟩
    have hcard : S.card ≤ (T \ S).card + 1 := by
      apply Finset.card_le_sdiff_of_interleaved
      intro a ha b hb hab _
      have he := (hS a ha).2.trans (hS b hb).2.symm
      obtain ⟨c,hc,hz⟩ := exists_deriv_eq_zero hab p.continuous.continuousOn he
      have hdist : |c-x| < δ := by
        obtain ⟨hl,_⟩ := abs_lt.mp (hS a ha).1
        obtain ⟨_,hr⟩ := abs_lt.mp (hS b hb).1
        rw [abs_lt]
        constructor <;> linarith [hc.1,hc.2]
      refine ⟨c, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hne).mpr ?_), hdist⟩, hc⟩
      simpa only [Polynomial.IsRoot, Polynomial.deriv] using hz
    exact hcard.trans (Nat.add_le_add_right
      ((Finset.card_le_card Finset.sdiff_subset).trans ht) 1)

/-- For a continuously varying polynomial, at most its multiplicity at x
many distinct nearby roots can occur in a sufficiently small neighborhood. -/
theorem upper_family {P : ℝ → Polynomial ℝ} {x t : ℝ} (hp : P t ≠ 0)
    (h : ∀ i : ℕ, Continuous (fun z : ℝ × ℝ => (D^[i] (P z.1)).eval z.2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in 𝓝 t, ((P s).roots.toFinset.filter
      (fun y => |y-x| < δ)).card ≤ rootMultiplicity x (P t) := by
  let n := rootMultiplicity x (P t)
  have hne : (D^[n] (P t)).eval x ≠ 0 := by
    intro hz
    have hlt : n < rootMultiplicity x (P t) :=
      (lt_rootMultiplicity_iff_isRoot_iterate_derivative hp).mpr (by
        intro i hi
        rcases lt_or_eq_of_le hi with hi | hi
        · exact isRoot_iterate_derivative_of_lt_rootMultiplicity hi
        · subst i; exact hz)
    exact (lt_irrefl _ hlt)
  have hnear : ∀ᶠ z : ℝ × ℝ in 𝓝 (t,x), (D^[n] (P z.1)).eval z.2 ≠ 0 :=
    (h n).continuousAt.eventually_ne hne
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨δ, hd, Metric.eventually_nhds_iff.mpr ⟨δ,hd,?_⟩⟩
  intro s hs
  apply distinct_le_order (p := P s) (x := x) hd
  · intro y hy
    have hdist : dist (s,y) (t,x) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq y x]
      exact ⟨hs,hy⟩
    exact hδ hdist
  · intro y hy
    have hmem := Finset.mem_filter.mp hy
    exact ⟨hmem.2, Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hmem.1)⟩

theorem upper_local {p : Polynomial ℝ} {x t : ℝ} (hp : p ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in 𝓝 t, ((W s p).roots.toFinset.filter
      (fun y => |y-x| < δ)).card ≤ rootMultiplicity x (W t p) := by
  refine upper_family (P := fun s => W s p) (MixedTime.W_ne_zero hp t) ?_
  intro i
  simp only [iter_derivative_W]
  exact heat_continuous _

#print axioms upper_family
#print axioms upper_local
end GMM.Roots
end
end PartUpper

section PartNoEscape
noncomputable section
namespace GMM.Roots
open Polynomial Finset Filter GMM.Interpolation GMM.MixedTime
open scoped Topology NNReal


/-- A locally common compact set containing all real roots. -/
def Trapped (P : ℝ → Polynomial ℝ) : Prop :=
  ∀ t : ℝ, ∃ K : Set ℝ, IsCompact K ∧ ∀ᶠ s in 𝓝 t, ∀ x ∈ (P s).roots.toFinset, x ∈ K

private theorem bound_continuous {P : ℝ → Polynomial ℝ}
    (hc : ∀ i : ℕ, Continuous (fun s => (P s).coeff i))
    (S : Finset ℕ) :
    Continuous (fun s : ℝ => S.sup fun i => ‖(P s).coeff i‖₊) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sup_empty]; exact continuous_const
  | @insert a S ha ih =>
    simp only [Finset.sup_insert]
    exact (hc a).nnnorm.sup ih

theorem trapped_fixed {P : ℝ → Polynomial ℝ} {n : ℕ} {L : ℝ}
    (hn : ∀ s, (P s).natDegree = n) (hl : ∀ s, (P s).leadingCoeff = L)
    (hc : ∀ i : ℕ, Continuous (fun s => (P s).coeff i)) : Trapped P := by
  intro t
  let B : ℝ → ℝ := fun s => ((P s).cauchyBound : ℝ)
  have hB : Continuous B := by
    simp only [B, cauchyBound, hn, hl, NNReal.coe_add, NNReal.coe_div]
    exact ((continuous_subtype_val.comp (bound_continuous hc (Finset.range n))).div_const
      (‖L‖₊ : ℝ)).add continuous_const
  refine ⟨Metric.closedBall 0 (B t + 1), isCompact_closedBall _ _, ?_⟩
  filter_upwards [hB.continuousAt.eventually_lt_const (show B t < B t + 1 by linarith)]
    with s hs
  intro x hx
  have hroot := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
  have hlt : ‖x‖ < B s := hroot.norm_lt_cauchyBound (Polynomial.ne_zero_of_mem_roots
    (Multiset.mem_toFinset.mp hx))
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hlt.trans hs).le

theorem trapped_heat (p : Polynomial ℝ) (hp : p ≠ 0) :
    Trapped (fun s => W s p) := by
  have hd (s : ℝ) : (W s p).natDegree = p.natDegree := by
    obtain ⟨hl,he⟩ := heat_top p s p.natDegree
    refine le_antisymm hl (le_of_not_gt ?_)
    intro hn
    have hz : (W s p).coeff p.natDegree = 0 := coeff_eq_zero_of_natDegree_lt hn
    have hq := he.symm.trans hz
    rw [coeff_natDegree] at hq
    exact leadingCoeff_ne_zero.mpr hp hq
  have hc (s : ℝ) : (W s p).leadingCoeff = p.leadingCoeff := by
    rw [← coeff_natDegree, hd]
    exact (heat_top p s p.natDegree).2.trans coeff_natDegree
  refine trapped_fixed hd hc ?_
  intro i
  unfold W
  generalize p.natDegree = n
  induction n with
  | zero =>
    simp only [heat, zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, map_one, one_mul]
    exact continuous_const
  | succ n ih =>
    unfold heat at *
    simp only [sum_range_succ _ (n+1), coeff_add, coeff_C_mul]
    exact ih.add ((((continuous_id.div_const _).pow _).div_const _).mul continuous_const)

theorem trapped_level (p : Polynomial ℝ) (hp : 0 < p.natDegree) :
    Trapped (fun c => p - C c) := by
  refine trapped_fixed (n := p.natDegree) (L := p.leadingCoeff) ?_ ?_ ?_
  · intro s
    exact natDegree_sub_C
  · intro s
    rw [← coeff_natDegree, natDegree_sub_C, coeff_sub, coeff_C, ite_eq_right hp.ne', sub_zero,
      coeff_natDegree]
  · intro i
    by_cases hi : i = 0
    · simp only [coeff_sub, coeff_C, ite_eq_left hi]
      exact continuous_const.sub continuous_id
    · simp only [coeff_sub, coeff_C, ite_eq_right hi, sub_zero]
      exact continuous_const

#print axioms trapped_heat
#print axioms trapped_level
end GMM.Roots
end
end PartNoEscape

section PartTwistedRolle
noncomputable section
namespace GMM.Interpolation
open Polynomial Finset

/-! A weighted form of Rolle's theorem. Multiplication by a positive
exponential leaves the zeros unchanged and turns the twisted derivative
into an ordinary derivative up to a positive multiple. -/

private theorem count_from_new_roots (p q : Polynomial ℝ)
    (hgap : p.roots.toFinset.card ≤ (q.roots.toFinset \ p.roots.toFinset).card + 1)
    (hm : ∀ x : ℝ, p.rootMultiplicity x - 1 ≤ q.rootMultiplicity x) :
    p.roots.card ≤ q.roots.card + 1 := by
  let S := p.roots.toFinset
  let T := q.roots.toFinset
  have hs : p.roots.card ≤ (∑ x ∈ S, q.roots.count x) + S.card := by
    rw [← Multiset.toFinset_sum_count_eq p.roots, Finset.card_eq_sum_ones,
      ← Finset.sum_add_distrib]
    apply sum_le_sum
    intro x hx
    simp only [Polynomial.count_roots]
    have h := hm x
    omega
  have ht : (T \ S).card ≤ ∑ x ∈ T \ S, q.roots.count x := by
    rw [Finset.card_eq_sum_ones]
    refine sum_le_sum fun x hx => Nat.succ_le_iff.mpr (Multiset.count_pos.mpr ?_)
    exact Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1
  have he : (∑ x ∈ S, q.roots.count x) + (∑ x ∈ T \ S, q.roots.count x) =
      q.roots.card := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
    refine Eq.trans (Finset.sum_subset Finset.subset_union_right ?_).symm
      (Multiset.toFinset_sum_count_eq q.roots)
    intro x _ hx
    exact Multiset.count_eq_zero.mpr (fun h => hx (Multiset.mem_toFinset.mpr h))
  change S.card ≤ (T \ S).card + 1 at hgap
  omega

private theorem twisted_nonzero {p : Polynomial ℝ} (hp : p ≠ 0) (a t : ℝ) :
    (X - C a) * p + C t * derivative p ≠ 0 := by
  have hdeg : ((X - C a) * p).natDegree = 1 + p.natDegree := by
    rw [Polynomial.natDegree_mul (X_sub_C_ne_zero a) hp, Polynomial.natDegree_X_sub_C]
  have hlt : (C t * derivative p).natDegree < ((X - C a) * p).natDegree := by
    rw [hdeg]
    exact (natDegree_C_mul_le _ _).trans_lt (by
      have h := natDegree_derivative_le p
      omega)
  intro heq
  have h := natDegree_add_eq_left_of_natDegree_lt hlt
  rw [heq, natDegree_zero, hdeg] at h
  omega

private theorem weighted_derivative (p : Polynomial ℝ) (a t : ℝ) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp ((y-a)^2 / (2*t)) * p.eval y)
      (Real.exp ((x-a)^2 / (2*t)) / t *
        (((X - C a) * p + C t * derivative p).eval x)) x := by
  have h := (((((hasDerivAt_id' x).sub_const a).pow 2).div_const (2*t)).exp).mul
    (p.hasDerivAt x)
  convert h using 1
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C, Pi.pow_apply]
  field_simp
  ring

/-- A twisted derivative loses at most one real zero, counted with
multiplicity. No squarefreeness or restriction on the center is required. -/
theorem twisted_rolle (p : Polynomial ℝ) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    p.roots.card ≤ ((X - C a) * p + C t * derivative p).roots.card + 1 := by
  by_cases hp : p = 0
  · simp [hp]
  let q := (X - C a) * p + C t * derivative p
  have hq := twisted_nonzero hp a t
  refine count_from_new_roots p q ?_ ?_
  · apply Finset.card_le_sdiff_of_interleaved
    intro x hx y hy hxy _
    have hx' : p.eval x = 0 := (mem_roots hp).mp (Multiset.mem_toFinset.mp hx)
    have hy' : p.eval y = 0 := (mem_roots hp).mp (Multiset.mem_toFinset.mp hy)
    let f := fun z : ℝ => Real.exp ((z-a)^2 / (2*t)) * p.eval z
    have hc : Continuous f := continuous_iff_continuousAt.mpr
      (fun z => (weighted_derivative p a t ht z).continuousAt)
    have he : f x = f y := by simp only [f, hx', hy', mul_zero]
    obtain ⟨z,hz,hzero⟩ := exists_hasDerivAt_eq_zero hxy hc.continuousOn he
      (fun u _ => weighted_derivative p a t ht u)
    have hpref : 0 < Real.exp ((z-a)^2 / (2*t)) / t := by positivity
    have hroot : q.eval z = 0 := (mul_eq_zero.mp hzero).resolve_left hpref.ne'
    exact ⟨z, Multiset.mem_toFinset.mpr ((mem_roots hq).mpr hroot), hz⟩
  · intro x
    apply (le_rootMultiplicity_iff hq).mpr
    apply dvd_add
    · exact dvd_mul_of_dvd_right
        ((pow_dvd_pow _ (Nat.sub_le _ _)).trans (pow_rootMultiplicity_dvd p x)) _
    · have h : p.rootMultiplicity x - 1 ≤ (derivative p).rootMultiplicity x :=
        rootMultiplicity_sub_one_le_derivative_rootMultiplicity _ _
      exact dvd_mul_of_dvd_right ((pow_dvd_pow _ h).trans
        (pow_rootMultiplicity_dvd (derivative p) x)) _

#print axioms twisted_rolle
end GMM.Interpolation
end
end PartTwistedRolle

section PartHeatPositive
namespace GMM.Interpolation
noncomputable section
open Polynomial MeasureTheory ProbabilityTheory Finset
open scoped NNReal

/-!
A base case for variation diminution. Real roots of even multiplicity
can be removed in pairs. The resulting root-free factor has constant
sign by the intermediate value theorem. Integration against a positive
variance Gaussian then gives a strictly signed result.
-/

/-- Every real zero of p has even multiplicity, so p cannot change sign. -/
theorem one_sign_of_even {p : Polynomial ℝ} (hp : p ≠ 0)
    (he : ∀ x : ℝ, Even (p.rootMultiplicity x)) :
    (∀ x : ℝ, 0 ≤ p.eval x) ∨ (∀ x : ℝ, p.eval x ≤ 0) := by
  induction hnat : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hroot : ∃ x : ℝ, p.eval x = 0
    · obtain ⟨a,ha⟩ := hroot
      have hpos : 0 < p.rootMultiplicity a := (rootMultiplicity_pos hp).mpr ha
      have htwo : 2 ≤ p.rootMultiplicity a := by
        obtain ⟨l,hl⟩ := he a
        omega
      obtain ⟨q,hq⟩ := (le_rootMultiplicity_iff hp).mp htwo
      have hr := X_sub_C_ne_zero a
      have hsq := pow_ne_zero 2 hr
      have hq0 : q ≠ 0 := by intro e; exact hp (by rw [hq,e,mul_zero])
      have hdeg : q.natDegree < n := by
        rw [← hnat, hq, natDegree_mul hsq hq0, natDegree_pow, natDegree_X_sub_C]
        omega
      have hqe (x : ℝ) : Even (q.rootMultiplicity x) := by
        have he' := he x
        rw [hq, rootMultiplicity_mul (mul_ne_zero hsq hq0), pow_two,
          rootMultiplicity_mul (mul_ne_zero hr hr)] at he'
        obtain ⟨l,hl⟩ := he'
        exact ⟨l - (X - C a).rootMultiplicity x, by omega⟩
      rw [hq]
      rcases ih q.natDegree hdeg (p := q) hq0 hqe rfl with h | h
      · left; intro x
        rw [eval_mul, eval_pow]
        exact mul_nonneg (sq_nonneg _) (h x)
      · right; intro x
        rw [eval_mul, eval_pow]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (h x)
    · by_cases hneg : ∀ x : ℝ, 0 ≤ p.eval x
      · exact Or.inl hneg
      · obtain ⟨x,hxn⟩ := not_forall.mp hneg
        have hx := lt_of_not_ge hxn
        right
        intro y
        by_contra! hy
        obtain ⟨z,_,hz⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ x)
          (Set.mem_univ y) p.continuous.continuousOn (show (0 : ℝ) ∈ Set.Icc (p.eval x) (p.eval y) from ⟨hx.le, hy.le⟩)
        exact hroot ⟨z,hz⟩

/-- Polynomial evaluation and its Gaussian integral computed termwise. -/
theorem polynomial_gaussian (p : Polynomial ℝ) (x : ℝ) (v : ℝ≥0) :
    Integrable (fun y : ℝ => p.eval y) (gaussianReal x v) ∧
    (∫ y : ℝ, p.eval y ∂gaussianReal x v) = (W v p).eval x := by
  have hs : (0:ℝ) ∈ interior (integrableExpSet id (gaussianReal x v)) := by
    rw [integrableExpSet_id_gaussianReal, interior_univ]
    exact Set.mem_univ _
  let f (j : ℕ) (y : ℝ) := p.coeff j * y^j
  have hi (j : ℕ) : Integrable (f j) (gaussianReal x v) :=
    (integrable_pow_of_mem_interior_integrableExpSet hs j).const_mul _
  have hf : (fun y : ℝ => p.eval y) = fun y => ∑ j ∈ range (p.natDegree+1), f j y := by
    funext y
    conv => lhs; rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self p.natDegree)]
    rw [eval_finsetSum]
    simp only [f, eval_mul, eval_C, eval_pow, eval_X]
  rw [hf]
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j)]
  refine Eq.trans ?_ (Transport.heat_basis (x,(v : ℝ)) (p := p) le_rfl)
  refine sum_congr rfl ?_
  intro j _
  unfold f
  rw [integral_const_mul, Transport.gaussian_moment]

theorem no_roots_of_even {p : Polynomial ℝ} (hp : p ≠ 0)
    (he : ∀ x : ℝ, Even (p.rootMultiplicity x)) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (W t p).eval x ≠ 0 := by
  let v := t.toNNReal
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  have := nullSingletonClass_gaussianReal (μ := x) hv
  have hzero : ∀ᵐ y ∂gaussianReal x v, p.eval y ≠ 0 := by
    rw [ae_iff]
    apply measure_mono_null _ (p.roots.toFinset.finite_toSet.measure_zero (μ := gaussianReal x v))
    intro y hy
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (not_not.mp hy))
  obtain ⟨hi,hW⟩ := polynomial_gaussian p x v
  rw [show (v : ℝ) = t from Real.coe_toNNReal _ ht.le] at hW
  rw [← hW]
  intro h
  have hvanish : (fun y => p.eval y) =ᵐ[gaussianReal x v] 0 := by
    rcases one_sign_of_even hp he with hpos | hneg
    · exact (integral_eq_zero_iff_of_nonneg (f := fun y => p.eval y) hpos hi).mp h
    · have hn := (integral_eq_zero_iff_of_nonneg (f := fun y => -p.eval y)
        (show ∀ y, 0 ≤ -p.eval y from fun y => neg_nonneg.mpr (hneg y)) hi.neg).mp
        (by rw [integral_neg,h,neg_zero])
      filter_upwards [hn] with y hy
      exact neg_eq_zero.mp hy
  obtain ⟨y,hy,hy'⟩ := (hzero.and hvanish).exists
  exact hy hy'

end
end GMM.Interpolation

#print axioms GMM.Interpolation.no_roots_of_even
end PartHeatPositive

section PartCollision
noncomputable section
namespace GMM.Roots
open Polynomial Finset GMM.Interpolation GMM.MixedTime
local notation "Poly" => Polynomial ℝ

/-! A real-variable argument. Multiply the input by a linear factor at an odd root.
This removes one sign change. The new heat transform is a twisted
derivative of the original transform. Rolle's theorem with the exponential
weight counts all its zeros with multiplicity. -/
theorem variation {p : Poly} (hp : p ≠ 0) {t : ℝ} (ht : 0 < t) :
    (W t p).roots.card ≤ (crossing p).card := by
  induction h : (crossing p).card using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hne : (crossing p).Nonempty
    · obtain ⟨a,ha⟩ := hne
      let q := (X-C a)*p
      have hq : q ≠ 0 := mul_ne_zero (X_sub_C_ne_zero a) hp
      have hs : crossing q = (crossing p).erase a := crossing_step hp ha
      have hc : (crossing q).card + 1 = n := by
        rw [hs, card_erase_of_mem ha]
        have := card_pos.mpr (show (crossing p).Nonempty from ⟨a,ha⟩)
        omega
      have hq' := ih (crossing q).card (by omega) hq rfl
      have he : W t q = (X - C a)*W t p + C t * derivative (W t p) := by
        unfold q
        rw [sub_mul, W_sub, W_xmul, W_cmul, derivative_W]
        ring
      have hr := twisted_rolle (W t p) a ht
      rw [← he] at hr
      omega
    · have he (x : ℝ) : Even (rootMultiplicity x p) := by
        by_contra hu
        exact hne ⟨x,mem_crossing.mpr hu⟩
      have hzero : (W t p).roots = 0 := by
        apply Multiset.eq_zero_of_forall_notMem
        intro x hx
        exact no_roots_of_even hp he ht x ((mem_roots (W_ne_zero hp t)).mp hx)
      simp [hzero]

theorem between {p : Poly} (hp : p ≠ 0) {a b : ℝ} (hab : a < b) :
    (W b p).roots.card ≤ (crossing (W a p)).card := by
  have h := variation (W_ne_zero hp a) (sub_pos.mpr hab)
  rwa [W_comp,sub_add_cancel] at h

theorem monotone_count {p : Poly} (hp : p ≠ 0) : Antitone (rootsAt p) := by
  intro a b hab
  rcases hab.eq_or_lt with he|hlt
  · exact le_of_eq (congrArg (rootsAt p) he.symm)
  · exact (Multiset.toFinset_card_le _).trans ((between hp hlt).trans (crossing_le _))

/-- Arbitrary simultaneous collisions of arbitrary multiplicity. -/
theorem collision {p : Poly} (hp : p ≠ 0) : CollisionLaw p := by
  intro U a t b ha hb hU
  have hc := charge _ (W_ne_zero hp t) U hU
  have h₁ := (between hp ha).trans (crossing_le _)
  have h₂ := (Multiset.toFinset_card_le _).trans (between hp hb)
  unfold rootsAt
  exact ⟨(Nat.add_le_add_left h₂ _).trans (hc.1.trans h₁), hc.2.trans h₁⟩

def collisionTimes (p : Poly) : Set ℝ :=
  {t | ∃ x, (W t p).eval x = 0 ∧ (derivative (W t p)).eval x = 0}

theorem strict_drop {p : Poly} (hp : p ≠ 0) {a t : ℝ} (ha : a < t)
    (ht : t ∈ collisionTimes p) : rootsAt p t < rootsAt p a := by
  obtain ⟨x,hx⟩ := ht
  have h := (collision hp {x} a t (t+1) ha (by linarith) (by simpa using hx)).2
  rw [card_singleton] at h
  omega

theorem finitely_many {p : Poly} (hp : p ≠ 0) : (collisionTimes p).Finite := by
  have hfin : (rootsAt p '' collisionTimes p).Finite :=
    (Set.finite_Iic p.natDegree).subset (by rintro _ ⟨t,_,rfl⟩; exact rootsAt_bound _ _)
  apply Set.Finite.of_finite_image hfin
  intro a ha b hb heq
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim ((strict_drop hp h hb).ne heq.symm)
  · exact h
  · exact False.elim ((strict_drop hp h ha).ne heq)

/-- The unconditioned mixed-time Hermite interpolation theorem, including
ties at the latest time and arbitrary prescribed values and slopes. -/
theorem nonsingular {n : ℕ} (x t : Fin n → ℝ) (y z : ℝ)
    (hd : Function.Injective (fun i => (x i, t i)))
    (he : ∀ i, (x i, t i) ≠ (y,z)) (ht : ∀ i, t i ≤ z) :
    Function.Bijective (system x t y z) :=
  system_bijective x t y z hd he ht (fun _ hp _ => collision hp)

end GMM.Roots
end
#print axioms GMM.Roots.variation
#print axioms GMM.Roots.collision
#print axioms GMM.Roots.finitely_many
#print axioms GMM.Roots.nonsingular
end PartCollision

section PartCells
/-! Counting roots inside an arbitrary region. Roots need only be off
the boundary at the time under consideration. -/
noncomputable section
namespace GMM.Roots
open Polynomial Finset Filter GMM.Interpolation
open scoped Topology
local notation "Poly" => Polynomial ℝ
local notation "D" => (Polynomial.derivative (R := ℝ) : Poly → Poly)

def mass (S : Set ℝ) (p : Poly) : ℕ := by
  classical
  exact ∑ x ∈ p.roots.toFinset.filter (fun x => x ∈ S), rootMultiplicity x p

theorem tally_total (S : Set ℝ) (p : Poly) :
    tally S p + tally Sᶜ p = p.roots.toFinset.card := by
  classical
  simp only [tally, Set.mem_compl_iff]
  exact card_filter_add_card_filter_not _

theorem changes_total (S : Set ℝ) (p : Poly) :
    changes S p + changes Sᶜ p = (crossing p).card := by
  classical
  simp only [changes, Set.mem_compl_iff]
  exact card_filter_add_card_filter_not _

theorem mass_total (S : Set ℝ) (p : Poly) :
    mass S p + mass Sᶜ p = p.roots.card := by
  classical
  simp only [mass, Set.mem_compl_iff, sum_filter_add_sum_filter_not]
  simp only [← count_roots, Multiset.toFinset_sum_count_eq]

private theorem all_near (T : Finset ℝ) {t : ℝ} (R : ℝ → ℝ → Prop)
    (hr : ∀ x ∈ T, ∀ᶠ s in 𝓝 t, R s x) :
    ∀ᶠ s in 𝓝 t, ∀ x ∈ T, R s x := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T _ ih =>
    filter_upwards [hr a (mem_insert_self _ _), ih (fun x hx => hr x (mem_insert_of_mem hx))]
      with s ha ht x hx
    rcases mem_insert.mp hx with rfl | h
    · exact ha
    · exact ht _ h

theorem away {f : ℝ × ℝ → ℝ} (hf : Continuous f) {t : ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hn : ∀ x ∈ K, f (t,x) ≠ 0) :
    ∀ᶠ s in 𝓝 t, ∀ x ∈ K, f (s,x) ≠ 0 := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let A : Set (ℝ × K) := {z | f (z.1, z.2.val) = 0}
  have hc : IsClosed A := isClosed_eq
    (hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) continuous_const
  have hproj : IsClosed (Prod.fst '' A) := isClosedMap_fst_of_compactSpace A hc
  have ht : t ∈ (Prod.fst '' A)ᶜ := by
    rintro ⟨⟨s,x⟩,h,rfl⟩
    exact hn x x.property h
  filter_upwards [hproj.isOpen_compl.mem_nhds ht] with s hs x hx he
  exact hs ⟨(s,⟨x,hx⟩),he,rfl⟩

/-- Roots cannot enter from outside the old neighborhoods. Each old
root contributes at most its multiplicity by iterated Rolle. -/
theorem upper_cell {P : ℝ → Poly} {t : ℝ} (hp : P t ≠ 0)
    (h : ∀ i : ℕ, Continuous (fun z : ℝ × ℝ => (D^[i] (P z.1)).eval z.2))
    (H : Trapped P) {S : Set ℝ}
    (hS : ∀ x ∈ (P t).roots.toFinset, x ∉ S → Sᶜ ∈ 𝓝 x) :
    ∀ᶠ s in 𝓝 t, tally S (P s) ≤ mass S (P t) := by
  classical
  obtain ⟨K,hK,hst⟩ := H t
  let T := (P t).roots.toFinset.filter fun x => x ∈ S
  choose δ hδ hlocal using fun x : ℝ => upper_family (x := x) hp h
  let U := ⋃ x ∈ T, {y : ℝ | |y-x| < δ x}
  have hu : IsOpen U := isOpen_iUnion fun x => isOpen_iUnion fun _ =>
    isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
  let M := K ∩ closure S ∩ Uᶜ
  have hm : IsCompact M := (hK.inter_right isClosed_closure).inter_right hu.isClosed_compl
  have hz : ∀ x ∈ M, (P t).eval x ≠ 0 := by
    intro x hx he
    have hx' : x ∈ (P t).roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hp).mpr he)
    by_cases hh : x ∈ S
    · have hm' : x ∈ T := mem_filter.mpr ⟨hx',hh⟩
      exact hx.2 (Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hm',by
        change |x-x| < δ x
        simpa using hδ x⟩⟩)
    · exact (mem_closure_iff_nhds.mp hx.1.2 _ (hS _ hx' hh)).elim fun _ hy => hy.1 hy.2
  have hc : Continuous (fun z : ℝ × ℝ => (P z.1).eval z.2) := h 0
  let F := fun s x => (P s).roots.toFinset.filter fun y => |y-x| < δ x
  have hall := all_near T (t := t) (fun s x => (F s x).card ≤ rootMultiplicity x (P t))
    (fun x _ => hlocal x)
  filter_upwards [hst,away hc hm hz,hall] with s hs hnone hb
  have hsub : (P s).roots.toFinset.filter (fun y => y ∈ S) ⊆ T.biUnion (F s) := by
    intro y hy
    obtain ⟨hyr,hys⟩ := mem_filter.mp hy
    have hyU : y ∈ U := by
      by_contra hno
      exact hnone y ⟨⟨hs y hyr, subset_closure hys⟩,hno⟩
        (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hyr))
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hyU
    obtain ⟨hxT,hyx⟩ := Set.mem_iUnion.mp hx
    exact mem_biUnion.mpr ⟨x,hxT,mem_filter.mpr ⟨hyr,hyx⟩⟩
  exact (card_le_card hsub).trans ((card_biUnion_le).trans (sum_le_sum hb))

end GMM.Roots
end
#print axioms GMM.Roots.upper_cell
end PartCells

section PartLocallaw
/-! Local version of the heat-polynomial collision law.

For a nearby earlier slice, variation diminution gives a global lower bound
by the total multiplicity at the collision. Rolle gives the matching upper
bound separately in each region. For a nearby later slice, the reverse
argument uses persistence of the odd roots. The complementary region
accounts for every root outside the region of interest. -/
noncomputable section
namespace GMM.Roots
open Polynomial Finset Filter GMM.Interpolation GMM.MixedTime
open scoped Topology
local notation "Poly" => Polynomial ℝ

def Clear (S : Set ℝ) (p : Poly) : Prop :=
  ∀ x ∈ p.roots.toFinset, (x ∈ S → S ∈ 𝓝 x) ∧ (x ∉ S → Sᶜ ∈ 𝓝 x)

theorem Clear.compl {S : Set ℝ} {p : Poly} (h : Clear S p) : Clear Sᶜ p := by
  intro x hx
  simpa using And.intro (h x hx).2 (h x hx).1

theorem local_counts {p : Poly} (hp : p ≠ 0) {t : ℝ} {S : Set ℝ}
    (hS : Clear S (W t p)) :
    ∀ᶠ s in 𝓝 t, changes S (W t p) ≤ tally S (W s p) ∧
      tally S (W s p) ≤ mass S (W t p) := by
  have low := lower_cell (P := fun s => W s p) (t := t)
    (fun x => (time_deriv p x t).continuousAt) (S := S) (fun x hx => (hS x hx).1)
  have high := upper_cell (P := fun s => W s p) (t := t) (W_ne_zero hp t)
    (fun i => by simp_rw [iter_derivative_W]; exact heat_continuous _) (trapped_heat p hp)
    (S := S) (fun x hx => (hS x hx).2)
  exact low.and high

/-- Exact one-sided real-root counts including multiple simultaneous roots. -/
theorem near_event {p : Poly} (hp : p ≠ 0) {t : ℝ} {S : Set ℝ}
    (hS : Clear S (W t p)) :
    ∀ᶠ s in 𝓝 t, (s < t → tally S (W s p) = mass S (W t p)) ∧
      (t < s → tally S (W s p) = changes S (W t p)) := by
  filter_upwards [local_counts hp hS, local_counts hp hS.compl] with s h₁ h₂
  have h₃ := mass_total S (W t p)
  have h₄ := changes_total S (W t p)
  have h₅ := tally_total S (W s p)
  constructor
  · intro h
    have hb := (between hp h).trans (crossing_le _)
    omega
  · intro h
    have hb := (Multiset.toFinset_card_le _).trans (between hp h)
    omega

theorem cell_charge (S : Set ℝ) (p : Poly) (hp : p ≠ 0) (U : Finset ℝ)
    (hu : ∀ x ∈ U, x ∈ S ∧ p.eval x = 0 ∧ (derivative p).eval x = 0) :
    2*U.card + changes S p ≤ mass S p ∧ U.card + tally S p ≤ mass S p := by
  classical
  let T := p.roots.toFinset.filter fun x => x ∈ S
  have hsub : U ⊆ T := fun x hx =>
    mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hu x hx).2.1),(hu x hx).1⟩
  have huc : ∑ x ∈ T, (if x ∈ U then 1 else 0 : ℕ) = U.card := by
    rw [sum_ite_mem, inter_eq_right.mpr hsub]; simp
  have hmc (x : ℝ) (hx : x ∈ T) : 0 < rootMultiplicity x p :=
    (rootMultiplicity_pos hp).mpr ((mem_roots hp).mp (Multiset.mem_toFinset.mp (mem_filter.mp hx).1))
  have hlarge (x : ℝ) (hx : x ∈ U) : 1 < rootMultiplicity x p :=
    (one_lt_rootMultiplicity_iff_isRoot hp).mpr (hu x hx).2
  have hodd : changes S p = (T.filter fun x => ¬Even (rootMultiplicity x p)).card := by
    unfold changes crossing T
    rw [filter_filter,filter_filter]
    congr 1
    ext x
    simp [and_comm]
  constructor
  · rw [hodd]
    change _ ≤ ∑ x ∈ T, rootMultiplicity x p
    rw [← huc, mul_sum, card_filter, ← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    have := hmc x hx
    by_cases h : x ∈ U
    · have h' := hlarge x h
      rw [ite_eq_left h]
      split
      next ho =>
        have hh : rootMultiplicity x p ≠ 2 := fun he => ho (by rw [he]; decide)
        omega
      next => omega
    · rw [ite_eq_right h]
      split <;> omega
  · have he : ∑ _x ∈ T, (1:ℕ) = tally S p := by simp [T,tally]
    change _ ≤ ∑ x ∈ T, rootMultiplicity x p
    rw [← huc, ← he, ← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    split
    next h => exact hlarge x h
    next => exact hmc x hx

/-- A local comparison with the value at the center extends along the
whole interval. No continuity of the integer-valued function is needed. -/
theorem propagate {f : ℝ → ℕ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, ∀ᶠ s in 𝓝 t, (s < t → f t ≤ f s) ∧ (t < s → f s ≤ f t)) :
    f b ≤ f a := by
  let T := {x | x ∈ Set.Icc a b ∧ f x ≤ f a}
  have ha : a ∈ T := ⟨⟨le_rfl,hab⟩,le_rfl⟩
  have hne : T.Nonempty := ⟨a,ha⟩
  have hu : ∀ x ∈ T, x ≤ b := fun _ hx => hx.1.2
  have hbd : BddAbove T := ⟨b,hu⟩
  let t := sSup T
  have hat : a ≤ t := le_csSup hbd ha
  have htb : t ≤ b := csSup_le hne hu
  obtain ⟨δ,hδ,hlocal⟩ := Metric.eventually_nhds_iff.mp (h t ⟨hat,htb⟩)
  have good : f t ≤ f a := by
    obtain ⟨x,hx,hxt⟩ := exists_lt_of_lt_csSup hne (show t-δ < sSup T by unfold t; linarith)
    have hle : x ≤ t := le_csSup hbd hx
    rcases hle.eq_or_lt with he|hl
    · exact he ▸ (show f x ≤ f a from hx.2)
    · have hd : dist x t < δ := by rw [Real.dist_eq,abs_lt]; constructor <;> linarith
      exact ((hlocal hd).1 hl).trans hx.2
  rcases htb.eq_or_lt with he|hl
  · rwa [← he]
  · obtain ⟨x,hlx,hux⟩ := exists_between (lt_min hl (show t < t+δ by linarith))
    obtain ⟨hxb,hxd⟩ := lt_min_iff.mp hux
    have hd : dist x t < δ := by rw [Real.dist_eq,abs_lt]; constructor <;> linarith
    have hx : x ∈ T := ⟨⟨hat.trans hlx.le,hxb.le⟩,((hlocal hd).2 hlx).trans good⟩
    exact False.elim (hlx.not_ge (le_csSup hbd hx))

theorem local_monotone {p : Poly} (hp : p ≠ 0) {S : Set ℝ} {a b : ℝ}
    (hab : a ≤ b) (hS : ∀ t ∈ Set.Icc a b, Clear S (W t p)) :
    tally S (W b p) ≤ tally S (W a p) := by
  refine propagate (f := fun s => tally S (W s p)) hab ?_
  intro t ht
  have h := (local_counts hp (hS t ht)).self_of_nhds
  filter_upwards [near_event hp (hS t ht)] with s hs
  exact ⟨fun hst => h.2.trans_eq (hs.1 hst).symm,fun hts => (hs.2 hts).trans_le h.1⟩

theorem interval_collision {p : Poly} (hp : p ≠ 0) {S : Set ℝ} {a t b : ℝ}
    (ha : a < t) (hb : t < b) (hS : ∀ s ∈ Set.Icc a b, Clear S (W s p))
    (U : Finset ℝ) (hu : ∀ x ∈ U,
      x ∈ S ∧ (W t p).eval x = 0 ∧ (derivative (W t p)).eval x = 0) :
    2*U.card + tally S (W b p) ≤ tally S (W a p) ∧
    U.card + tally S (W t p) ≤ tally S (W a p) := by
  have hc := cell_charge _ _ (W_ne_zero hp t) U hu
  obtain ⟨δ,hδ,hlocal⟩ := Metric.eventually_nhds_iff.mp
    (near_event hp (hS t ⟨ha.le,hb.le⟩))
  obtain ⟨x,hx,hxt⟩ := exists_between (max_lt ha (show t-δ < t by linarith))
  obtain ⟨y,hty,hy⟩ := exists_between (lt_min hb (show t < t+δ by linarith))
  obtain ⟨hax,hxd⟩ := max_lt_iff.mp hx
  obtain ⟨hyb,hyd⟩ := lt_min_iff.mp hy
  have hx' := (hlocal (y := x) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)).1 hxt
  have hy' := (hlocal (y := y) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)).2 hty
  have hx'' := local_monotone hp hax.le (fun s hs =>
    hS s ⟨hs.1, hs.2.trans (hxt.trans hb).le⟩)
  have hy'' := local_monotone hp hyb.le (fun s hs =>
    hS s ⟨(ha.trans hty).le.trans hs.1,hs.2⟩)
  omega

theorem cell_law {κ : Type*} [DecidableEq κ] (g : ℝ → κ) {p : Poly}
    (hp : 0 < p.natDegree) (c : ℝ) (j : κ) (A B : ℝ)
    (hbd : ∀ t ∈ Set.Icc A B, ∀ x ∈ (W t p - C c).roots.toFinset,
      (g x = j → {y | g y = j} ∈ 𝓝 x) ∧ (g x ≠ j → {y | g y ≠ j} ∈ 𝓝 x)) :
    CellLaw g p c j A B := by
  intro U a t b hAa ha hb hbB hU
  let q := p - C c
  have hq : q ≠ 0 := by simpa [q] using nonconstant_slice hp 0 c
  have hval (s : ℝ) : W s q = W s p - C c := by unfold q; rw [W_sub, W_C]
  let S := {x | g x = j}
  have hS (s : ℝ) (hs : s ∈ Set.Icc a b) : Clear S (W s q) := by
    rw [hval]
    exact hbd s ⟨hAa.trans hs.1,hs.2.trans hbB⟩
  have hu (x : ℝ) (hx : x ∈ U) :
      x ∈ S ∧ (W t q).eval x = 0 ∧ (derivative (W t q)).eval x = 0 := by
    obtain ⟨h₁,h₂,h₃⟩ := hU x hx
    rw [hval,eval_sub,eval_C,h₂,sub_self,map_sub,derivative_C,sub_zero]
    exact ⟨h₁,rfl,h₃⟩
  have hh := interval_collision hq ha hb hS U hu
  have he (s : ℝ) : tally S (W s q) = cellRoots g p c j s := by
    rw [hval]
    simp only [tally,S,cellRoots,Set.mem_ofPred_eq]
  rwa [he,he,he] at hh

end GMM.Roots
end
#print axioms GMM.Roots.near_event
#print axioms GMM.Roots.interval_collision
#print axioms GMM.Roots.cell_law
end PartLocallaw

section PartRootLoss
noncomputable section
namespace GMM.Roots
open Polynomial Finset Filter GMM.Interpolation GMM.MixedTime
open scoped Topology
local notation "Poly" => Polynomial ℝ

/-- The numbers of distinct roots at different collision times are different. -/
theorem card_times {p : Poly} (hp : p ≠ 0) :
    (finitely_many hp).toFinset.card ≤ p.natDegree + 1 := by
  classical
  refine le_trans ?_ (card_range (p.natDegree + 1)).le
  apply card_le_card_of_injOn (rootsAt p)
  · intro a _
    exact mem_range.mpr (Nat.lt_succ_of_le (rootsAt_bound _ _))
  · intro a ha b hb heq
    have ha' : a ∈ collisionTimes p := (finitely_many hp).mem_toFinset.mp ha
    have hb' : b ∈ collisionTimes p := (finitely_many hp).mem_toFinset.mp hb
    rcases lt_trichotomy a b with h|h|h
    · exact False.elim ((strict_drop hp h hb').ne heq.symm)
    · exact h
    · exact False.elim ((strict_drop hp h ha').ne heq)

/-- A small open ball contains only the specified root, with the same
multiplicity and parity, and has no roots on its boundary. -/
theorem isolating {q : Poly} {x : ℝ} (hx : x ∈ q.roots.toFinset) :
    ∃ δ : ℝ, 0 < δ ∧ Clear (Metric.ball x δ) q ∧ tally (Metric.ball x δ) q = 1 ∧
      mass (Metric.ball x δ) q = rootMultiplicity x q ∧
      changes (Metric.ball x δ) q = (rootMultiplicity x q) % 2 := by
  classical
  let T := q.roots.toFinset.erase x
  have hav : (↑T : Set ℝ)ᶜ ∈ 𝓝 x :=
    T.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp [T])
  obtain ⟨ε,he,hball⟩ := Metric.mem_nhds_iff.mp hav
  let S := Metric.ball x (ε/2)
  have hxS : x ∈ S := Metric.mem_ball_self (half_pos he)
  have hfar (y : ℝ) (hy : y ∈ q.roots.toFinset) (hne : y ≠ x) : ε/2 < dist y x := by
    have hle : ε ≤ dist y x := le_of_not_gt fun h =>
      hball (Metric.mem_ball.mpr h) (mem_erase.mpr ⟨hne,hy⟩)
    linarith
  have hc : Clear S q := by
    intro y hy
    refine ⟨fun h => Metric.isOpen_ball.mem_nhds h, fun hn => ?_⟩
    have hlt := hfar y hy (fun e => hn (e.symm ▸ hxS))
    have ho : IsOpen {z : ℝ | ε/2 < dist z x} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    exact mem_of_superset (ho.mem_nhds hlt) (fun z hz h => not_lt_of_gt hz (Metric.mem_ball.mp h))
  have hsingle : (q.roots.toFinset.filter fun y => y ∈ S) = {x} := by
    ext y
    rw [mem_filter, mem_singleton]
    exact ⟨fun h => by_contra fun hn => (hfar y h.1 hn).not_ge (Metric.mem_ball.mp h.2).le,
      by rintro rfl; exact ⟨hx,hxS⟩⟩
  refine ⟨ε/2,half_pos he,hc,?_,?_,?_⟩
  · change tally S q = 1
    rw [tally,hsingle,card_singleton]
  · change mass S q = _
    rw [mass,hsingle,sum_singleton]
  · have hodd : changes S q =
        ((q.roots.toFinset.filter fun y => y ∈ S).filter fun y =>
          ¬Even (rootMultiplicity y q)).card := by
      unfold changes crossing
      rw [filter_filter,filter_filter]
      congr 1
      ext y
      simp [and_comm]
    change changes S q = _
    rw [hodd,hsingle]
    by_cases h : Even (rootMultiplicity x q)
    · simp [h, Nat.even_iff.mp h]
    · have h' : rootMultiplicity x q % 2 = 1 := by rw [Nat.even_iff] at h; omega
      rw [filter_eq_self.mpr ?_, card_singleton,h']
      intro y hy
      rw [mem_singleton.mp hy]
      exact h

/-- A root of multiplicity m has m nearby predecessors and m modulo
two nearby successors. This describes the local loss even when other
multiple roots occur simultaneously elsewhere. -/
theorem exact_loss {p : Poly} (hp : p ≠ 0) {x t : ℝ} (hx : (W t p).eval x = 0) :
    ∃ δ : ℝ, 0 < δ ∧ tally (Metric.ball x δ) (W t p) = 1 ∧
      ∀ᶠ s in 𝓝 t,
        (s < t → tally (Metric.ball x δ) (W s p) = rootMultiplicity x (W t p)) ∧
        (t < s → tally (Metric.ball x δ) (W s p) = rootMultiplicity x (W t p) % 2) := by
  obtain ⟨δ,hd,hc,ht,hm,hv⟩ :=
    isolating (Multiset.mem_toFinset.mpr ((mem_roots (W_ne_zero hp t)).mpr hx))
  refine ⟨δ,hd,ht,?_⟩
  filter_upwards [near_event hp hc] with s hs
  exact ⟨fun h => (hs.1 h).trans hm, fun h => (hs.2 h).trans hv⟩

end GMM.Roots
end
#print axioms GMM.Roots.card_times
#print axioms GMM.Roots.exact_loss
end PartRootLoss

section PartContinuousBranch
/-! Continuous real roots on a collision-free interval. The index of a
root in the increasing list of real roots identifies its branch. -/
noncomputable section
namespace GMM.Roots
open Polynomial Finset Filter GMM.Interpolation GMM.MixedTime
open scoped Topology
local notation "Poly" => Polynomial ℝ

private def below (T : Finset ℝ) (y : ℝ) : ℕ := (T.filter fun x => x < y).card

private theorem below_lt {T : Finset ℝ} {x y : ℝ} (hx : x ∈ T) (h : x < y) :
    below T x < below T y := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨hz,hzx⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,hzx.trans h⟩
  · intro hsub
    exact (lt_irrefl x) (mem_filter.mp (hsub (mem_filter.mpr ⟨hx,h⟩))).2

private theorem below_inj (T : Finset ℝ) : Set.InjOn (below T) (↑T : Set ℝ) := by
  intro x hx y hy heq
  rcases lt_trichotomy x y with h | h | h
  · exact False.elim ((below_lt (T := T) hx h).ne heq)
  · exact h
  · exact False.elim ((below_lt (T := T) hy h).ne heq.symm)

private theorem below_bound {T : Finset ℝ} {x : ℝ} (hx : x ∈ T) :
    below T x < T.card := by
  apply card_lt_card
  exact ⟨filter_subset _ _, fun h => (lt_irrefl x) (mem_filter.mp (h hx)).2⟩

private theorem below_exists {T : Finset ℝ} {i : ℕ} (hi : i < T.card) :
    ∃ x ∈ T, below T x = i := by
  have he : T.image (below T) = range T.card := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (below_bound hx)
    · rw [card_image_of_injOn (below_inj T),card_range]
  exact mem_image.mp (he.symm ▸ mem_range.mpr hi : i ∈ T.image (below T))

private theorem below_partition (T : Finset ℝ) (y : ℝ) :
    below T y + (T.filter fun z => y ≤ z).card = T.card := by
  simpa only [below,not_lt] using
    (card_filter_add_card_filter_not (s := T) (fun z => z < y))

private theorem simple_mult {p : Poly} (hp : p ≠ 0) {t : ℝ} (ht : t ∉ collisionTimes p)
    {x : ℝ} (hx : x ∈ (W t p).roots.toFinset) : rootMultiplicity x (W t p) = 1 := by
  have hn := W_ne_zero hp t
  have hpos := (rootMultiplicity_pos hn).mpr ((mem_roots hn).mp (Multiset.mem_toFinset.mp hx))
  have hnlt : ¬ 1 < rootMultiplicity x (W t p) :=
    fun h => ht ⟨x,(one_lt_rootMultiplicity_iff_isRoot hn).mp h⟩
  omega

private theorem simple_crossing {p : Poly} (hp : p ≠ 0) {t : ℝ} (ht : t ∉ collisionTimes p) :
    crossing (W t p) = (W t p).roots.toFinset := by
  apply filter_eq_self.mpr
  intro x hx
  rw [simple_mult hp ht hx]
  decide

private theorem simple_count {p : Poly} (hp : p ≠ 0) {t : ℝ} (ht : t ∉ collisionTimes p) :
    ∀ᶠ s in 𝓝 t, rootsAt p s = rootsAt p t := by
  have hc : Clear Set.univ (W t p) := by simp [Clear]
  have hm : mass Set.univ (W t p) = rootsAt p t := by
    simp only [mass,Set.mem_univ,filter_true,rootsAt]
    calc
      _ = ∑ _x ∈ (W t p).roots.toFinset, (1 : ℕ) :=
        sum_congr rfl (fun _ hx => simple_mult hp ht hx)
      _ = _ := by simp
  filter_upwards [local_counts hp hc] with s hs
  rw [hm] at hs
  simp only [tally,changes,simple_crossing hp ht,Set.mem_univ,filter_true,rootsAt] at hs
  exact le_antisymm hs.2 hs.1

theorem constant_count {p : Poly} {l r a b : ℝ} (hp : p ≠ 0)
    (hfree : ∀ t ∈ Set.Ioo l r, t ∉ collisionTimes p)
    (ha : a ∈ Set.Ioo l r) (hb : b ∈ Set.Ioo l r) : rootsAt p a = rootsAt p b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha (le_of_not_ge hab)).symm
  let f := fun s => if rootsAt p a = rootsAt p s then 0 else (1 : ℕ)
  have h : f b ≤ f a := by
    apply propagate hab
    intro t ht
    have ht' : t ∈ Set.Ioo l r := ⟨ha.1.trans_le ht.1,ht.2.trans_lt hb.2⟩
    filter_upwards [simple_count hp (hfree t ht')] with s hs
    simp [f,hs]
  by_contra hn
  simp [f,hn] at h

private theorem simple_open {p : Poly} (hp : p ≠ 0) {t : ℝ} (ht : t ∉ collisionTimes p)
    {S : Set ℝ} (hS : IsOpen S) :
    ∀ᶠ s in 𝓝 t, tally S (W t p) ≤ tally S (W s p) := by
  have h := lower_cell (P := fun s => W s p) (t := t) (S := S)
    (fun x => (time_deriv p x t).continuousAt) (fun _ _ hx => hS.mem_nhds hx)
  unfold changes at h
  rw [simple_crossing hp ht] at h
  exact h

private theorem place_right {T V : Finset ℝ} {x y b : ℝ}
    (hx : x ∈ T) (he : below T x = below V y) (hb : x < b)
    (h : (T.filter fun z => z < b).card ≤ (V.filter fun z => z < b).card) : y < b := by
  by_contra! hn
  have hsub : (V.filter fun z => z < b) ⊆ (V.filter fun z => z < y) := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,hz'.trans_le hn⟩
  exact (below_lt hx hb).not_ge ((h.trans (card_le_card hsub)).trans_eq he.symm)

private theorem place_left {T V : Finset ℝ} {x y a : ℝ}
    (hy : y ∈ V) (he : below T x = below V y) (hc : T.card = V.card) (ha : a < x)
    (h : (T.filter fun z => a < z).card ≤ (V.filter fun z => a < z).card) : a < y := by
  by_contra! hn
  have h₁ : (T.filter fun z => x ≤ z).card ≤ (T.filter fun z => a < z).card := by
    apply card_le_card
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,ha.trans_le hz'⟩
  have h₂ : (V.filter fun z => a < z).card < (V.filter fun z => y ≤ z).card := by
    apply card_lt_card
    constructor
    · intro z hz
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz,hn.trans hz'.le⟩
    · intro hsub
      exact hn.not_gt (mem_filter.mp (hsub (mem_filter.mpr ⟨hy,le_rfl⟩))).2
  have ht := below_partition T x
  have hv := below_partition V y
  omega

/-- Any prescribed real root continues throughout an interval of
simple roots, by selecting the same order statistic in every slice. -/
theorem continuous_branch {p : Poly} {l r u z : ℝ} (hp : p ≠ 0)
    (hfree : ∀ t ∈ Set.Ioo l r, t ∉ collisionTimes p)
    (hu : u ∈ Set.Ioo l r) (hz : (W u p).eval z = 0) :
    ∃ x : ℝ → ℝ, x u = z ∧ ContinuousOn x (Set.Ioo l r) ∧
      (∀ t ∈ Set.Ioo l r, (W t p).eval (x t) = 0) ∧
      ∀ t ∈ Set.Ioo l r, (derivative (W t p)).eval (x t) ≠ 0 := by
  classical
  let R := fun t => (W t p).roots.toFinset
  have hmem : z ∈ R u := Multiset.mem_toFinset.mpr ((mem_roots (W_ne_zero hp u)).mpr hz)
  let i := below (R u) z
  have hi (t : ℝ) (ht : t ∈ Set.Ioo l r) : ∃ w ∈ R t, below (R t) w = i := by
    apply below_exists
    exact (below_bound hmem).trans_eq (constant_count hp hfree hu ht)
  choose! x hx hi' using hi
  have hroot (t : ℝ) (ht : t ∈ Set.Ioo l r) : (W t p).eval (x t) = 0 :=
    (mem_roots (W_ne_zero hp t)).mp (Multiset.mem_toFinset.mp (hx t ht))
  refine ⟨x,below_inj (R u) (hx u hu) hmem (hi' u hu),?_,hroot,?_⟩
  · intro t ht
    apply ContinuousAt.continuousWithinAt
    apply Metric.tendsto_nhds.mpr
    intro δ hd
    have hf := hfree t ht
    have hlo := simple_open hp hf (isOpen_Ioi (a := x t - δ))
    have hhi := simple_open hp hf (isOpen_Iio (a := x t + δ))
    filter_upwards [isOpen_Ioo.mem_nhds ht,hlo,hhi] with s hs h₁ h₂
    have he := (hi' t ht).trans (hi' s hs).symm
    have hc : (R t).card = (R s).card := constant_count hp hfree ht hs
    have ha := place_left (a := x t - δ) (hx s hs) he hc (by linarith) h₁
    have hb := place_right (b := x t + δ) (hx t ht) he (by linarith) h₂
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  · intro t ht he
    exact hfree t ht ⟨x t,hroot t ht,he⟩

end GMM.Roots
end
#print axioms GMM.Roots.continuous_branch
end PartContinuousBranch

section PartSmoothCut
noncomputable section
namespace GMM.Branch
open Polynomial GMM.Interpolation GMM.Roots
local notation "Poly" => Polynomial ℝ
local notation "D" => (Polynomial.derivative (R := ℝ) : Poly → Poly)

/-- Away from at most n collision times for the spatial derivative, every
critical point extends to a smooth branch over the whole open interval. -/
theorem smooth_cut {p : Poly} {n : ℕ} (hp : D p ≠ 0) (hd : p.natDegree ≤ n) :
    ∃ S : Finset ℝ, S.card ≤ n ∧ ∀ l r : ℝ, (∀ t ∈ Set.Ioo l r, t ∉ S) →
      ∀ u ∈ Set.Ioo l r, ∀ z : ℝ, (D (W u p)).eval z = 0 →
      ∃ x v w, x u = z ∧ Smooth p l r x v w := by
  classical
  refine ⟨(finitely_many hp).toFinset,?_,?_⟩
  · have hpos : p.natDegree ≠ 0 := by
      intro hz
      apply hp
      rw [eq_C_of_natDegree_eq_zero hz,derivative_C]
    exact (card_times hp).trans (by have h := natDegree_derivative_le p; omega)
  · intro l r hfree u hu z hz
    have hf (s : ℝ) (hs : s ∈ Set.Ioo l r) : s ∉ collisionTimes (D p) :=
      fun h => hfree s hs ((finitely_many hp).mem_toFinset.mpr h)
    rw [derivative_W] at hz
    obtain ⟨x,hx,hc,hr,hs⟩ := continuous_branch hp hf hu hz
    obtain ⟨v,w,hsm⟩ := smooth_of_continuous hc hr hs
    exact ⟨x,v,w,hx,hsm⟩

#print axioms GMM.Branch.smooth_cut
end GMM.Branch
end
end PartSmoothCut

section PartFinalHeat
noncomputable section
namespace GMM.Branch
open Polynomial Finset GMM.Interpolation
local notation "Poly" => Polynomial ℝ

/-- Uniform cuts for simple-root continuation and all the scalar tests. -/
theorem sign_tests (p : Poly) (hp : 0 < p.natDegree) (η h : ℝ) :
    SignTests p p.natDegree 64 η h := by
  classical
  have hder : derivative p ≠ 0 := derivative_ne_zero.mpr (by omega)
  obtain ⟨T,ht,hcut⟩ := smooth_cut hder le_rfl
  choose S hS htest using test_cert p hp η
  let U : ℕ → Finset ℝ
    | 0 => T
    | i+1 => S i
  intro _ _ _
  refine ⟨U,?_,?_,?_⟩
  · intro i _
    have hb : (U i).card ≤ 64 * p.natDegree^2 := by
      cases i with
      | zero =>
        change T.card ≤ _
        nlinarith
      | succ i => exact hS i
    exact_mod_cast hb
  · intro l r _ _ _ hfree
    exact hcut l r hfree
  · intro i _ l r _ _ _ hfree
    exact htest i l r hfree

#print axioms GMM.Branch.sign_tests
end GMM.Branch
end
end PartFinalHeat

section PartVerticalQuant
noncomputable section
namespace GMM.Cuts
open Polynomial Finset GMM.Interpolation
local notation "Poly" => Polynomial ℝ
local notation "D" => (Polynomial.derivative (R := ℝ) : Poly → Poly)

/-- A single vertical boundary in a prescribed spatial bin. On this boundary
the heat polynomial stays away from every level in the closed interval
[-η,η] throughout the strip. -/
theorem vertical {p : Poly} {n : ℕ} {A a L η h : ℝ} (hp : p.natDegree ≤ n)
    (hc : coeffNorm p = 1) (ha : -2 ≤ a) (hb : a + L ≤ 2) (hL : 0 < L)
    (hL' : L ≤ 1) (hA : |A| ≤ 2)
    (hstep : h * (4*((n:ℝ)+1)^2/L)^2 ≤ 1/4)
    (hη : 2*η * (((n:ℝ)+1)^2 * 3^(n+1) * (4*((n:ℝ)+1)^2/L)^n) < 1) :
    ∃ x, a < x ∧ x < a + L ∧ ∀ t, A ≤ t → t ≤ A+2*h → η < |(W t p).eval x| := by
  have hn : p ≠ 0 := by
    intro hz
    rw [hz] at hc
    simp [coeffNorm] at hc
  have hd : (W A p).natDegree ≤ n := (MixedTime.heat_top p A p.natDegree).1.trans hp
  obtain ⟨x,hl,hu,_,hdx⟩ := good_point (a := a) hd (MixedTime.W_ne_zero hn A) hL
  have hx : |x| ≤ 2 := abs_le.mpr ⟨ha.trans hl.le,hu.le.trans hb⟩
  let M := 4*((n:ℝ)+1)^2/L
  have hM : 1 ≤ M := by
    unfold M
    rw [le_div_iff₀ hL]
    nlinarith [Nat.cast_nonneg (α := ℝ) n,sq_nonneg (n:ℝ)]
  have hder (j : ℕ) (hj : j ≤ n) :
      |(D^[j] (W A p)).eval x| ≤ M^n * |(W A p).eval x| :=
    (hdx j).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM hj) (abs_nonneg _))
  have hrec := Branch.recover hp hx hA (by positivity) hder
  rw [hc, ← mul_assoc] at hrec
  have hm : 2*η < |(W A p).eval x| := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ ((n:ℝ)+1)^2 * 3^(n+1) * M^n by positivity)
    exact hη.trans_le (hrec.trans_eq (mul_comm _ _))
  refine ⟨x,hl,hu,?_⟩
  intro t ht hu'
  have hh := stable hdx (sub_nonneg.mpr ht)
    ((mul_le_mul_of_nonneg_right (show (t-A)/2 ≤ h by linarith) (sq_nonneg _)).trans hstep)
  rw [W_comp,sub_add_cancel] at hh
  linarith

#print axioms GMM.Cuts.vertical
end GMM.Cuts
end
end PartVerticalQuant

section PartCutCells
noncomputable section
namespace GMM.Cuts
open Polynomial Finset Filter GMM.Interpolation
open scoped Topology
local notation "Poly" => Polynomial ℝ

/-- Away from the endpoints, membership in an open interval is locally constant. -/
theorem stable_membership {x a b : ℝ} (ha : x ≠ a) (hb : x ≠ b) :
    ∀ᶠ y in 𝓝 x, y ∈ Set.Ioo a b ↔ x ∈ Set.Ioo a b := by
  rcases lt_or_gt_of_ne ha with h|h
  · filter_upwards [Iio_mem_nhds h] with y hy
    exact iff_of_false (fun h' => (not_lt_of_ge (le_of_lt hy)) h'.1)
      (fun h' => (not_lt_of_ge h.le) h'.1)
  rcases lt_or_gt_of_ne hb with h'|h'
  · filter_upwards [Ioo_mem_nhds h h'] with y hy
    exact iff_of_true hy ⟨h,h'⟩
  · filter_upwards [Ioi_mem_nhds h'] with y hy
    exact iff_of_false (fun hz => (not_lt_of_ge (le_of_lt hy)) hz.2)
      (fun hz => (not_lt_of_ge h'.le) hz.2)

/-- A finite subcover by short intervals with admissible endpoints suffices.
The code of a point is its vector of membership bits for these intervals.
Cells need not be connected. -/
theorem cut_cells {E : ℝ → Prop} {Δ : ℝ} (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1)
    (h : ∀ a : ℝ, -2 ≤ a → a+Δ/4 ≤ 2 → ∃ x, a < x ∧ x < a+Δ/4 ∧ E x) :
    ∃ (k : ℕ) (g : ℝ → Fin k),
      (∀ x y, |x| ≤ 1 → g x = g y → |x-y| < Δ) ∧
      (∀ x, ¬ E x → ∀ᶠ y in 𝓝 x, g y = g x) := by
  classical
  let I := Set.Icc (-1:ℝ) 1
  have hL (x : I) : ∃ z, (x:ℝ)-Δ/4 < z ∧ z < (x:ℝ) ∧ E z := by
    obtain ⟨z,hz,hu,he⟩ := h ((x:ℝ)-Δ/4) (by linarith [x.property.1])
      (by linarith [x.property.2])
    exact ⟨z,hz,by linarith,he⟩
  have hR (x : I) : ∃ z, (x:ℝ) < z ∧ z < (x:ℝ)+Δ/4 ∧ E z :=
    h x (by linarith [x.property.1]) (by linarith [x.property.2])
  choose l hl using hL
  choose r hr using hR
  let U (i : I) := Set.Ioo (l i) (r i)
  have hcover : I ⊆ ⋃ i, U i := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,(hl ⟨x,hx⟩).2.1,(hr ⟨x,hx⟩).1⟩
  have hcompact : IsCompact I := isCompact_Icc
  obtain ⟨s,hs⟩ := hcompact.elim_finite_subcover U (fun _ => isOpen_Ioo) hcover
  let code (x : ℝ) (i : s) : Bool := decide (x ∈ U i.val)
  let e := Fintype.equivFin (↥s → Bool)
  refine ⟨_,fun x => e (code x),?_,?_⟩
  · intro x y hx hxy
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs (abs_le.mp hx))
    obtain ⟨hi',hxi⟩ := Set.mem_iUnion.mp hi
    have hc := congrFun (e.injective hxy) (⟨i,hi'⟩ : s)
    have hyi : y ∈ U i := by
      apply of_decide_eq_true
      exact hc.symm.trans (decide_eq_true hxi)
    have hl' := (hl i).1
    have hr' := (hr i).2.1
    exact abs_lt.mpr ⟨by linarith [hxi.1,hyi.2],by linarith [hxi.2,hyi.1]⟩
  · intro x hx
    have hall (i : s) : ∀ᶠ y in 𝓝 x, y ∈ U i.val ↔ x ∈ U i.val :=
      stable_membership (fun he => hx (he.symm ▸ (hl i.val).2.2))
        (fun he => hx (he.symm ▸ (hr i.val).2.2))
    filter_upwards [Filter.eventually_all.mpr hall] with y hy
    apply congrArg e
    funext i
    unfold code
    by_cases ht : x ∈ U i.val
    · simp [ht,(hy i).mpr ht]
    · simp [ht,mt (hy i).mp ht]

/-- The boundary encodings used on a time strip. Any root at a level in
[0,η] has a neighborhood on which the encoding is constant. -/
theorem partition {p : Poly} {n : ℕ} {Δ η h A B : ℝ} (hp : p.natDegree ≤ n)
    (hc : coeffNorm p = 1) (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1)
    (hstep : h * (16*((n:ℝ)+1)^2/Δ)^2 ≤ 1/4)
    (hη : 2*η * (((n:ℝ)+1)^2 * 3^(n+1) * (16*((n:ℝ)+1)^2/Δ)^n) < 1)
    (hA : |A| ≤ 2) (hB : B-A ≤ 2*h) :
    ∃ (k : ℕ) (g : ℝ → Fin k),
      (∀ x y, |x| ≤ 1 → g x = g y → |x-y| < Δ) ∧
      (∀ t ∈ Set.Icc A B, ∀ c ∈ Set.Icc (0:ℝ) η, ∀ x ∈ (W t p - C c).roots.toFinset,
        ∀ᶠ y in 𝓝 x, g y = g x) := by
  let E (x : ℝ) := ∀ t, A ≤ t → t ≤ A+2*h → η < |(W t p).eval x|
  have eq : 4*((n:ℝ)+1)^2/(Δ/4) = 16*((n:ℝ)+1)^2/Δ := by ring
  have h (a : ℝ) (ha : -2 ≤ a) (hb : a+Δ/4 ≤ 2) :
      ∃ x, a < x ∧ x < a+Δ/4 ∧ E x :=
    vertical hp hc ha hb (by positivity) (by linarith) hA (by rwa [eq]) (by rwa [eq])
  obtain ⟨k,g,hdiam,hlocal⟩ := cut_cells hΔ hΔ' h
  refine ⟨k,g,hdiam,?_⟩
  intro t ht c hc' x hx
  apply hlocal
  intro he
  have hz := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
  change (W t p - C c).eval x = 0 at hz
  rw [eval_sub,eval_C,sub_eq_zero] at hz
  have hr := he t ht.1 (by linarith [ht.2])
  rw [hz,abs_of_nonneg hc'.1] at hr
  exact (not_lt_of_ge hc'.2) hr

#print axioms GMM.Cuts.partition
end GMM.Cuts
end
end PartCutCells

section PartLevels
namespace GMM.Roots
noncomputable section
open Polynomial Finset Filter
open scoped Topology
local notation "D" => (Polynomial.derivative (R := ℝ) : Polynomial ℝ → Polynomial ℝ)

/-! Horizontal transfer for varying polynomial levels. Roots in the
interior of the cell are simple throughout the level interval. No roots
on either side touch its boundary. -/

/-- Multiplicity one makes all three counting conventions agree. -/
theorem regular_counts {p : Polynomial ℝ} (hp : p ≠ 0) {S : Set ℝ}
    (h : ∀ x ∈ p.roots.toFinset, x ∈ S → (derivative p).eval x ≠ 0) :
    changes S p = tally S p ∧ mass S p = tally S p := by
  classical
  have hs (x : ℝ) (hx : x ∈ p.roots.toFinset) (hxS : x ∈ S) :
      rootMultiplicity x p = 1 := by
    have hr := (mem_roots hp).mp (Multiset.mem_toFinset.mp hx)
    have hlo := (rootMultiplicity_pos hp).mpr hr
    have hhi : ¬ 1 < rootMultiplicity x p :=
      fun hc => h x hx hxS ((one_lt_rootMultiplicity_iff_isRoot hp).mp hc).2
    omega
  constructor
  · unfold changes tally
    refine congrArg Finset.card ?_
    ext x
    rw [mem_filter,mem_filter]
    constructor
    · exact fun he => ⟨(mem_filter.mp he.1).1,he.2⟩
    · intro he
      exact ⟨mem_crossing.mpr (by rw [hs x he.1 he.2]; simp),he.2⟩
  · unfold mass tally
    calc
      _ = ∑ _x ∈ p.roots.toFinset.filter (fun x => x ∈ S), (1:ℕ) := by
        refine sum_congr rfl ?_
        intro x hx
        exact hs x (mem_filter.mp hx).1 (mem_filter.mp hx).2
      _ = _ := by simp

theorem level_continuous (p : Polynomial ℝ) (i : ℕ) :
    Continuous (fun z : ℝ × ℝ => (D^[i] (p - C z.1)).eval z.2) := by
  cases i with
  | zero =>
    simp only [Function.iterate_zero_apply,eval_sub,eval_C]
    exact (p.continuous.comp continuous_snd).sub continuous_fst
  | succ i =>
    simp only [Function.iterate_succ_apply,derivative_sub,derivative_C,sub_zero]
    exact (D^[i] (derivative p)).continuous.comp continuous_snd

/-- The root count in S is unchanged by moving the level from 0 to α
whenever no critical value is encountered in S and no boundary is hit. -/
theorem transfer {p : Polynomial ℝ} (hp : 0 < p.natDegree) {S : Set ℝ} {α : ℝ}
    (ha : 0 ≤ α)
    (hbd : ∀ t ∈ Set.Icc (0:ℝ) α, ∀ x ∈ (p - C t).roots.toFinset,
      (x ∈ S → S ∈ 𝓝 x) ∧ (x ∉ S → Sᶜ ∈ 𝓝 x))
    (hreg : ∀ x ∈ S, p.eval x ∈ Set.Icc (0:ℝ) α → (derivative p).eval x ≠ 0) :
    tally S (p - C α) = tally S (p - C 0) := by
  let P := fun t : ℝ => p - C t
  have hcont (t x : ℝ) : ContinuousAt (fun s => (P s).eval x) t := by
    simp only [P, eval_sub, eval_C]
    exact (continuous_const.sub continuous_id).continuousAt
  have hlocal (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) α) :
      ∀ᶠ s in 𝓝 t, tally S (P s) = tally S (P t) := by
    have hd : 0 < (P t).natDegree := by rwa [show P t = p - C t from rfl,natDegree_sub_C]
    have hne : P t ≠ 0 := ne_zero_of_natDegree_gt hd
    have hs : ∀ x ∈ (P t).roots.toFinset, x ∈ S → (derivative (P t)).eval x ≠ 0 := by
      intro x hx hxS
      have he : (p - C t).eval x = 0 := (mem_roots hne).mp (Multiset.mem_toFinset.mp hx)
      rw [eval_sub,eval_C,sub_eq_zero] at he
      simp only [P,derivative_sub,derivative_C,sub_zero]
      exact hreg _ hxS (by rw [he]; exact ht)
    obtain ⟨hl,hu⟩ := regular_counts hne hs
    have lo := lower_cell (P := P) (S := S) (hcont t) (fun x hx => (hbd t ht x hx).1)
    have hi := upper_cell (P := P) (S := S) hne (level_continuous p)
      (trapped_level p hp) (fun x hx => (hbd t ht x hx).2)
    rw [hl] at lo
    rw [hu] at hi
    exact (hi.and lo).mono (fun _ h => le_antisymm h.1 h.2)
  have : PreconnectedSpace (Set.Icc (0:ℝ) α) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let f := fun t : Set.Icc (0:ℝ) α => tally S (P t.1)
  have hc : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr ?_
    intro t
    have hsub : Tendsto (fun s : Set.Icc (0:ℝ) α => s.1) (𝓝 t) (𝓝 t.1) :=
      continuous_subtype_val.continuousAt
    exact hsub.eventually (hlocal t.1 t.2)
  exact hc.apply_eq_of_preconnectedSpace ⟨α,ha,le_rfl⟩ ⟨0,le_rfl,ha⟩

end
end GMM.Roots
#print axioms GMM.Roots.transfer
end PartLevels

section PartSpatial
noncomputable section
namespace GMM.Cuts
open Polynomial Finset Filter GMM.Interpolation GMM.MixedTime
open scoped Topology
local notation "Poly" => Polynomial ℝ

theorem degree_positive {p : Poly} (hp : 0 < p.natDegree) (t : ℝ) :
    0 < (W t p).natDegree := by
  by_contra hn
  have h := (heat_top p t p.natDegree).2
  change (W t p).coeff p.natDegree = _ at h
  have hlt : (W t p).natDegree < p.natDegree := by omega
  rw [coeff_eq_zero_of_natDegree_lt hlt,coeff_natDegree] at h
  exact (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp)) h.symm

private theorem tally_eq {k : ℕ} (g : ℝ → Fin k) (j : Fin k) (p : Poly) (t c : ℝ) :
    Roots.tally {x | g x = j} (W t p - C c) = cellRoots g p c j t := by
  unfold Roots.tally cellRoots
  apply congrArg Finset.card
  ext x
  simp

private theorem near {k : ℕ} {g : ℝ → Fin k} {x : ℝ}
    (h : ∀ᶠ y in 𝓝 x, g y = g x) (j : Fin k) :
    (g x = j → {y | g y = j} ∈ 𝓝 x) ∧ (g x ≠ j → {y | g y ≠ j} ∈ 𝓝 x) := by
  exact ⟨fun e => h.mono fun _ hy => hy.trans e,fun e => h.mono fun _ hy hz => e (hy.symm.trans hz)⟩

/-- Build the spatial partition on an arbitrary strip. The clear vertical lines
follow from real polynomial interpolation. Horizontal transfer only uses the
regularity of the two time boundaries. -/
theorem spatial {p : Poly} {n : ℕ} {Δ η h : ℝ} (hp : p.natDegree ≤ n)
    (hpos : 0 < p.natDegree) (hc : coeffNorm p = 1) (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1)
    (he : 0 ≤ η) (hstep : h * (16*((n:ℝ)+1)^2/Δ)^2 ≤ 1/4)
    (hη : 2*η * (((n:ℝ)+1)^2 * 3^(n+1) * (16*((n:ℝ)+1)^2/Δ)^n) < 1) :
    SpatialPartition p Δ η h := by
  intro A B ha hab hb hwidth hregA hregB
  have hA : |A| ≤ 2 := abs_le.mpr ⟨ha,hab.le.trans hb⟩
  obtain ⟨k,g,hdiam,hnear⟩ := partition hp hc hΔ hΔ' hstep hη hA hwidth
  have hlocal (c : ℝ) (hc' : c ∈ Set.Icc (0:ℝ) η) (j : Fin k) :
      CellLaw g p c j A B :=
    Roots.cell_law g hpos c j A B
      (fun t ht x hx => near (hnear t ht c hc' x hx) j)
  refine ⟨k,g,hdiam,hlocal 0 ⟨le_rfl,he⟩,?_⟩
  rintro j ⟨z,hz,hzj⟩ α hα hαη
  have transfer (t : ℝ) (ht : t ∈ Set.Icc A B) (hreg : RegularTime p η t) :
      cellRoots g p α j t = cellRoots g p 0 j t := by
    rw [← tally_eq, ← tally_eq]
    refine Roots.transfer (degree_positive hpos t) hα.le ?_ ?_
    · intro c hcc x hx
      exact near (hnear t ht c ⟨hcc.1,hcc.2.trans hαη⟩ x hx) j
    · intro x hx hvalue hzero
      have hd := hdiam z x hz (hzj.trans (show g x = j from hx).symm)
      have hx' : |x| ≤ 2 := by
        rw [abs_lt] at hd
        rw [abs_le] at hz ⊢
        constructor <;> linarith
      have hh := hreg x hx' hzero
      rw [abs_of_nonneg hvalue.1] at hh
      exact (not_lt_of_ge (hvalue.2.trans hαη)) hh
  exact ⟨hlocal α ⟨hα.le,hαη⟩ j, transfer A ⟨le_rfl,hab.le⟩ hregA,
    transfer B ⟨hab.le,le_rfl⟩ hregB⟩

#print axioms GMM.Cuts.spatial
end GMM.Cuts
end
end PartSpatial

section PartQuantitative
noncomputable section
namespace GMM.Transport
open Polynomial GMM.Branch GMM.MixedTime

private theorem scale_le {s n : ℕ} {C : ℝ} (hs : 1 ≤ s) (hC : 1000000 ≤ C)
    (hns : n ≤ 2*s-2) :
    32*((n:ℝ)+1)^2 * (100*(10*64)*(n:ℝ))^6 ≤ (C*s)^8 := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hu : (n:ℝ)+1 ≤ 2*s := by exact_mod_cast (show n+1 ≤ 2*s by omega)
  have hx := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α := ℝ) s)
  have h₁ : 32*((n:ℝ)+1)^2 ≤ (C*s)^2 := by
    calc
      _ ≤ (6*((n:ℝ)+1))^2 := by nlinarith [sq_nonneg ((n:ℝ)+1)]
      _ ≤ (C*s)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
  have h₂ : (100*(10*64)*(n:ℝ))^6 ≤ (C*s)^6 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  exact (mul_le_mul h₁ h₂ (by positivity) (sq_nonneg _)).trans_eq (pow_add _ 2 6).symm

private theorem threshold_le {s n : ℕ} {C Δ : ℝ}
    (hs : 1 ≤ s) (hC : 1000000 ≤ C) (hns : n ≤ 2*s-2) (hn : 1 ≤ n)
    (hd : 0 < Δ) (hd' : Δ ≤ 1) :
    ((C*s)^(16*s) * (Δ⁻¹)^(2*s-2))⁻¹ ≤
      (Δ/(32*((n:ℝ)+1)^2)/(100*(10*64)*(n:ℝ))^6)^n := by
  have hinv : 1 ≤ Δ⁻¹ := by simpa using (inv_le_inv₀ zero_lt_one hd).mpr hd'
  have hc : 1 ≤ C*s :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by exact_mod_cast hs)
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have heq : Δ/(32*((n:ℝ)+1)^2)/(100*(10*64)*(n:ℝ))^6 =
      (32*((n:ℝ)+1)^2*(100*(10*64)*(n:ℝ))^6*Δ⁻¹)⁻¹ := by
    field_simp
  rw [heq]
  conv_rhs => rw [inv_pow]
  refine inv_anti₀ (by positivity) ?_
  rw [mul_pow]
  refine mul_le_mul ?_ (pow_le_pow_right₀ hinv hns) (by positivity)
    (pow_nonneg (by linarith) _)
  apply (pow_le_pow_left₀ (by positivity) (scale_le hs hC hns) n).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ hc (by omega)

private theorem boundary_margin {n : ℕ} {Δ η : ℝ}
    (hn : 1 ≤ n) (hd : 0 < Δ)
    (hsmall : η ≤ (Δ/(32*((n:ℝ)+1)^2)/(100*(10*64)*(n:ℝ))^6)^n) :
    2*η * (((n:ℝ)+1)^2 * 3^(n+1) * (16*((n:ℝ)+1)^2/Δ)^n) < 1 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0:ℝ) < n := by linarith
  let A := Δ/(32*((n:ℝ)+1)^2)/(100*(10*64)*(n:ℝ))^6
  let B := 16*((n:ℝ)+1)^2/Δ
  have ht : A * (36 * B) ≤ 1/4 := by
    calc
      A * (36 * B) = 18/(100*(10*64)*(n:ℝ))^6 := by unfold A B; field_simp; ring
      _ ≤ 18/(100*(10*64)*(1:ℝ))^6 := by gcongr
      _ ≤ 1/4 := by norm_num
  calc
    _ ≤ 2*A^n * (36^n * B^n) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hsmall (by norm_num))
        (mul_le_mul_of_nonneg_right (overhead hn) (by positivity)) (by positivity) (by positivity)
    _ = 2 * (A * (36 * B))^n := by rw [mul_pow,mul_pow,mul_assoc]
    _ ≤ 2 * (1/4:ℝ)^n := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ht _) (by norm_num)
    _ ≤ 2 * (1/4:ℝ)^1 := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (by norm_num)
    _ < 1 := by norm_num

/-- A uniform mesh bound with an explicit constant. The same height works
for all nodes and for both the horizontal and vertical partitions. -/
theorem localHeat_explicit {s : ℕ} {C : ℝ} (hs : 1 ≤ s) (hC : 1000000 ≤ C)
    (hsigns : ∀ p : Polynomial ℝ, 0 < p.natDegree → ∀ η h : ℝ,
      SignTests p p.natDegree 64 η h) :
    LocalHeat s (2*s-2) ((C*s)^(16*s)) := by
  intro Δ hd hd' p hp hps hc
  let n := p.natDegree
  let u := Δ/(32*((n:ℝ)+1)^2)
  let η := ((C*s)^(16*s) * (Δ⁻¹)^(2*s-2))⁻¹
  have hu : 0 < u := by unfold u; positivity
  have hc' : 0 < C := by linarith
  have he : 0 ≤ η := by unfold η; positivity
  have hsmall : η ≤ (u/(100*(10*64)*(n:ℝ))^6)^n := threshold_le hs hC hps hp hd hd'
  have hu' : u ≤ Δ/4 := by
    apply div_le_div_of_nonneg_left hd.le (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n:ℝ)]
  have hw : 2*u^2 < Δ^2 := by
    nlinarith [pow_le_pow_left₀ hu.le hu' 2, pow_pos hd 2]
  have ht : u^2 * (16*((n:ℝ)+1)^2/Δ)^2 ≤ 1/4 := by
    apply le_of_eq
    unfold u
    field_simp
    ring
  refine ⟨u^2, sq_pos_of_pos hu, hw.le.trans (by nlinarith), hw, ?_, ?_⟩
  · apply timeSelector rfl hp hc (show (1:ℝ) ≤ 10*64 by norm_num)
      (sq_pos_of_pos hu) he _ ((hsigns p hp η (u^2)).decomposition hp (by norm_num))
    rw [Real.sqrt_sq hu.le]
    exact hsmall
  · exact Cuts.spatial le_rfl hp hc hd hd' he ht (boundary_margin hp hd hsmall)

#print axioms GMM.Transport.localHeat_explicit
end GMM.Transport
end
end PartQuantitative

section PartGeneralTransport
noncomputable section
namespace GMM
open Polynomial Interpolation

/-- Quantitative regular time with no small critical value. The excluded finite
set and interval are quantified in TimeSelector. -/
theorem MixedTime.regular_time {p : Polynomial ℝ} {h : ℝ}
    (hp : 0 < p.natDegree) (hn : coeffNorm p = 1) (hh : 0 < h) :
    MixedTime.TimeSelector p ((Real.sqrt h / (64000*p.natDegree)^6)^p.natDegree) h := by
  have hdec := (Branch.sign_tests p hp ((Real.sqrt h /
    (64000*p.natDegree)^6)^p.natDegree) h).decomposition hp (by norm_num)
  exact Branch.timeSelector rfl hp hn (by norm_num) hh (by positivity) (by norm_num) hdec

namespace Transport
open MeasureTheory

theorem mesh_general {s : ℕ} {C : ℝ} (hs : 1 ≤ s) (hC : 1000000 ≤ C) :
    UniformMesh s (2*s-2) ((C*s)^(16*s)) :=
  uniformMesh_of_local (localHeat_explicit hs hC Branch.sign_tests)

theorem cut_general {s : ℕ} {C : ℝ} (hs : 1 ≤ s) (hC : 1000000 ≤ C) :
    CutBound s (2*s-2) ((C*s)^(16*s)) :=
  cutBound_of_mesh (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (by linarith) (by exact_mod_cast hs))) le_rfl (mesh_general hs hC)

theorem cut_4k {k : ℕ} {C : ℝ} (hk : 1 ≤ k) (hC : 2000000 ≤ C) :
    CutBound (2*k) (4*k-2) ((C*k)^(32*k)) := by
  have hc := cut_general (s := 2*k) (C := C/2) (by omega) (by linarith)
  rw [show 2*(2*k) = 4*k by ring, show 16*(2*k) = 32*k by ring,
    show C/2 * ((2*k:ℕ):ℝ) = C*k by push_cast; ring] at hc
  exact hc

/-- Arbitrary real means and nonnegative variances. Both measures are given on
their common union of support points. The moment condition includes mass. -/
theorem quantiles_by_moments {s : Finset Node} {H C ε : ℝ} {k : ℕ} {u v : Node → ℝ}
    (hH : 1 ≤ H) (hC : 2000000 ≤ C) (hε : 0 ≤ ε) (hk : 1 ≤ k) (hcard : s.card ≤ 2*k)
    (hs : ∀ z ∈ s, 0 ≤ z.2 ∧ z.2 ≤ H)
    (hu : ∀ z ∈ s, 0 ≤ u z) (hv : ∀ z ∈ s, 0 ≤ v z)
    (hm : ∀ j ≤ 4*k-2, |(∫ x : ℝ, x^j ∂scalarLaw s u) -
        (∫ x : ℝ, x^j ∂scalarLaw s v)| ≤ ε) :
    ∫ t in Set.Ioo (0 : ℝ) 1, |stack s H u t - stack s H v t| ^ (4*k-2) ≤
      (C*k)^(40*k) * (8*H)^(4*k-2) * ε :=
  transport_scalarLaws hH (by linarith) hε hk hcard hs hu hv (cut_4k hk hC) hm

end Transport

/-- Interpolate across a cut with one distinguished node (y,z) of maximal
time and n other nodes. The other label may have unbounded means. -/
theorem MixedTime.interpolate {n : ℕ} (x t : Fin n → ℝ) (y z : ℝ)
    (hd : Function.Injective (fun i => (x i,t i)))
    (he : ∀ i, (x i,t i) ≠ (y,z)) (ht : ∀ i, t i ≤ z)
    (hs : ∀ i, |t i| ≤ 1) (hz : |z| ≤ 1)
    (S : Finset (ℝ × ℝ)) (L : ℝ × ℝ → Prop) [DecidablePred L]
    (hi : ∀ i, (x i,t i) ∈ S) (hy : (y,z) ∈ S)
    (Δ C : ℝ) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hC : 1000000 ≤ C)
    (hw : ∀ u ∈ S, L u → |u.1| ≤ 1)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, L u → ¬ L v →
      Δ ≤ max |u.1-v.1| (Real.sqrt |u.2-v.2|)) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ 2*n ∧
      coeffNorm p ≤ (C*((n:ℝ)+1))^(16*(n+1)) * (Δ⁻¹)^(2*n) ∧
      (∀ i, (W (t i) p).eval (x i) = if L (x i,t i) then 1 else 0) ∧
      (∀ i, (derivative (W (t i) p)).eval (x i) = 0) ∧
      (W z p).eval y = if L (y,z) then 1 else 0 := by
  have hu := Transport.mesh_general (s := n+1) (by omega) hC n le_rfl t z Δ hs hz ht hΔ hΔ1
  rw [show 2*(n+1)-2 = 2*n by omega, Nat.cast_add, Nat.cast_one] at hu
  refine MixedTime.cut_of_mesh x t y z hd he ht S L hi hy Δ _ hΔ ?_ hw hsep hu
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (by linarith) (by simp))) (one_le_pow₀ (by simpa using (inv_le_inv₀ zero_lt_one hΔ).mpr hΔ1))

#print axioms GMM.MixedTime.regular_time
#print axioms GMM.MixedTime.interpolate
#print axioms GMM.Transport.quantiles_by_moments
end GMM
end
end PartGeneralTransport

