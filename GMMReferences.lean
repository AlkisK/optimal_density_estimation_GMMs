module
public import GMM
public import GMMHeat
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

section PartDirection
noncomputable section
namespace GMM.Direction
open MeasureTheory Finset GMM.Lift Module

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]

/-!
## Small-ball estimate for real quadratic statistics on the cube

Use the largest coefficient instead of the Euclidean norm for the normalization.
For one coordinate direction or a pair of coordinate directions, either the
quadratic coefficient or the directional derivative is bounded below. After
splitting into the two derivative signs, the bad set fits many pairwise
disjoint translated and contracted copies inside the original cube.
-/

def slope (m m' : Vec I) (K K' : Mat I) (i j : I) (x : Vec I) : ℝ :=
  2*((m i - m' i + (row K x i - row K' x i)) +
    (m j - m' j + (row K x j - row K' x j)))

def quad (K K' : Mat I) (i j : I) : ℝ :=
  (K i i - K' i i) + 2*(K i j - K' i j) + (K j j - K' j j)

def slide (x : Vec I) (i j : I) (s : ℝ) := shift (shift x i s) j s

variable {m m' : Vec I} {K K' : Mat I} {B C : ℝ}

theorem slide_slope (hK : Sym K) (hK' : Sym K') (m m' x : Vec I) (i j : I) (s : ℝ) :
    slope m m' K K' i j (slide x i j s) =
      slope m m' K K' i j x + 2*s*quad K K' i j := by
  simp only [slide, slope, shift_row, quad, hK j i, hK' j i]
  ring

theorem slide_gap (hK : Sym K) (hK' : Sym K') (m m' x : Vec I) (i j : I) (s : ℝ) :
    gap m m' K K' (slide x i j s) - gap m m' K K' x =
      s * (slope m m' K K' i j x + slope m m' K K' i j (slide x i j s)) / 2 := by
  rw [slide_slope hK hK']
  simp only [slide, gap, u_shift _ hK, u_shift _ hK', shift_row, slope, quad,
    hK j i, hK' j i]
  ring

omit [Fintype I] [DecidableEq I] in
private theorem polarize (hB : 16 ≤ B)
    (hq : ∀ i j, 16*B*|quad K K' i j| < C) (i j : I) :
    |K i j - K' i j| ≤ C/(8*B) := by
  have hb : 0 < B := by linarith
  have h (i j : I) : |16*B*quad K K' i j| < C := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 16*B)]
    exact hq i j
  rw [le_div_iff₀ (by positivity)]
  have hab : |K i j - K' i j| * (8*B) = |(K i j - K' i j) * (8*B)| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 8*B)]
  have h1 := abs_lt.mp (h i j)
  have h2 := abs_lt.mp (h i i)
  have h3 := abs_lt.mp (h j j)
  unfold quad at h1 h2 h3
  rw [hab, abs_le]
  have hc := (abs_nonneg _).trans_lt (h i j)
  constructor <;> linarith

omit [DecidableEq I] in
private theorem small_row (hB : 16 ≤ B) (hd : (Fintype.card I : ℝ) ≤ B)
    (hc : 0 < C) (hq : ∀ i j, 16*B*|quad K K' i j| < C)
    {x : Vec I} (hx : ∀ j, |x j| ≤ 1) (i : I) :
    |row K x i - row K' x i| ≤ C/8 := by
  have hb : 0 < B := by linarith
  unfold row
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : I, C/(8*B) := by
      refine sum_le_sum (fun j _ => ?_)
      rw [← sub_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hx j)).trans (polarize hB hq i j)
    _ = (Fintype.card I : ℝ) * (C/(8*B)) := by simp
    _ ≤ B * (C/(8*B)) := by gcongr
    _ = _ := by field_simp

omit [DecidableEq I] in
theorem direction [Nonempty I] (hB : 16 ≤ B) (hd : (Fintype.card I : ℝ) ≤ B)
    (hne : ¬ (m = m' ∧ K = K')) :
    ∃ (C : ℝ) (i j : I), 0 < C ∧ (∀ l, |m l - m' l| ≤ C) ∧
      (∀ l k, |K l k - K' l k| ≤ C) ∧
      ∀ x : Vec I, (∀ l, |x l| ≤ 1) →
        C ≤ 16*B*|quad K K' i j| ∨ C ≤ |slope m m' K K' i j x| := by
  let w : I × I → ℝ := fun p => max |m p.1 - m' p.1| |K p.1 p.2 - K' p.1 p.2|
  obtain ⟨⟨i,j⟩,_,hmax⟩ := univ.exists_max_image w univ_nonempty
  let C := w (i,j)
  have hm (a : I) : |m a - m' a| ≤ C := (le_max_left _ _).trans (hmax (a,j) (mem_univ _))
  have hk (a b : I) : |K a b - K' a b| ≤ C :=
    (le_max_right _ _).trans (hmax (a,b) (mem_univ _))
  have hc : 0 < C := by
    by_contra! h
    apply hne
    constructor
    · funext a
      exact sub_eq_zero.mp (abs_nonpos_iff.mp ((hm a).trans h))
    · funext a b
      exact sub_eq_zero.mp (abs_nonpos_iff.mp ((hk a b).trans h))
  by_cases h : ∃ a b, C ≤ 16*B*|quad K K' a b|
  · obtain ⟨a,b,hab⟩ := h
    exact ⟨C,a,b,hc,hm,hk,fun _ _ => Or.inl hab⟩
  push Not at h
  have hij : |K i j - K' i j| < C :=
    (polarize hB h i j).trans_lt (div_lt_self hc (by linarith))
  have hmi : C ≤ |m i - m' i| := by
    change max |m i - m' i| |K i j - K' i j| ≤ _
    exact max_le le_rfl (le_of_not_gt fun hlt => by
      have he : C = |K i j - K' i j| := max_eq_right hlt.le
      linarith)
  refine ⟨C,i,i,hc,hm,hk,fun x hx => Or.inr ?_⟩
  have hr := small_row hB hd hc h hx i
  have hh := abs_sub (m i - m' i + (row K x i - row K' x i)) (row K x i - row K' x i)
  rw [add_sub_cancel_right] at hh
  unfold slope
  rw [← two_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith


private theorem separation_arithmetic (hB : 16 ≤ B) (hC : 0 < C) :
    C / B^60 + C / B^60 < C / (16 * B^41) := by
  have hb : 0 < B := by linarith
  have hpow : (32:ℝ) < B^19 :=
    lt_of_lt_of_le (by norm_num : (32:ℝ) < 16^19) (pow_le_pow_left₀ (by norm_num) hB 19)
  rw [← add_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = 32 * (C * B^41) := by ring
    _ < B^19 * (C * B^41) := mul_lt_mul_of_pos_right hpow (by positivity)
    _ = C*B^60 := by ring

theorem separated (hK : Sym K) (hK' : Sym K') {i j : I} {s : ℝ} {x : Vec I}
    (hB : 16 ≤ B) (hC : 0 < C)
    (hdir : C ≤ 16*B*|quad K K' i j| ∨ C ≤ |slope m m' K K' i j x|)
    (hs : 1/B^20 ≤ s) (hx : |gap m m' K K' x| ≤ C / B^60)
    (hy : |gap m m' K K' (slide x i j s)| ≤ C / B^60)
    (hsame : (0 ≤ slope m m' K K' i j x ∧ 0 ≤ slope m m' K K' i j (slide x i j s)) ∨
      (slope m m' K K' i j x ≤ 0 ∧ slope m m' K K' i j (slide x i j s) ≤ 0)) :
    False := by
  let a := slope m m' K K' i j x
  let b := slope m m' K K' i j (slide x i j s)
  have hb : 0 < B := by linarith
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs
  have haa : |a| ≤ |a+b| ∧ |b-a| ≤ |a+b| := by
    change (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0) at hsame
    rcases hsame with h | h
    · rw [abs_of_nonneg h.1, abs_of_nonneg (add_nonneg h.1 h.2), abs_le]
      exact ⟨by linarith, by constructor <;> linarith⟩
    · rw [abs_of_nonpos h.1, abs_of_nonpos (add_nonpos h.1 h.2), abs_le]
      exact ⟨by linarith, by constructor <;> linarith⟩
  have hd : |gap m m' K K' (slide x i j s) - gap m m' K K' x| < C / (16 * B^41) :=
    lt_of_le_of_lt ((abs_sub _ _).trans (add_le_add hy hx)) (separation_arithmetic hB hC)
  rw [slide_gap hK hK', abs_div, abs_mul, abs_of_pos hs', abs_of_pos (by norm_num : (0:ℝ)<2)] at hd
  change s * |a+b| / 2 < _ at hd
  apply (not_le_of_gt hd)
  rcases hdir with hq | hl
  · have hq' := (div_le_iff₀' (by positivity : 0 < 16*B)).mpr hq
    have he : b-a = 2*s*quad K K' i j := by
      unfold a b
      rw [slide_slope hK hK',add_sub_cancel_left]
    have hq₂ := haa.2
    rw [he, abs_mul, abs_of_pos (by positivity : 0 < 2*s)] at hq₂
    calc
      _ = (1/B^20)^2 * (C/(16*B)) := by field_simp
      _ ≤ s^2 * |quad K K' i j| := by gcongr
      _ = s * (2*s*|quad K K' i j|) / 2 := by ring
      _ ≤ _ := by gcongr
  · have hpow : 1 ≤ B^21 := one_le_pow₀ (by linarith)
    calc
      _ = ((1/B^20)*C/2) * (1/(8*B^21)) := by field_simp; ring
      _ ≤ (1/B^20)*C/2 := mul_le_of_le_one_right (by positivity)
        ((div_le_iff₀ (by positivity)).mpr (by linarith))
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul hs (hl.trans haa.1) hC.le hs'.le) (by norm_num)

def cube (I : Type*) : Set (Vec I) := Set.Icc (fun _ => -1) (fun _ => 1)

omit [Fintype I] [DecidableEq I] in
theorem mem_cube {x : Vec I} : x ∈ cube I ↔ ∀ i, |x i| ≤ 1 := by
  constructor
  · intro h i
    exact abs_le.mpr ⟨h.1 i, h.2 i⟩
  · intro h
    exact ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩

def factor (B : ℝ) : ℝ := 1/(2*B)

def center (i j : I) (B : ℝ) (n : ℕ) : Vec I := slide 0 i j ((n:ℝ)/B^18)

private def weight (i j l : I) : ℝ := (if i = l then 1 else 0) + (if j = l then 1 else 0)

omit [Fintype I] in
private theorem slide_apply (i j l : I) (x : Vec I) (s : ℝ) :
    slide x i j s l = x l + s * weight i j l := by
  simp [slide, shift, weight, mul_add, mul_ite, add_assoc]

omit [Fintype I] in
private theorem center_mem (i j : I) {n : ℕ} (hB : 16 ≤ B) (hn : n < ⌈B^16⌉₊) :
    center i j B n ∈ cube I := by
  have hb : 0 < B := by linarith
  have hu : (n : ℝ) + 1 ≤ ⌈B^16⌉₊ := by exact_mod_cast hn
  have hn' : (n:ℝ) ≤ B^16 := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ B^16)]
  have hx : (n:ℝ)/B^18 * 2 ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
    have h2 : 2 ≤ B^2 := by nlinarith
    exact (mul_le_mul hn' h2 (by norm_num) (by positivity)).trans_eq (by ring)
  rw [mem_cube]
  intro l
  have hw : 0 ≤ weight i j l ∧ weight i j l ≤ 2 := by
    unfold weight
    split_ifs <;> norm_num
  rw [center, slide_apply, Pi.zero_apply, zero_add, abs_of_nonneg (mul_nonneg
    (by positivity) hw.1)]
  exact (mul_le_mul_of_nonneg_left hw.2 (by positivity : 0 ≤ (n:ℝ)/B^18)).trans hx

def copy (S : Set (Vec I)) (i j : I) (B : ℝ) (n : ℕ) : Set (Vec I) :=
  GMM.Slab.copyAt (center i j B n) S (factor B)

omit [Fintype I] [DecidableEq I] in
private theorem hom_value (z x : Vec I) (t : ℝ) :
    AffineMap.homothety z (1-t) x = t • z + (1-t) • x := by
  rw [AffineMap.homothety_apply]
  change (1-t) • (x-z) + z = _
  rw [← AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module, sub_sub_cancel]

omit [Fintype I] in
private theorem shift_copies (hB : 16 ≤ B) {n l : ℕ} (hnl : n < l) {i j : I}
    {x y : Vec I}
    (h : factor B • center i j B n + (1-factor B) • y =
      factor B • center i j B l + (1-factor B) • x) :
    ∃ s : ℝ, 1/B^20 ≤ s ∧ y = slide x i j s := by
  have hb : 0 < B := by linarith
  have ht : 0 < factor B := by unfold factor; positivity
  have ht' : factor B < 1 := (div_lt_iff₀ (by positivity : 0 < 2*B)).mpr (by linarith)
  let d := (l:ℝ)/B^18 - n/B^18
  have hd : 1/B^18 ≤ d := by
    unfold d
    rw [← sub_div]
    exact div_le_div_of_nonneg_right
      (by linarith [show (n:ℝ)+1 ≤ l by exact_mod_cast hnl]) (by positivity)
  have ht1 : 0 < 1-factor B := by linarith
  refine ⟨factor B * d / (1-factor B),?_,?_⟩
  · calc
      _ ≤ 1/(2 * B^19) := by
        exact one_div_le_one_div_of_le (by positivity)
          ((mul_le_mul_of_nonneg_right (by linarith : 2 ≤ B) (by positivity : 0 ≤ B^19)).trans_eq
            (by ring))
      _ = factor B * (1/B^18) := by unfold factor; field_simp
      _ ≤ factor B * d := mul_le_mul_of_nonneg_left hd ht.le
      _ ≤ _ := le_div_iff₀ ht1 |>.mpr (mul_le_of_le_one_right
        (mul_nonneg ht.le ((by positivity : 0 ≤ 1/B^18).trans hd)) (by linarith))
  · funext k
    have he := congrFun h k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, center, slide_apply, Pi.zero_apply,
      zero_add] at he
    rw [slide_apply, div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff ht1.ne']
    unfold d
    linarith

private theorem factor_lt (hB : 16 ≤ B) : factor B < 1 :=
  (div_lt_iff₀ (by linarith : 0 < 2*B)).mpr (by linarith)

private theorem copy_in_cube {i j : I} {S : Set (Vec I)} (hS : S ⊆ cube I)
    {n : ℕ} (hn : n < ⌈B^16⌉₊) (hB : 16 ≤ B) :
    copy S i j B n ⊆ cube I := by
  have hb : 0 < B := by linarith
  have ht : 0 < factor B := by unfold factor; positivity
  rintro y ⟨x,hx,rfl⟩
  rw [hom_value]
  have hconv : Convex ℝ (cube I) := convex_Icc _ _
  exact hconv (center_mem _ _ hB hn) (hS hx) ht.le
    (sub_nonneg.mpr (factor_lt hB).le) (by ring)

private theorem compact_copy {S : Set (Vec I)} (hc : IsCompact S) (i j : I) (B : ℝ) (n : ℕ) :
    IsCompact (copy S i j B n) := by
  unfold copy GMM.Slab.copyAt
  apply hc.image
  have h : (AffineMap.homothety (center i j B n) (1-factor B) : Vec I → Vec I) =
      fun x => factor B • center i j B n + (1-factor B) • x :=
    funext fun x => hom_value _ _ _
  rw [h]
  fun_prop

private theorem disjoint_copies (hK : Sym K) (hK' : Sym K') (i j : I) {S : Set (Vec I)}
    (hB : 16 ≤ B) (hc : 0 < C)
    (hdir : ∀ x ∈ S, C ≤ 16*B*|quad K K' i j| ∨ C ≤ |slope m m' K K' i j x|)
    (hsmall : ∀ x ∈ S, |gap m m' K K' x| ≤ C/B^60)
    (hsame : ∀ x ∈ S, ∀ y ∈ S, (0 ≤ slope m m' K K' i j x ∧ 0 ≤ slope m m' K K' i j y) ∨
      (slope m m' K K' i j x ≤ 0 ∧ slope m m' K K' i j y ≤ 0))
    {n l : ℕ} (hnl : n < l) :
    Disjoint (copy S i j B n) (copy S i j B l) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y,hy,rfl⟩ ⟨x,hx,h⟩
  rw [hom_value,hom_value] at h
  obtain ⟨s,hs,rfl⟩ := shift_copies hB hnl h.symm
  exact separated hK hK' hB hc (hdir x hx) hs (hsmall x hx) (hsmall _ hy) (hsame x hx _ hy)

variable (μ : Measure (Vec I)) [μ.IsAddHaarMeasure]

private theorem pack {S : Set (Vec I)} (i j : I) (hB : 16 ≤ B)
    (hd : (Fintype.card I : ℝ) ≤ B) (hc : IsCompact S) (hS : S ⊆ cube I)
    (hdis : ∀ {n l : ℕ}, n < l → Disjoint (copy S i j B n) (copy S i j B l)) :
    μ.real S ≤ 2 / B^16 * μ.real (cube I) := by
  have hb : 0 < B := by linarith
  have ht : 0 < factor B := by unfold factor; positivity
  let N := ⌈B^16⌉₊
  have hcompact : IsCompact (cube I) := isCompact_Icc
  have hu : (⋃ n ∈ range N, copy S i j B n) ⊆ cube I := by
    refine Set.iUnion_subset fun n => Set.iUnion_subset fun hn => ?_
    exact copy_in_cube hS (mem_range.mp hn) hB
  have hp : (range N : Set ℕ).PairwiseDisjoint (copy S i j B) := by
    intro n _ l _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hdis h
    · exact (hdis h).symm
  have hbound := measureReal_mono hu (hcompact.measure_lt_top (μ := μ)).ne
  rw [measureReal_biUnion_finset hp (fun n _ => (compact_copy hc i j B n).measurableSet)
    (fun n _ => (compact_copy hc i j B n).measure_lt_top.ne)] at hbound
  have hv (n : ℕ) : μ.real (copy S i j B n) = (1-factor B)^(Fintype.card I) * μ.real S := by
    unfold copy
    rw [GMM.Slab.volume_copy μ _ _ _ (factor_lt hB).le]
    simp only [Vec, finrank_pi]
  simp only [hv, sum_const, card_range, nsmul_eq_mul] at hbound
  have hhalf : (1:ℝ)/2 ≤ (1-factor B)^(Fintype.card I) := by
    have h1 := one_add_mul_le_pow (a := -factor B) (by linarith [factor_lt hB])
      (Fintype.card I)
    have h2 := mul_le_mul_of_nonneg_right hd ht.le
    have h3 : B * factor B = 1/2 := by unfold factor; field_simp
    rw [← sub_eq_add_neg] at h1
    linarith
  have hresult : B^16 * ((1/2) * μ.real S) ≤ μ.real (cube I) :=
    (mul_le_mul (Nat.le_ceil _) (mul_le_mul_of_nonneg_right hhalf measureReal_nonneg)
      (mul_nonneg (by norm_num) measureReal_nonneg) (by positivity)).trans hbound
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

def small (m m' : Vec I) (K K' : Mat I) (B C : ℝ) : Set (Vec I) :=
  cube I ∩ {x | |gap m m' K K' x| ≤ C / B^60}

omit [DecidableEq I] in
private theorem compact_small (m m' : Vec I) (K K' : Mat I) (B C : ℝ) :
    IsCompact (small m m' K K' B C) := by
  have h : IsCompact (cube I) := isCompact_Icc
  refine h.inter_right (isClosed_le ?_ continuous_const)
  unfold gap u bil row
  fun_prop

theorem small_ball [Nonempty I] (hB : 16 ≤ B) (hd : (Fintype.card I : ℝ) ≤ B)
    (hK : Sym K) (hK' : Sym K') (hne : ¬ (m = m' ∧ K = K')) :
    ∃ C : ℝ, 0 < C ∧ (∀ l, |m l - m' l| ≤ C) ∧ (∀ l k, |K l k - K' l k| ≤ C) ∧
      μ.real (small m m' K K' B C) ≤ 4 / B^16 * μ.real (cube I) := by
  obtain ⟨C,i,j,hc,hm,hk,hdir⟩ := direction hB hd hne
  refine ⟨C,hc,hm,hk,?_⟩
  let S := small m m' K K' B C
  let F := slope m m' K K' i j
  have hF : Continuous F := by unfold F slope row; fun_prop
  have hcomp : IsCompact S := compact_small m m' K K' B C
  have hsplit : S = (S ∩ {x | 0 ≤ F x}) ∪ (S ∩ {x | F x ≤ 0}) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun hx => (le_total 0 (F x)).imp (And.intro hx) (And.intro hx),
      fun h => h.elim And.left And.left⟩
  change μ.real S ≤ _
  rw [hsplit, show (4:ℝ)/B^16 * μ.real (cube I) =
    2/B^16 * μ.real (cube I) + 2/B^16 * μ.real (cube I) by ring]
  refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
  · exact pack μ i j hB hd (hcomp.inter_right (isClosed_le continuous_const hF))
      (fun _ hx => hx.1.1)
      (fun h => disjoint_copies hK hK' i j hB hc (fun x hx => hdir x (mem_cube.mp hx.1.1))
        (fun _ hx => hx.1.2) (fun _ hx _ hy => Or.inl ⟨hx.2,hy.2⟩) h)
  · exact pack μ i j hB hd (hcomp.inter_right (isClosed_le hF continuous_const))
      (fun _ hx => hx.1.1)
      (fun h => disjoint_copies hK hK' i j hB hc (fun x hx => hdir x (mem_cube.mp hx.1.1))
        (fun _ hx => hx.1.2) (fun _ hx _ hy => Or.inr ⟨hx.2,hy.2⟩) h)

theorem pair_order [Nonempty I] (m m' : Vec I) (K K' : Mat I) (hK : Sym K) (hK' : Sym K')
    (hB : 16 ≤ B) (hd : (Fintype.card I : ℝ) ≤ B) :
    ∃ S : Set (Vec I), IsCompact S ∧ S ⊆ cube I ∧ μ.real S ≤ 4 / B^16 * μ.real (cube I) ∧
      ∀ g ∈ cube I, g ∉ S → ∀ v, Queried g (1/B^65) v →
        (u m K v < u m' K' v ↔ u m K g < u m' K' g) := by
  have hb : 0 < B := by linarith
  by_cases he : m = m' ∧ K = K'
  · refine ⟨∅,isCompact_empty,Set.empty_subset _,?_,?_⟩
    · rw [measureReal_empty]
      exact mul_nonneg (by positivity) measureReal_nonneg
    · simp [he.1,he.2]
  obtain ⟨C,hc,hm,hk,hμ⟩ := small_ball μ hB hd hK hK' he
  refine ⟨small m m' K K' B C, compact_small m m' K K' B C,Set.inter_subset_left,hμ,?_⟩
  intro g hg hbad v hv
  have hgap : C/B^60 < |gap m m' K K' g| := lt_of_not_ge (fun h => hbad ⟨hg,h⟩)
  exact (common_order hK hK' hB hd hc.le hm hk (mem_cube.mp hg) hgap hv).1

def SameOrder (m : A → Vec I) (K : A → Mat I) (g : Vec I) (B : ℝ) : Prop :=
  ∀ v, Queried g (1/B^65) v → ∀ a b,
    (u (m a) (K a) v < u (m b) (K b) v ↔ u (m a) (K a) g < u (m b) (K b) g)

/-- For all true components at once, including repeated components.
Every strict ordering and every tie is preserved at every queried point.
The exceptional set has relative Haar volume at most B⁻¹². -/
theorem cube_order [Nonempty I] (m : A → Vec I) (K : A → Mat I) (hK : ∀ a, Sym (K a))
    (hB : 16 ≤ B) (hd : (Fintype.card I : ℝ) ≤ B) (hk : (Fintype.card A : ℝ) ≤ B) :
    ∃ S : Set (Vec I), IsCompact S ∧ S ⊆ cube I ∧ μ.real S ≤ (B^12)⁻¹ * μ.real (cube I) ∧
      ∀ g ∈ cube I, g ∉ S → SameOrder m K g B := by
  have hb : 0 < B := by linarith
  choose E hc hsub hμ hok using fun p : A × A =>
    pair_order μ (m p.1) (m p.2) (K p.1) (K p.2) (hK p.1) (hK p.2) hB hd
  let S := ⋃ p ∈ (univ : Finset (A × A)), E p
  refine ⟨S,?_,?_,?_,?_⟩
  · exact isCompact_biUnion (univ : Finset (A × A)) (fun p _ => hc p)
  · exact Set.iUnion_subset fun p => Set.iUnion_subset fun _ => hsub p
  · calc
      μ.real S ≤ ∑ p, μ.real (E p) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _p : A × A, 4/B^16 * μ.real (cube I) := sum_le_sum (fun p _ => hμ p)
      _ = (Fintype.card A:ℝ)^2 * (4/B^16) * μ.real (cube I) := by
        simp only [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,sq,mul_assoc]
      _ ≤ (B^12)⁻¹ * μ.real (cube I) := by
        refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
        calc
          _ ≤ B^2 * (B^2/B^16) := by
            have h2 : 4 ≤ B^2 := by nlinarith
            gcongr
          _ = _ := by field_simp
  · intro g hg h v hv a b
    have hp : g ∉ E (a,b) := fun hx => h (Set.mem_iUnion.mpr ⟨(a,b),
      Set.mem_iUnion.mpr ⟨mem_univ _,hx⟩⟩)
    exact hok (a,b) g hg hp v hv

#print axioms GMM.Direction.cube_order


def uniformCube : Measure (Vec I) := (μ (cube I))⁻¹ • μ.restrict (cube I)

omit [DecidableEq I] in
theorem cube_pos : 0 < μ (cube I) := by
  have hsub : Metric.ball (0 : Vec I) 1 ⊆ cube I := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [mem_cube]
    intro i
    have hi := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mp hx.le i
    simpa only [Real.norm_eq_abs] using hi
  exact (Metric.isOpen_ball.measure_pos μ
    (Metric.nonempty_ball.mpr (by norm_num : (0:ℝ) < 1))).trans_le (measure_mono hsub)

omit [DecidableEq I] in
theorem probability_cube : IsProbabilityMeasure (uniformCube μ) := by
  refine ⟨?_⟩
  rw [uniformCube, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (cube_pos μ).ne'
    ((show IsCompact (cube I) from isCompact_Icc).measure_lt_top.ne)

/-- Common order for an actual draw uniformly distributed on [-1,1]^d. -/
theorem uniform_order [Nonempty I] (m : A → Vec I) (K : A → Mat I) (hK : ∀ a, Sym (K a))
    (hB : 16 ≤ B) (hd : (Fintype.card I : ℝ) ≤ B) (hk : (Fintype.card A : ℝ) ≤ B) :
    ∃ S : Set (Vec I), MeasurableSet S ∧ 1 - (B^12)⁻¹ ≤ (uniformCube μ).real S ∧
      ∀ g ∈ S, (∀ i, |g i| ≤ 1) ∧ SameOrder m K g B := by
  have := probability_cube μ
  obtain ⟨S,hc,hsub,hv,hok⟩ := cube_order μ m K hK hB hd hk
  have hco : IsCompact (cube I) := isCompact_Icc
  have hn : 0 < μ.real (cube I) :=
    ENNReal.toReal_pos (cube_pos μ).ne' hco.measure_lt_top.ne
  have hbad : (uniformCube μ).real S ≤ (B^12)⁻¹ := by
    change ((μ (cube I))⁻¹ • μ.restrict (cube I) : Measure (Vec I)).real S ≤ _
    unfold Measure.real
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hc.measurableSet,
      Set.inter_eq_self_of_subset_left hsub, ENNReal.toReal_mul, ENNReal.toReal_inv]
    exact (inv_mul_le_iff₀ hn).mpr (hv.trans_eq (mul_comm _ _))
  refine ⟨(cube I) ∩ Sᶜ,hco.measurableSet.inter hc.measurableSet.compl,?_,
    fun g hg => ⟨mem_cube.mp hg.1,hok g hg.1 hg.2⟩⟩
  have heq : (uniformCube μ).real (cube I ∩ Sᶜ) = (uniformCube μ).real Sᶜ := by
    unfold uniformCube Measure.real
    rw [Measure.smul_apply, Measure.smul_apply,
      Measure.restrict_apply (hco.measurableSet.inter hc.measurableSet.compl),
      Measure.restrict_apply hc.measurableSet.compl]
    rw [Set.inter_comm (cube I) Sᶜ, Set.inter_assoc, Set.inter_self]
  rw [heq, probReal_compl_eq_one_sub hc.measurableSet]
  linarith

#print axioms GMM.Direction.uniform_order

end GMM.Direction
end
end PartDirection

section PartQuantileBridge
noncomputable section
namespace GMM.Direction

open MeasureTheory Finset GMM.Lift
open GMM.Transport (cdf quant quant_mem quant_le_iff cdf_mono)

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {A I J : Type*} [Fintype A] [Fintype I] [DecidableEq I] [Fintype J]

/-- Tied labels may share a lower edge. Every label still has an interval
of at least its full weight on which the clipped quantiles agree with it. -/
def lower (r w : A → ℝ) (a : A) : ℝ :=
  ∑ b, w b * (if r b < r a then 1 else 0)

def upper (r w : A → ℝ) (a : A) : ℝ := cdf univ r w (r a)

theorem endpoints {w : A → ℝ} (r : A → ℝ) (hw : ∀ a, 0 ≤ w a) (a : A) :
    0 ≤ lower r w a ∧ lower r w a + w a ≤ upper r w a ∧ upper r w a ≤ ∑ b, w b := by
  classical
  refine ⟨sum_nonneg (fun b _ => mul_nonneg (hw b) (by split <;> norm_num)), ?_, ?_⟩
  · have ha : w a = ∑ b, if b = a then w b else 0 := by simp
    unfold lower upper cdf
    rw [ha, ← sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    by_cases he : b = a
    · subst b
      simp
    rw [ite_eq_right he,add_zero]
    apply mul_le_mul_of_nonneg_left _ (hw b)
    by_cases h : r b < r a
    · simp [h,h.le]
    · simp only [ite_eq_right h]
      split <;> norm_num
  · exact sum_le_sum fun b _ => mul_le_of_le_one_right (hw b) (by split <;> norm_num)

/-- At every positive nonpadding quantile this selects a positive-weight
label, even if several components have the same statistic. -/
theorem pick {w : A → ℝ} (r : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ ∑ a, w a) :
    ∃ a, 0 < w a ∧ lower r w a < t ∧ t ≤ upper r w a := by
  classical
  have find (P : A → Prop) [DecidablePred P]
      (h : t ≤ ∑ b, w b * (if P b then 1 else 0)) :
      ∃ a, 0 < w a ∧ P a ∧ t ≤ upper r w a := by
    let F := univ.filter (fun b => 0 < w b ∧ P b)
    have hn : F.Nonempty := by
      by_contra he
      apply ht.not_ge
      refine h.trans (sum_nonpos fun b _ => ?_)
      split
      next hp =>
        rw [mul_one]
        exact le_of_not_gt fun hpos => he ⟨b,mem_filter.mpr ⟨mem_univ _,hpos,hp⟩⟩
      next => simp
    obtain ⟨a,ha,hmax⟩ := F.exists_max_image r hn
    refine ⟨a,(mem_filter.mp ha).2.1,(mem_filter.mp ha).2.2,h.trans (sum_le_sum fun b _ => ?_)⟩
    by_cases hp : 0 < w b
    · apply mul_le_mul_of_nonneg_left _ hp.le
      by_cases h' : P b
      · have hba : r b ≤ r a := hmax b (mem_filter.mpr ⟨mem_univ _,hp,h'⟩)
        simp [h',hba]
      · simp only [ite_eq_right h']
        split <;> norm_num
    · simp [le_antisymm (le_of_not_gt hp) (hw b)]
  obtain ⟨a,ha,_,hu'⟩ := find (fun _ => True) (by simpa using hu)
  let F := univ.filter (fun b => 0 < w b ∧ t ≤ upper r w b)
  have hn : F.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,ha,hu'⟩⟩
  obtain ⟨b,hb,hmin⟩ := F.exists_min_image r hn
  refine ⟨b,(mem_filter.mp hb).2.1,?_,(mem_filter.mp hb).2.2⟩
  by_contra! hle
  obtain ⟨c,hc,hlt,hcu⟩ := find (fun a => r a < r b) hle
  exact hlt.not_ge (hmin c (mem_filter.mpr ⟨mem_univ _,hc,hcu⟩))

theorem transfer {w r κ : A → ℝ} {G : Finset ℝ} {H : ℝ} (hw : ∀ a, 0 ≤ w a)
    (hmono : ∀ a b, r a ≤ r b → κ a ≤ κ b)
    (hg : ∀ z ∈ G, z < H) (hs : ∀ a, κ a ∈ insert H G)
    {t : ℝ} {a : A} (ht : lower r w a < t) (ht' : t ≤ upper r w a) :
    quant G H (cdf univ κ w) t = κ a := by
  have hm := cdf_mono (s := univ) (κ := κ) (fun b _ => hw b)
  have hu : t ≤ cdf univ κ w (κ a) := by
    refine ht'.trans (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hw b))
    by_cases h : r b ≤ r a
    · simp [h,hmono b a h]
    · simp only [ite_eq_right h]
      split <;> norm_num
  apply le_antisymm
  · rcases mem_insert.mp (hs a) with h|h
    · rw [h]
      exact min'_le _ _ (mem_insert_self _ _)
    · exact (quant_le_iff hm h (hg _ h)).mpr hu
  · let q := quant G H (cdf univ κ w) t
    change κ a ≤ q
    by_contra! hlt
    have ha : κ a ≤ H := by
      rcases mem_insert.mp (hs a) with h|h
      · exact h.le
      · exact (hg _ h).le
    have hq : q ∈ G := (mem_insert.mp (quant_mem G H (cdf univ κ w) t)).resolve_left
      (hlt.trans_le ha).ne
    have hq' : t ≤ cdf univ κ w q := (quant_le_iff hm hq (hg _ hq)).mp le_rfl
    refine ht.not_ge (hq'.trans (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hw b)))
    by_cases h : κ b ≤ q
    · have h' : r b < r a := lt_of_not_ge (fun hba => hlt.not_ge ((hmono a b hba).trans h))
      simp [h,h']
    · simp only [ite_eq_right h]
      split <;> norm_num

variable {g : Vec I} {m : A → Vec I} {K : A → Mat I} {w : A → ℝ} {B : ℝ}
    {G : Vec I → Finset ℝ}

def base (m : A → Vec I) (K : A → Mat I) (g : Vec I) (a : A) := u (m a) (K a) g

def clip (m : A → Vec I) (K : A → Mat I) (v : Vec I) (B : ℝ) (a : A) :=
  min (B^100) (base m K v a)

def truth (m : A → Vec I) (K : A → Mat I) (w : A → ℝ) (B : ℝ)
    (G : Vec I → Finset ℝ) (v : Vec I) :=
  quant (G v) (B^100) (cdf univ (clip m K v B) w)

structure Grid (m : A → Vec I) (K : A → Mat I) (g : Vec I) (B : ℝ)
    (G : Vec I → Finset ℝ) : Prop where
  bounded : ∀ v, Queried g (1/B^65) v → ∀ z ∈ G v, z < B^100
  contains : ∀ v, Queried g (1/B^65) v → ∀ a, clip m K v B a ∈ insert (B^100) (G v)

theorem transfer_all (hw : ∀ a, 0 ≤ w a) (ho : SameOrder m K g B) (hG : Grid m K g B G)
    {t : ℝ} {a : A} (ht : lower (base m K g) w a < t) (ht' : t ≤ upper (base m K g) w a)
    (v : Vec I) (hv : Queried g (1/B^65) v) :
    truth m K w B G v t = clip m K v B a := by
  refine transfer hw ?_ (hG.bounded v hv) (hG.contains v hv) ht ht'
  intro i j hij
  exact min_le_min le_rfl (le_of_not_gt fun h => hij.not_gt ((ho v hv j i).mp h))

/-- Select one true positive-weight label across all directions and allow
arbitrary ties at the base direction and additional ties due to clipping. -/
theorem select_all (hw : ∀ a, 0 ≤ w a) (ho : SameOrder m K g B) (hG : Grid m K g B G)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ ∑ a, w a) :
    ∃ a, 0 < w a ∧ ∀ v, Queried g (1/B^65) v → truth m K w B G v t = clip m K v B a := by
  obtain ⟨a,ha,hlo,hhi⟩ := pick (base m K g) hw ht hu
  exact ⟨a,ha,transfer_all hw ho hG hlo hhi⟩

/-- Padding is the only possible outcome beyond the actual mass. -/
theorem padding (hw : ∀ a, 0 ≤ w a) (hG : Grid m K g B G)
    {t : ℝ} (ht : (∑ a, w a) < t) (v : Vec I) (hv : Queried g (1/B^65) v) :
    truth m K w B G v t = B^100 := by
  let q := truth m K w B G v t
  change q = _
  by_contra h
  have hq : q ∈ G v := (mem_insert.mp
    (quant_mem (G v) (B^100) (cdf univ (clip m K v B) w) t)).resolve_left h
  have hm := cdf_mono (s := univ) (κ := clip m K v B) (fun b _ => hw b)
  have hq' : t ≤ cdf univ (clip m K v B) w q :=
    (quant_le_iff hm hq (hG.bounded v hv _ hq)).mp le_rfl
  exact ht.not_ge (hq'.trans (sum_le_sum fun a _ => mul_le_of_le_one_right
    (hw a) (by split <;> norm_num)))

#print axioms GMM.Direction.select_all

/-- The fit is constant on each cell. Outside E its error is controlled
simultaneously for all queries on that cell. -/
structure Cells (g : Vec I) (m : A → Vec I) (K : A → Mat I) (w : A → ℝ) (B : ℝ)
    (G : Vec I → Finset ℝ) (S : J → Set ℝ) (E : Set ℝ) (f : J → Vec I → ℝ) : Prop where
  inside : ∀ j, S j ⊆ Set.Ioc 0 1
  bounded : E ⊆ Set.Ioc (0:ℝ) 1
  covers : ∀ t ∈ Set.Ioc (0:ℝ) 1, t ∉ E → ∃ j, t ∈ S j
  accurate : ∀ j t, t ∈ S j → t ∉ E → ∀ v, Queried g (1/B^65) v →
    |f j v - truth m K w B G v t| ≤ 1 / B^550

variable {S : J → Set ℝ} {E : Set ℝ} {f : J → Vec I → ℝ}

private theorem clip_gap (hB : 16 ≤ B) : B^90 + 1/B^550 < B^100 := by
  have hb : 0 < B := by linarith
  have hb' : 1 ≤ B := by linarith
  have he : 1/B^550 ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by simpa using one_le_pow₀ hb' (n := 550))
  have h90 : 1 ≤ B^90 := one_le_pow₀ hb'
  have h10 : 16 ≤ B^10 :=
    (show (16:ℝ) ≤ B^1 by simpa using hB).trans (pow_le_pow_right₀ hb' (by decide))
  rw [show (100:ℕ) = 90 + 10 from rfl,pow_add]
  linarith [mul_le_mul_of_nonneg_left h10 (by positivity : 0 ≤ B^90)]

omit [Fintype J] in
theorem sound_cells (hb : 16 ≤ B) (hd : (Fintype.card I : ℝ) ≤ B)
    (hg : ∀ i, |g i| ≤ 1) (hw : ∀ a, 0 ≤ w a) (hK : ∀ a, Sym (K a))
    (ho : SameOrder m K g B) (hG : Grid m K g B G) (hc : Cells g m K w B G S E f)
    {ℓ : ℝ} (hbad : volume.real E < ℓ) (j : J)
    (hkeep : kept B ℓ g (volume.real (S j)) (f j)) :
    ∃ a, 0 < w a ∧ D (estimateM (f j) g (1/B^65)) (estimateS (f j) g (1/B^65))
      (m a) (cov (K a) (m a)) ≤ 1 / B^370 := by
  have hne : ¬ S j ⊆ E := fun h => (hbad.trans_le hkeep.1).not_ge
    (measureReal_mono h ((measure_mono hc.bounded).trans_lt measure_Ioc_lt_top).ne)
  obtain ⟨t,ht,he⟩ := Set.not_subset.mp hne
  have hclip (v : Vec I) (hv : Queried g (1/B^65) v) : truth m K w B G v t < B^100 := by
    have h := (abs_le.mp (hc.accurate j t ht he v hv)).1
    linarith [hkeep.2.1 v hv,clip_gap hb]
  have hu : t ≤ ∑ a, w a := le_of_not_gt fun hh =>
    (hclip g (Or.inl rfl)).ne (padding hw hG hh g (Or.inl rfl))
  obtain ⟨a,ha,hq⟩ := select_all hw ho hG (hc.inside j ht).1 hu
  refine ⟨a,ha,stability hb hd (hK a) hg ?_ (Or.inr hkeep.2.2.1)⟩
  intro v hv
  have h := hc.accurate j t ht he v hv
  have hl := hclip v hv
  rw [hq v hv,clip] at hl h
  have hval : base m K v a < B^100 := by
    by_contra! hle
    rw [min_eq_left hle] at hl
    exact lt_irrefl _ hl
  rw [min_eq_right hval.le] at h
  exact h

#print axioms GMM.Direction.sound_cells

/-- Quantile coverage from actual sets of good and bad points. Disjointness of
the fitted cells is unnecessary for the upper bound on missed mass. -/
theorem cover_cells (hb : 16 ≤ B) (hd : (Fintype.card I : ℝ) ≤ B)
    (hg : ∀ i, |g i| ≤ 1) (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a ≤ 1)
    (ho : SameOrder m K g B) (hG : Grid m K g B G) (hc : Cells g m K w B G S E f)
    {ℓ τ : ℝ} (hℓ : 0 < ℓ) (hcount : Fintype.card J * ℓ ≤ τ / 20)
    (hτ : 0 < τ) (hbad : volume.real E ≤ τ/100) (a : A) (ha : τ/2 ≤ w a)
    {V : Mat I} (hKV : K a = KOf (m a) V) (hs : Sym V) (hp : PSD V)
    (hm : nrm (m a) ^ 2 + trace V ≤ 16 * (Fintype.card I : ℝ)) :
    ∃ j, kept B ℓ g (volume.real (S j)) (f j) ∧
      D (estimateM (f j) g (1/B^65)) (estimateS (f j) g (1/B^65)) (m a) V ≤ 1/B^370 := by
  let r := base m K g
  let T := Set.Ioc (lower r w a) (lower r w a + w a)
  let U := fun j => (S j ∩ T) \ E
  have hfin : volume (Set.Ioc (0:ℝ) 1) < ⊤ := measure_Ioc_lt_top
  have hsfin (j : J) : volume (S j) < ⊤ := (measure_mono (hc.inside j)).trans_lt hfin
  have hue (j : J) : U j ⊆ S j := fun _ ht => ht.1.1
  obtain ⟨hl,hhi,hu⟩ := endpoints r hw a
  have hT : T ⊆ Set.Ioc 0 1 := fun t ht =>
    ⟨hl.trans_lt ht.1,ht.2.trans (hhi.trans (hu.trans hsum))⟩
  have hsub : T ⊆ (⋃ j ∈ (univ : Finset J), U j) ∪ E := by
    intro t ht
    by_cases he : t ∈ E
    · exact Or.inr he
    obtain ⟨j,hj⟩ := hc.covers t (hT ht) he
    exact Or.inl (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨mem_univ _,⟨hj,ht⟩,he⟩⟩)
  have hu' : (⋃ j ∈ (univ : Finset J), U j) ∪ E ⊆ Set.Ioc 0 1 := by
    refine Set.union_subset (Set.iUnion_subset fun j => Set.iUnion_subset fun _ => ?_) hc.bounded
    exact (hue j).trans (hc.inside j)
  have hmass : w a ≤ (∑ j, volume.real (U j)) + volume.real E := by
    have hv : volume.real T = w a := by
      unfold T
      rw [Real.volume_real_Ioc_of_le (le_add_of_nonneg_right (hw a)),add_sub_cancel_left]
    calc
      _ = volume.real T := hv.symm
      _ ≤ _ := (measureReal_mono hsub ((measure_mono hu').trans_lt hfin).ne).trans
        ((measureReal_union_le _ _).trans (add_le_add (measureReal_biUnion_finset_le _ _) le_rfl))
  refine crude_coverage (m := m a) (S := V) (f := f) (len := fun j => volume.real (S j))
    (good := fun j => volume.real (U j)) (bad := volume.real E) hb hd hg hs hp hm
    hℓ hcount (ha.trans hmass) hτ hbad rfl (fun j => measureReal_mono (hue j) (hsfin j).ne) ?_
  intro j hj v hv
  have hn : (U j).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn,measureReal_empty] at hj
    exact lt_irrefl _ hj
  obtain ⟨t,ht⟩ := hn
  have ht' := ht.1.2
  have herr := hc.accurate j t ht.1.1 ht.2 v hv
  rw [transfer_all hw ho hG ht'.1 (ht'.2.trans hhi) v hv,clip,base,hKV] at herr
  exact herr

#print axioms GMM.Direction.cover_cells

end GMM.Direction
end
end PartQuantileBridge

section PartCrudeCells
/-! The quantile partition is determined by the fitted CDF values.
Every cell consists of the quantiles whose first weakly greater
breakpoint equals the same endpoint. -/
noncomputable section
namespace GMM.Direction

open MeasureTheory Finset GMM.Lift
open GMM.Transport (cdf quant cuts kappa stack Node)

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
  {g : Vec I} {B : ℝ} {G : Vec I → Finset ℝ}

def points (g : Vec I) (B : ℝ) (G : Vec I → Finset ℝ) (F : Vec I → ℝ → ℝ) : Finset ℝ :=
  insert 1 (((directions g (1/B^65)).biUnion fun v => (G v).image (F v)).filter
    fun x => x ∈ Set.Ioc (0:ℝ) 1)

def cell (s : Finset ℝ) (p : ↑s) : Set ℝ :=
  { t | t ∈ Set.Ioc (0:ℝ) 1 ∧ t ≤ p.val ∧ ∀ y ∈ s, t ≤ y → p.val ≤ y }

theorem cell_exists (s : Finset ℝ) (hs : (1:ℝ) ∈ s) (t : ℝ) (ht : t ∈ Set.Ioc (0:ℝ) 1) :
    ∃ p : ↑s, t ∈ cell s p := by
  let U := s.filter (fun y => t ≤ y)
  have hU : U.Nonempty := ⟨1,mem_filter.mpr ⟨hs,ht.2⟩⟩
  have hp := mem_filter.mp (min'_mem U hU)
  exact ⟨⟨U.min' hU,hp.1⟩,ht,hp.2,fun y hy ht' => min'_le U y (mem_filter.mpr ⟨hy,ht'⟩)⟩

theorem cell_constant (F : Vec I → ℝ → ℝ) {p : ↑(points g B G F)}
    {t : ℝ} (ht : t ∈ cell (points g B G F) p) {v : Vec I} (hv : Queried g (1/B^65) v) :
    quant (G v) (B^100) (F v) p.val = quant (G v) (B^100) (F v) t := by
  have hp : p.val ≤ 1 := ht.2.2 1 (mem_insert_self _ _) ht.1.2
  have h : ((G v).filter fun z => p.val ≤ F v z) = ((G v).filter fun z => t ≤ F v z) := by
    ext z
    rw [mem_filter,mem_filter]
    refine ⟨fun hz => ⟨hz.1,ht.2.1.trans hz.2⟩,fun hz => ⟨hz.1,?_⟩⟩
    rcases le_total 1 (F v z) with h1|h1
    · exact hp.trans h1
    apply ht.2.2 _ _ hz.2
    refine mem_insert_of_mem (mem_filter.mpr ⟨mem_biUnion.mpr
      ⟨v,queried_mem hv,mem_image.mpr ⟨z,hz.1,rfl⟩⟩,ht.1.1.trans_le hz.2,h1⟩)
  unfold quant
  have hmin {A B : Finset ℝ} (hA : A.Nonempty) (hB : B.Nonempty) (e : A = B) :
      A.min' hA = B.min' hB := by subst B; rfl
  exact hmin _ _ (congrArg (insert (B^100)) h)

theorem points_card {k : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ Fintype.card I)
    (hg : ∀ v ∈ directions g (1/B^65), (G v).card ≤ 2*k) (F : Vec I → ℝ → ℝ) :
    (points g B G F).card ≤ 10*k*(Fintype.card I)^2 := by
  let D := directions g (1/B^65)
  let n := Fintype.card I
  have hD : D.card ≤ 4*n^2 := by
    have h₁ : n ≤ n^2 := by unfold n; nlinarith
    have h₂ : 1 ≤ n := hd
    have h := directions_card g (1/B^65)
    change D.card ≤ 1+2*n+n^2 at h
    omega
  have hU : (D.biUnion fun v => (G v).image (F v)).card ≤ D.card * (2*k) := by
    refine card_biUnion_le.trans ?_
    simpa using sum_le_sum (s := D) (g := fun _ => 2*k)
      (f := fun v => ((G v).image (F v)).card) (fun v hv => card_image_le.trans (hg v hv))
  unfold points
  refine (card_insert_le _ _).trans ((Nat.add_le_add_right
    ((card_filter_le _ _).trans (hU.trans (Nat.mul_le_mul_right _ hD))) 1).trans ?_)
  change 4*n^2*(2*k)+1 ≤ 10*k*n^2
  have hh : 1 ≤ k*n^2 := Nat.mul_pos hk (pow_pos hd _)
  linarith

theorem cells_from_cuts {T : Vec I → Finset ℝ} {m : A → Vec I} {K : A → Mat I} {w : A → ℝ}
    (F : Vec I → ℝ → ℝ) {E : Set ℝ} (he : E ⊆ Set.Ioc (0:ℝ) 1)
    (h : ∀ t ∈ Set.Ioc (0:ℝ) 1, t ∉ E → ∀ v, Queried g (1/B^65) v →
      |quant (G v) (B^100) (F v) t - truth m K w B T v t| ≤ 1/B^550) :
    Cells g m K w B T (cell (points g B G F)) E
      (fun p v => quant (G v) (B^100) (F v) p.val) := by
  refine ⟨fun _ _ ht => ht.1,he,
    fun t ht _ => cell_exists _ (mem_insert_self _ _) t ht,?_⟩
  intro j t ht ht' v hv
  rw [cell_constant F ht hv]
  exact h t ht.1 ht' v hv

#print axioms GMM.Direction.cells_from_cuts

end GMM.Direction
end
end PartCrudeCells

section PartProjectionFit
noncomputable section

namespace GMM.Direction
open MeasureTheory Finset GMM.Lift
open GMM.Transport (cdf quant cuts kappa stack Node quant_mem cdf_mono quant_le_iff raw heat)

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {I A R : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype R]
  {g : Vec I} {B H : ℝ}

def proj (m : A → Vec I) (V : A → Mat I) (v : Vec I) (a : A) : Node :=
  (∑ i, v i * m a i, bil (V a) v v)

def moments (m : A → Vec I) (V : A → Mat I) (a : A) : Mat I := KOf (m a) (V a)

omit [DecidableEq I] [Fintype A] in
theorem projected_value (m : A → Vec I) (V : A → Mat I) (v : Vec I) (B : ℝ) (a : A) :
    kappa (B^100) (proj m V v a) = clip m (moments m V) v B a := by
  have hrow (i : I) : row (KOf (m a) (V a)) v i =
      row (V a) v i + m a i * (∑ j, v j * m a j) := by
    simp only [row,KOf,add_mul,sum_add_distrib,mul_sum]
    congr 1
    refine sum_congr rfl fun _ _ => ?_
    ring
  have hb : bil (KOf (m a) (V a)) v v =
      bil (V a) v v + (∑ i, v i * m a i)^2 := by
    unfold bil
    simp only [hrow, mul_add, sum_add_distrib]
    rw [sq, sum_mul]
    congr 1
    refine sum_congr rfl fun _ _ => ?_
    ring
  unfold kappa proj clip base moments u
  rw [hb]
  congr 1
  ring

def atom (z : A → Node) (w : A → ℝ) (x : Node) : ℝ :=
  ∑ a, if z a = x then w a else 0

theorem atom_nonneg (z : A → Node) {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) (x : Node) :
    0 ≤ atom z w x := by
  refine sum_nonneg fun a _ => ?_
  split
  · exact hw a
  · exact le_rfl

theorem sum_atom (z : A → Node) (w : A → ℝ) (f : Node → ℝ)
    {s : Finset Node} (hs : ∀ a, z a ∈ s) :
    ∑ x ∈ s, atom z w x * f x = ∑ a, w a * f (z a) := by
  simp only [atom,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl (fun a _ => by simp [hs a])

/-- Inversion is unchanged by adding zero-weight atoms to the cut list. -/
theorem stack_atom (z : A → Node) {w : A → ℝ} (hw : ∀ a, 0 ≤ w a)
    {s : Finset Node} (hs : ∀ a, z a ∈ s) {t : ℝ} (ht : 0 < t) :
    stack s H (atom z w) t =
      quant (cuts univ (fun a => kappa H (z a)) H) H
        (cdf univ (fun a => kappa H (z a)) w) t := by
  classical
  let κ := fun a => kappa H (z a)
  let G := cuts s (kappa H) H
  let F := cdf univ κ w
  let L := cuts univ κ H
  have hc : cdf s (kappa H) (atom z w) = F := by
    funext x
    exact sum_atom z w (fun y => if kappa H y ≤ x then 1 else 0) hs
  have hm : Monotone F := cdf_mono (fun a _ => hw a)
  have hsub : L ⊆ G := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_erase.mp hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp h2
    exact mem_erase.mpr ⟨h1,mem_image.mpr ⟨z a,hs a,rfl⟩⟩
  unfold stack
  rw [hc]
  change quant G H F t = quant L H F t
  let q := quant G H F t
  let p := quant L H F t
  apply le_antisymm
  · apply min'_le
    have h := min'_mem (insert H (L.filter fun x => t ≤ F x)) (insert_nonempty _ _)
    exact insert_subset_insert H (filter_subset_filter _ hsub) h
  · change p ≤ q
    by_contra! hlt
    have hp : p ≤ H := min'_le _ _ (mem_insert_self _ _)
    have hq := hlt.trans_le hp
    have hmem : q ∈ G := (mem_insert.mp (quant_mem G H F t)).resolve_left hq.ne
    have htq : t ≤ F q := (quant_le_iff hm hmem hq).mp le_rfl
    let U := univ.filter (fun a => κ a ≤ q)
    have hn : U.Nonempty := by
      by_contra h
      refine ht.not_ge (htq.trans (sum_nonpos fun a _ => ?_))
      have ha : ¬ κ a ≤ q := fun he => h ⟨a,mem_filter.mpr ⟨mem_univ _,he⟩⟩
      simp [ha]
    obtain ⟨a,ha,hmax⟩ := U.exists_max_image κ hn
    have hx := (mem_filter.mp ha).2
    have htop : κ a < H := hx.trans_lt hq
    have hcut : κ a ∈ L := mem_erase.mpr ⟨htop.ne,mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩
    have hstep : F q ≤ F (κ a) := by
      refine sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left ?_ (hw b))
      by_cases he : κ b ≤ q
      · simp [he,hmax b (mem_filter.mpr ⟨mem_univ _,he⟩)]
      · simp only [ite_eq_right he]
        split <;> norm_num
    exact hlt.not_ge (((quant_le_iff hm hcut htop).mpr (htq.trans hstep)).trans hx)

#print axioms GMM.Direction.stack_atom

def lawCuts (B : ℝ) (z : Vec I → A → Node) (v : Vec I) :=
  cuts univ (fun a => kappa (B^100) (z v a)) (B^100)

def lawCDF (B : ℝ) (z : Vec I → A → Node) (w : Vec I → A → ℝ) (v : Vec I) :=
  cdf univ (fun a => kappa (B^100) (z v a)) (w v)

def partition (g : Vec I) (B : ℝ) (z : Vec I → R → Node) (w : Vec I → R → ℝ) :=
  points g B (lawCuts B z) (lawCDF B z w)

def sample (B : ℝ) (z : Vec I → R → Node) (w : Vec I → R → ℝ)
    (t : ℝ) (v : Vec I) : ℝ :=
  quant (lawCuts B z v) (B^100) (lawCDF B z w v) t

variable {m : A → Vec I} {V : A → Mat I} {u : A → ℝ}
    {z : Vec I → R → Node} {w : Vec I → R → ℝ}

theorem grid_proj : Grid m (moments m V) g B (lawCuts B (proj m V)) := by
  constructor
  · intro v _ x hx
    obtain ⟨hh,hx⟩ := mem_erase.mp hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact lt_of_le_of_ne (min_le_left _ _) hh
  · intro v _ a
    rw [← projected_value]
    by_cases hh : kappa (B^100) (proj m V v a) = B^100
    · exact mem_insert.mpr (.inl hh)
    exact mem_insert_of_mem (mem_erase.mpr ⟨hh,mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩)

omit [DecidableEq I] in
theorem sample_proj (v : Vec I) (t : ℝ) :
    sample B (proj m V) (fun _ => u) t v =
      truth m (moments m V) u B (lawCuts B (proj m V)) v t := by
  unfold sample truth lawCDF
  simp_rw [projected_value]

theorem partition_card {k : ℕ} (hk : 1 ≤ k) (hr : Fintype.card R ≤ k)
    (hd : 1 ≤ Fintype.card I) :
    (partition g B z w).card ≤ 10*k*(Fintype.card I)^2 := by
  refine points_card hk hd (fun v _ => ?_) _
  refine (card_le_card (erase_subset _ _)).trans (card_image_le.trans ?_)
  rw [card_univ]
  omega

private theorem card_pow {n d : ℕ} (hn : n ≤ 1+2*d+d^2)
    (hB : 100 ≤ B) (hd : (d : ℝ) ≤ B) : (n : ℝ) ≤ B^3 := by
  have h : (n : ℝ) ≤ 1+2*(d : ℝ)+(d:ℝ)^2 := by exact_mod_cast hn
  refine h.trans ((show 1+2*(d:ℝ)+(d:ℝ)^2 ≤ 1+2*B+B^2 by gcongr).trans ?_)
  have h₂ : 4 ≤ B := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg B)]

theorem count_dirs (hB : 100 ≤ B) (hd : (Fintype.card I : ℝ) ≤ B) :
    (Fintype.card ↑(directions g (1/B^65)) : ℝ) ≤ B^3 := by
  rw [Fintype.card_coe]
  exact card_pow (directions_card g (1/B^65)) hB hd

/-- No identification between true and fitted labels is needed. The estimates
can be permuted and zero-padded independently in the different directions. -/
theorem cells_of_moments {k J : ℕ} {C τ : ℝ}
    (hB : 100 ≤ B) (hd : (Fintype.card I : ℝ) ≤ B) (hτ : 0 < τ)
    (hk : 1 ≤ k) (hC : 2 ≤ C) (hCk : C*k ≤ B) (hJ : 0 < J) (hJ' : (J : ℝ) ≤ B^5)
    (ha : Fintype.card A ≤ k) (hr : Fintype.card R ≤ k)
    (hu : ∀ a, 0 ≤ u a)
    (hw : ∀ v ∈ directions g (1/B^65), ∀ r, 0 ≤ w v r)
    (hp : ∀ v ∈ directions g (1/B^65), ∀ a, 0 ≤ bil (V a) v v ∧ bil (V a) v v ≤ B^100)
    (hz : ∀ v ∈ directions g (1/B^65), ∀ r, 0 ≤ (z v r).2 ∧ (z v r).2 ≤ B^100)
    (hc : GMM.Transport.CutBound (2*k) (4*k-2) ((C*k)^(32*k)))
    (hm : ∀ v ∈ directions g (1/B^65), ∀ j ≤ 4*k-2,
      |(∑ a, u a * heat (proj m V v a) j) - ∑ r, w v r * heat (z v r) j| ≤ τ / B^(3000*k)) :
    ∃ E : Set ℝ, volume.real E ≤ τ / B^(250*k) ∧ τ / B^(250*k) < τ / (100 * J) ∧
      Cells g m (moments m V) u B (lawCuts B (proj m V))
        (cell (partition g B z w)) E (fun p => sample B z w p.val) := by
  let D := directions g (1/B^65)
  let s := fun v : ↑D => univ.image (proj m V v.val) ∪ univ.image (z v.val)
  let a := fun v : ↑D => atom (proj m V v.val) u
  let b := fun v : ↑D => atom (z v.val) (w v.val)
  have hf (v : ↑D) (i : A) : proj m V v.val i ∈ s v :=
    mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  have hg (v : ↑D) (r : R) : z v.val r ∈ s v :=
    mem_union_right _ (mem_image.mpr ⟨r,mem_univ _,rfl⟩)
  have hcard (v : ↑D) : (s v).card ≤ 2*k := by
    rw [two_mul]
    refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans ?_) (card_image_le.trans ?_))
    · simpa using ha
    · simpa using hr
  have hvar (v : ↑D) (x : Node) (hx : x ∈ s v) : 0 ≤ x.2 ∧ x.2 ≤ B^100 := by
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact hp _ v.property i
    · obtain ⟨r,_,rfl⟩ := mem_image.mp hx
      exact hz _ v.property r
  have hm' (v : ↑D) (j : ℕ) (hj : j ≤ 4*k-2) :
      |raw (s v) (a v) j - raw (s v) (b v) j| ≤ τ / B^(3000*k) := by
    unfold raw a b
    rw [sum_atom _ _ (fun x => heat x j) (hf v),sum_atom _ _ (fun x => heat x j) (hg v)]
    exact hm _ v.property j hj
  obtain ⟨he,hlt⟩ := GMM.Transport.coupled_parameters s a b hB hτ hk hC hCk
    (count_dirs hB hd) hJ hJ' hcard hvar
    (fun _ _ _ => atom_nonneg _ hu _)
    (fun v _ _ => atom_nonneg _ (hw _ v.property) _) hc hm'
  let U := {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ v, (B^550)⁻¹ <
      |stack (s v) (B^100) (a v) t - stack (s v) (B^100) (b v) t|}
  have heq : volume ({1} ∪ U) = volume U := by
    apply le_antisymm
    · simpa using measure_union_le (μ := volume) ({1} : Set ℝ) U
    exact measure_mono Set.subset_union_right
  refine ⟨{1} ∪ U,?_,hlt,cells_from_cuts _ ?_ ?_⟩
  · unfold Measure.real
    rw [heq]
    exact he
  · rintro t (ht|ht)
    · exact (show t = 1 from ht).symm ▸ ⟨zero_lt_one,le_rfl⟩
    exact ⟨ht.1.1,ht.1.2.le⟩
  intro t ht hnot v hv
  let i : ↑D := ⟨v,queried_mem hv⟩
  have ht1 : t < 1 := ht.2.lt_of_ne fun e => hnot (.inl e)
  have h : |stack (s i) (B^100) (a i) t - stack (s i) (B^100) (b i) t| ≤ (B^550)⁻¹ :=
    le_of_not_gt fun hbad => hnot (.inr ⟨⟨ht.1,ht1⟩,i,hbad⟩)
  unfold a b at h
  rw [stack_atom _ hu (hf i) ht.1,stack_atom _ (hw _ i.property) (hg i) ht.1] at h
  change |sample B (proj m V) (fun _ => u) t v - sample B z w t v| ≤ _ at h
  rw [sample_proj, abs_sub_comm] at h
  rw [one_div]
  exact h

#print axioms GMM.Direction.cells_of_moments

def tuple (g : Vec I) (B : ℝ) (f : Vec I → ℝ) : Vec I × Mat I :=
  (estimateM f g (1/B^65), estimateS f g (1/B^65))

def listing (g : Vec I) (B ℓ : ℝ) (z : Vec I → R → Node) (w : Vec I → R → ℝ) :
    Finset (Vec I × Mat I) := by
  classical
  let P := partition g B z w
  exact ((univ : Finset ↑P).filter (fun p =>
    kept B ℓ g (volume.real (cell P p)) (sample B z w p.val))).image
      (fun p => tuple g B (sample B z w p.val))

structure Represents (m : A → Vec I) (V : A → Mat I) (u : A → ℝ) (B τ : ℝ)
    (L : Finset (Vec I × Mat I)) : Prop where
  sound : ∀ x ∈ L, ∃ a, 0 < u a ∧ D x.1 x.2 (m a) (V a) ≤ 1 / B^370
  covers : ∀ a, τ / 2 ≤ u a → nrm (m a)^2 + trace (V a) ≤ 16 * (Fintype.card I : ℝ) →
    ∃ x ∈ L, D x.1 x.2 (m a) (V a) ≤ 1 / B^370

theorem listing_card {k : ℕ} {ℓ : ℝ} (hk : 1 ≤ k) (hr : Fintype.card R ≤ k)
    (hd : 1 ≤ Fintype.card I) :
    (listing g B ℓ z w).card ≤ 10*k*(Fintype.card I)^2 := by
  classical
  unfold listing
  refine card_image_le.trans ((card_filter_le _ _).trans ?_)
  rw [card_univ, Fintype.card_coe]
  exact partition_card hk hr hd

private theorem bad_bounds {J : ℕ} {τ x : ℝ} (hJ : 0 < J) (hτ : 0 < τ)
    (hx : x < τ / (100 * J)) :
    0 < τ / (20 * J) ∧ x < τ / (20 * J) ∧ x ≤ τ/100 := by
  have h1 : (1:ℝ) ≤ J := by exact_mod_cast hJ
  exact ⟨by positivity,hx.trans_le (div_le_div_of_nonneg_left hτ.le
    (by positivity) (by linarith)),hx.le.trans (div_le_div_of_nonneg_left hτ.le
    (by norm_num) (by linarith))⟩

private theorem len_bound {J N : ℕ} {τ : ℝ} (hJ : 0 < J) (hτ : 0 < τ) (hn : N ≤ J) :
    (N : ℝ) * (τ / (20 * J)) ≤ τ / 20 := by
  calc
    _ ≤ (J : ℝ) * (τ / (20 * J)) := by gcongr
    _ = _ := by have h : (0:ℝ) < J := by positivity
                field_simp

/-- The finite list uses only the fitted univariate laws and the sampled
base direction. The true labels and the exceptional set occur only in the proof. -/
theorem reconstruct {k J : ℕ} {τ : ℝ} (hB : 100 ≤ B)
    (hd : (Fintype.card I : ℝ) ≤ B) (hd₀ : 1 ≤ Fintype.card I)
    (hg : ∀ i, |g i| ≤ 1) (hτ : 0 < τ)
    (hk : 1 ≤ k) (hr : Fintype.card R ≤ k) (hJ : 0 < J) (hJ' : 10*k*(Fintype.card I)^2 ≤ J)
    (hu : ∀ a, 0 ≤ u a) (hsum : ∑ a, u a ≤ 1)
    (hs : ∀ a, Sym (V a)) (hp : ∀ a, PSD (V a))
    (ho : SameOrder m (moments m V) g B)
    {E : Set ℝ} (he : volume.real E < τ / (100 * J))
    (hc : Cells g m (moments m V) u B (lawCuts B (proj m V))
        (cell (partition g B z w)) E (fun p => sample B z w p.val)) :
    Represents m V u B τ (listing g B (τ / (20 * J)) z w) := by
  classical
  have hb : 16 ≤ B := by linarith
  have hsym (a : A) : Sym (moments m V a) := KOf_sym _ (hs _)
  obtain ⟨hlen,hbad,hbad'⟩ := bad_bounds hJ hτ he
  have hcount : Fintype.card ↑(partition g B z w) ≤ J := by
    rw [Fintype.card_coe]
    exact (partition_card hk hr hd₀).trans hJ'
  constructor
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨a,ha,h⟩ := sound_cells hb hd hg hu hsym ho grid_proj hc hbad j (mem_filter.mp hj).2
    refine ⟨a,ha,?_⟩
    simpa only [tuple,moments,cov_KOf] using h
  · intro a ha hmoment
    obtain ⟨j,hj,h⟩ := cover_cells hb hd hg hu hsum ho grid_proj hc hlen
      (len_bound hJ hτ hcount) hτ hbad' a ha rfl (hs a) (hp a) hmoment
    exact ⟨_,mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩,h⟩

#print axioms GMM.Direction.reconstruct

end GMM.Direction
end
end PartProjectionFit

section PartCrudeList
/-! Crude list from approximate projected moments. Feasibility is proved for
a fixed compact scalar search box. The function `solver` picks an exact
feasible point by choice. Its implementation cost is not asserted here. -/
noncomputable section
namespace GMM.Direction
open MeasureTheory Finset GMM.Lift
open GMM.Transport (Node heat CutBound)

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {I : Type*} [Fintype I] [DecidableEq I] {k d : ℕ} {B C τ : ℝ}
  {m : Fin k → Vec I} {V : Fin k → Mat I} {u : Fin k → ℝ} {v g : Vec I}

theorem mem_queried {s : ℝ} (hv : v ∈ directions g s) : Queried g s v := by
  classical
  unfold directions at hv
  rcases mem_union.mp hv with hv|hv
  · rcases mem_union.mp hv with hv|hv
    · rcases mem_union.mp hv with hv|hv
      · exact Or.inl (mem_singleton.mp hv)
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hv
        exact Or.inr (.inl ⟨i,rfl⟩)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact Or.inr (.inr (.inl ⟨i,rfl⟩))
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hv
  exact Or.inr (.inr (.inr ⟨i,j,(mem_filter.mp hij).2,rfl⟩))

omit [DecidableEq I] in
theorem projected_mean (v x : Vec I) :
    |∑ i, v i * x i| ≤ nrm v * nrm x := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset I) v x
  rw [← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _) _)

omit [DecidableEq I] in
theorem projected_var (hv : nrm v ≤ 3 * Real.sqrt (Fintype.card I))
    {S : Mat I} (hp : PSD S) (hcap : ∀ x, bil S x x ≤ nrm x ^ 2 * B^20) :
    0 ≤ bil S v v ∧ bil S v v ≤ 9 * (Fintype.card I : ℝ) * B^20 := by
  refine ⟨hp _,(hcap _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) hv 2).trans ?_
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  norm_num

private theorem var_cap (hB : 100 ≤ B) (hd : (d:ℝ) ≤ B) :
    9 * (d : ℝ) * B^20 ≤ B^100 := by
  have h1 : 1 ≤ B := by linarith
  have h0 : 0 < B := by linarith
  calc
    _ ≤ B * B * B^20 := by gcongr; linarith
    _ = B^22 := by ring
    _ ≤ _ := pow_le_pow_right₀ h1 (by norm_num)

private theorem tail_ratio (hB : 100 ≤ B) (hd : (d:ℝ) ≤ B) (hτ : 0 < τ)
    (hτ' : τ ≤ 1) {z : ℝ} (hz : B^30/τ < z) :
    3 * Real.sqrt d ≤ z ∧ 9 * (d : ℝ) * B^20 ≤ z^2 := by
  have h1 : 1 ≤ B := by linarith
  have h0 : 0 < B := by linarith
  have h₂ : B^30 ≤ z := (le_div_iff₀ hτ).mpr
    (mul_le_of_le_one_right (by positivity) hτ') |>.trans hz.le
  have hz0 : 0 ≤ z := (by positivity : 0 ≤ B^30).trans h₂
  have hh : 9 * (d : ℝ) * B^20 ≤ z^2 := by
    calc
      _ ≤ B*B*B^20 := by gcongr; linarith
      _ = B^22 := by ring
      _ ≤ B^60 := pow_le_pow_right₀ h1 (by norm_num)
      _ = (B^30)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h₂ 2
  refine ⟨?_,hh⟩
  have h₃ : (3 * Real.sqrt d)^2 ≤ z^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    norm_num
    exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)).trans hh
  nlinarith [Real.sqrt_nonneg (d:ℝ)]

structure ScalarFit (k : ℕ) where
  node : Fin k → Node
  weight : Fin k → ℝ

def Constraints (k d : ℕ) (B τ : ℝ) (M : ℕ → ℝ) (f : ScalarFit k) : Prop :=
  (∀ i, 0 ≤ f.weight i) ∧ (∑ i, f.weight i ≤ 1) ∧
  (∀ i, |(f.node i).1| ≤ 3 * Real.sqrt d * (B^30/τ)) ∧
  (∀ i, 0 ≤ (f.node i).2 ∧ (f.node i).2 ≤ 9 * (d:ℝ) * B^20) ∧
  ∀ j ≤ 4*k-2, |(∑ i, f.weight i * heat (f.node i) j) - M j| ≤ (τ / B^(3000*k)) / 4

def solver (k d : ℕ) (B τ : ℝ) (M : ℕ → ℝ) : ScalarFit k := by
  classical
  exact if h : ∃ f, Constraints k d B τ M f then Classical.choose h else ⟨0,0⟩

def Accurate (m : Fin k → Vec I) (V : Fin k → Mat I) (u : Fin k → ℝ)
    (B τ : ℝ) (M : ℕ → ℝ) (v : Vec I) : Prop :=
  ∀ j ≤ 4*k-2, |(∑ i, u i * heat (proj m V v i) j) - M j| ≤ (τ / B^(3000*k)) / 20

omit [DecidableEq I] in
theorem solve_scalar {M : ℕ → ℝ}
    (hB : 100 ≤ B) (hk : 1 ≤ k) (hk' : (k:ℝ) ≤ B) (hd : (Fintype.card I : ℝ) ≤ B)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hu : ∀ a, 0 ≤ u a) (hsum : ∑ a, u a ≤ 1)
    (he : ∀ a, u a ≤ Real.exp (-(nrm (m a)^2 / (2*B^20))))
    (hp : ∀ a, PSD (V a)) (hcap : ∀ a x, bil (V a) x x ≤ nrm x ^ 2 * B^20)
    (hv : nrm v ≤ 3 * Real.sqrt (Fintype.card I))
    (hm : Accurate m V u B τ M v) :
    Constraints k (Fintype.card I) B τ M (solver k (Fintype.card I) B τ M) := by
  classical
  let z := fun i => nrm (m i)
  let x := proj m V v
  have hvar (i : Fin k) : 0 ≤ (x i).2 ∧ (x i).2 ≤ 9 * (Fintype.card I:ℝ) * B^20 :=
    projected_var hv (hp i) (hcap i)
  have hx (i : Fin k) : |(x i).1| ≤ 3 * Real.sqrt (Fintype.card I) * z i :=
    (projected_mean v (m i)).trans (mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg _))
  have hfar (i : Fin k) (hi : B^30/τ < z i) :
      |(x i).1| ≤ z i ^ 2 ∧ |(x i).2| ≤ z i ^ 2 := by
    obtain ⟨h₁,h₂⟩ := tail_ratio hB hd hτ hτ' hi
    rw [abs_of_nonneg (hvar i).1]
    refine ⟨(hx i).trans ?_,(hvar i).2.trans h₂⟩
    rw [sq]
    exact mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg _)
  let W := fun i => if z i ≤ B^30/τ then u i else 0
  let X : Fin k → Node := fun i => if z i ≤ B^30/τ then x i else 0
  obtain ⟨hw,hmatch⟩ := GMM.Scalar.feasible x u z B τ M hB hk hk' hτ hτ' hu he hfar hm
  have hex : ∃ f, Constraints k (Fintype.card I) B τ M f := by
    refine ⟨⟨X,W⟩,fun i => (hw i).1,(sum_le_sum fun i _ => (hw i).2).trans hsum,?_,?_,?_⟩
    · intro i
      change |(X i).1| ≤ _
      unfold X
      split
      · rename_i hi
        exact (hx i).trans (mul_le_mul_of_nonneg_left hi (by positivity))
      · simp only [Prod.fst_zero,abs_zero]
        have : 0 < B := by linarith
        positivity
    · intro i
      change 0 ≤ (X i).2 ∧ (X i).2 ≤ _
      unfold X
      split
      · exact hvar i
      · simp only [Prod.snd_zero,le_refl,true_and]
        positivity
    · intro j hj
      have heq : (∑ i, W i * heat (X i) j) = ∑ i, W i * heat (x i) j := by
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : z i ≤ B^30/τ <;> simp [X,W,hi]
      change |(∑ i, W i * heat (X i) j) - M j| ≤ _
      rw [heq]
      exact hmatch j hj
  unfold solver
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

omit [DecidableEq I] in
theorem scalar_accuracy {M : ℕ → ℝ} {f : ScalarFit k} (hB : 100 ≤ B) (hτ : 0 < τ)
    (hm : Accurate m V u B τ M v) (hf : Constraints k d B τ M f) :
    ∀ j ≤ 4*k-2, |(∑ i, u i * heat (proj m V v i) j) - ∑ i, f.weight i * heat (f.node i) j| ≤
      τ / B^(3000*k) := by
  intro j hj
  have h0 : 0 < B := by linarith
  have h := hf.2.2.2.2 j hj
  rw [abs_sub_comm] at h
  refine (abs_sub_le _ (M j) _).trans ?_
  linarith [hm j hj, show 0 ≤ τ / B^(3000*k) by positivity]

#print axioms GMM.Direction.solve_scalar

def budget (k d : ℕ) : ℕ := 10*k*d^2

private theorem budget_le (hB : 100 ≤ B) (hd : (d : ℝ) ≤ B) (hk : (k : ℝ) ≤ B) :
    (budget k d : ℝ) ≤ B^5 := by
  have h : 1 ≤ B := by linarith
  unfold budget
  push_cast
  calc
    _ ≤ B*B*B^2 := by gcongr; linarith
    _ = B^4 := by ring
    _ ≤ _ := pow_le_pow_right₀ h (by norm_num)

def readout (k : ℕ) (B : ℝ) (g : Vec I) (M : Vec I → ℕ → ℝ) (v : Vec I) (j : ℕ) : ℝ :=
  if v ∈ directions g (1/B^65) ∧ j ≤ 4*k-2 then M v j else 0

def fit (k : ℕ) (B τ : ℝ) (g : Vec I) (M : Vec I → ℕ → ℝ) (v : Vec I) : ScalarFit k :=
  solver k (Fintype.card I) B τ (readout k B g M v)

def crude (k : ℕ) (B τ : ℝ) (g : Vec I) (M : Vec I → ℕ → ℝ) : Finset (Vec I × Mat I) :=
  listing g B (τ / (20 * budget k (Fintype.card I)))
    (fun v => (fit k B τ g M v).node) (fun v => (fit k B τ g M v).weight)

theorem only_queries {M N : Vec I → ℕ → ℝ}
    (h : ∀ v ∈ directions g (1/B^65), ∀ j ≤ 4*k-2, M v j = N v j) :
    crude k B τ g M = crude k B τ g N := by
  have heq : readout k B g M = readout k B g N := by
    funext v j
    unfold readout
    split
    · rename_i hv
      exact h _ hv.1 _ hv.2
    · rfl
  unfold crude fit
  rw [heq]

theorem crude_card (hk : 1 ≤ k) (hd : 1 ≤ Fintype.card I) (M : Vec I → ℕ → ℝ) :
    (crude k B τ g M).card ≤ budget k (Fintype.card I) :=
  listing_card hk (Fintype.card_fin k).le hd

theorem crude_on_order
    (hB : 100 ≤ B) (hk : 1 ≤ k) (hd : (Fintype.card I : ℝ) ≤ B)
    (hd₀ : 1 ≤ Fintype.card I) (hC : 2 ≤ C) (hCk : C*k ≤ B)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hu : ∀ a, 0 ≤ u a) (hsum : ∑ a, u a ≤ 1)
    (he : ∀ a, u a ≤ Real.exp (-(nrm (m a)^2 / (2*B^20))))
    (hs : ∀ a, Sym (V a)) (hp : ∀ a, PSD (V a))
    (hcap : ∀ a x, bil (V a) x x ≤ nrm x ^ 2 * B^20)
    (hc : CutBound (2*k) (4*k-2) ((C*k)^(32*k)))
    (hg : ∀ i, |g i| ≤ 1) (ho : SameOrder m (moments m V) g B)
    (M : Vec I → ℕ → ℝ)
    (hm : ∀ v ∈ directions g (1/B^65), Accurate m V u B τ (M v) v) :
    Represents m V u B τ (crude k B τ g M) := by
  have hk' : (k:ℝ) ≤ B :=
    (le_mul_of_one_le_left (Nat.cast_nonneg k) (by linarith : 1 ≤ C)).trans hCk
  have hv (v : Vec I) (hv : v ∈ directions g (1/B^65)) :
      nrm v ≤ 3 * Real.sqrt (Fintype.card I) :=
    query_norm (by linarith : 16 ≤ B) hg (mem_queried hv)
  have hm' (v : Vec I) (hv : v ∈ directions g (1/B^65)) :
      Accurate m V u B τ (readout k B g M v) v := by
    intro j hj
    rw [readout,ite_eq_left ⟨hv,hj⟩]
    exact hm v hv j hj
  have hf (v : Vec I) (h : v ∈ directions g (1/B^65)) :
      Constraints k (Fintype.card I) B τ (readout k B g M v) (fit k B τ g M v) :=
    solve_scalar hB hk hk' hd hτ hτ' hu hsum he hp hcap (hv v h) (hm' v h)
  have hJ : 0 < budget k (Fintype.card I) := by unfold budget; positivity
  have hc₀ : Fintype.card (Fin k) ≤ k := (Fintype.card_fin k).le
  obtain ⟨E,hE,hE',hcells⟩ := cells_of_moments
    (z := fun v => (fit k B τ g M v).node) (w := fun v => (fit k B τ g M v).weight)
    (m := m) (V := V) (g := g) hB hd hτ hk hC hCk hJ (budget_le hB hd hk') hc₀ hc₀
    hu (fun v h => (hf v h).1)
    (fun v h i => ⟨hp i v, (projected_var (hv v h) (hp i) (hcap i)).2.trans (var_cap hB hd)⟩)
    (fun v h i => ⟨((hf v h).2.2.2.1 i).1, ((hf v h).2.2.2.1 i).2.trans (var_cap hB hd)⟩)
    hc (fun v h => scalar_accuracy hB hτ (hm' v h) (hf v h))
  exact reconstruct hB hd hd₀ hg hτ hk hc₀ hJ le_rfl hu hsum hs hp ho (hE.trans_lt hE') hcells

#print axioms GMM.Direction.crude_on_order
#print axioms GMM.Direction.only_queries

end GMM.Direction
end
end PartCrudeList

section PartBisection
noncomputable section
namespace GMM.Bisection

/-! Finite coordinate bisection with a Boolean feasibility oracle for
axis-aligned boxes. Each refinement calls the oracle only on the lower half.
The global feasible set need not be convex or connected. -/

structure Box (ι : Type*) where
  lo : ι → ℝ
  hi : ι → ℝ

variable {ι : Type*} [DecidableEq ι] {P : (ι → ℝ) → Prop}
  {O : Box ι → Bool} {b : Box ι}

def Inside (b : Box ι) (x : ι → ℝ) := ∀ i, b.lo i ≤ x i ∧ x i ≤ b.hi i

def Feasible (P : (ι → ℝ) → Prop) (b : Box ι) := ∃ x, P x ∧ Inside b x

def Valid (P : (ι → ℝ) → Prop) (O : Box ι → Bool) := ∀ b, O b = true ↔ Feasible P b

def width (b : Box ι) (i : ι) := b.hi i - b.lo i

def mid (b : Box ι) (i : ι) := (b.hi i + b.lo i) / 2

def low (b : Box ι) (i : ι) : Box ι :=
  ⟨b.lo, fun j => if j = i then mid b i else b.hi j⟩

def high (b : Box ι) (i : ι) : Box ι :=
  ⟨fun j => if j = i then mid b i else b.lo j,b.hi⟩

def step (O : Box ι → Bool) (b : Box ι) (i : ι) : Box ι :=
  if O (low b i) then low b i else high b i

theorem step_ok (hO : Valid P O) (hb : Feasible P b) (i : ι) :
    Feasible P (step O b i) := by
  unfold step
  split
  · rename_i h
    exact (hO _).mp h
  rename_i h
  obtain ⟨x,hx,hb⟩ := hb
  have hh : mid b i < x i := by
    by_contra! h'
    apply h
    refine (hO _).mpr ⟨x,hx,fun j => ⟨(hb j).1,?_⟩⟩
    by_cases hj : j = i
    · subst j
      simpa [low] using h'
    simpa [low,hj] using (hb j).2
  refine ⟨x,hx,fun j => ⟨?_,(hb j).2⟩⟩
  by_cases hj : j = i
  · subst j
    simpa [high] using hh.le
  simpa [high,hj] using (hb j).1

theorem step_le (hb : Feasible P b) (O : Box ι → Bool) (i j : ι) :
    b.lo j ≤ (step O b i).lo j ∧ (step O b i).hi j ≤ b.hi j := by
  obtain ⟨x,_,hx⟩ := hb
  have h := (hx i).1.trans (hx i).2
  by_cases hji : j = i
  · subst j
    unfold step
    split <;> simp [low,high,mid] <;> linarith
  unfold step
  split <;> simp [low,high,hji]

theorem step_width (O : Box ι → Bool) (b : Box ι) (i : ι) :
    width (step O b i) i = width b i / 2 := by
  unfold step
  split <;> simp [width,low,high,mid] <;> ring

def sweep (O : Box ι → Bool) : List ι → Box ι → Box ι
  | [], b => b
  | i :: L, b => sweep O L (step O b i)

theorem sweep_ok (hO : Valid P O) (hb : Feasible P b) (L : List ι) :
    Feasible P (sweep O L b) ∧
    (∀ j, b.lo j ≤ (sweep O L b).lo j ∧ (sweep O L b).hi j ≤ b.hi j) ∧
    ∀ j ∈ L, width (sweep O L b) j ≤ width b j / 2 := by
  induction L generalizing b with
  | nil => simp [sweep,hb]
  | cons i L ih =>
    rw [sweep]
    obtain ⟨h₁,h₂,h₃⟩ := ih (step_ok hO hb i)
    refine ⟨h₁,fun j => ⟨(step_le hb O i j).1.trans (h₂ j).1,
      (h₂ j).2.trans (step_le hb O i j).2⟩,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · rw [← step_width O]
      exact sub_le_sub (h₂ j).2 (h₂ j).1
    · exact (h₃ j hj).trans (div_le_div_of_nonneg_right
        (sub_le_sub (step_le hb O i j).2 (step_le hb O i j).1) (by norm_num))

variable [Fintype ι]

def refineBox (O : Box ι → Bool) (b : Box ι) : ℕ → Box ι
  | 0 => b
  | n+1 => sweep O Finset.univ.toList (refineBox O b n)

theorem refine_ok (hO : Valid P O) (hb : Feasible P b) (n : ℕ) :
    Feasible P (refineBox O b n) ∧
    (∀ j, b.lo j ≤ (refineBox O b n).lo j ∧ (refineBox O b n).hi j ≤ b.hi j) ∧
    ∀ j, width (refineBox O b n) j ≤ width b j / 2^n := by
  induction n with
  | zero => simp [refineBox,hb]
  | succ n ih =>
    rw [refineBox]
    obtain ⟨h₁,h₂,h₃⟩ := sweep_ok hO ih.1 Finset.univ.toList
    refine ⟨h₁,fun j => ⟨(ih.2.1 j).1.trans (h₂ j).1,(h₂ j).2.trans (ih.2.1 j).2⟩,?_⟩
    intro j
    rw [pow_succ,← div_div]
    exact (h₃ j (by simp)).trans (div_le_div_of_nonneg_right (ih.2.2 j) (by norm_num))

/-- Use the lower corner, preserving upper bounds on total nonnegative mass. -/
theorem approximation (hO : Valid P O) (hb : Feasible P b) (n : ℕ) :
    Inside b (refineBox O b n).lo ∧
    ∃ x, P x ∧ Inside b x ∧ ∀ j, (refineBox O b n).lo j ≤ x j ∧
      |(refineBox O b n).lo j - x j| ≤ width b j / 2^n := by
  obtain ⟨⟨x,hx,hmem⟩,h₂,h₃⟩ := refine_ok hO hb n
  refine ⟨fun j => ⟨(h₂ j).1,(hmem j).1.trans ((hmem j).2.trans (h₂ j).2)⟩,x,hx,
    fun j => ⟨(h₂ j).1.trans (hmem j).1,(hmem j).2.trans (h₂ j).2⟩,
    fun j => ⟨(hmem j).1,?_⟩⟩
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hmem j).1)]
  exact (sub_le_sub_right (hmem j).2 _).trans (h₃ j)

#print axioms GMM.Bisection.approximation

end GMM.Bisection
end
end PartBisection

section PartMomentMesh
noncomputable section
namespace GMM.MomentMesh
open GMM.Transport (Node heat)
open Finset

set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {U δ x y s t : ℝ} {n m k j : ℕ}

structure Close (δ U : ℝ) (n : ℕ) (x y : ℝ) : Prop where
  left : |x| ≤ U^n
  right : |y| ≤ U^n
  gap : |x-y| ≤ δ * U^n

theorem Close.mul (hU : 2 ≤ U) (hδ : 0 ≤ δ) (h : Close δ U n x y) (g : Close δ U m s t) :
    Close δ U (n+m+1) (x*s) (y*t) := by
  have h₁ : 1 ≤ U := by linarith
  have h₀ : 0 ≤ U := by linarith
  have hle : U^n*U^m ≤ U^(n+m+1) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ h₁ (by omega)
  constructor
  · rw [abs_mul]
    exact (mul_le_mul h.left g.left (abs_nonneg _) (by positivity)).trans hle
  · rw [abs_mul]
    exact (mul_le_mul h.right g.right (abs_nonneg _) (by positivity)).trans hle
  · rw [show x*s-y*t=(x-y)*s+y*(s-t) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul h.gap g.left (abs_nonneg _) (by positivity))
      (mul_le_mul h.right g.gap (abs_nonneg _) (by positivity))).trans ?_
    rw [pow_succ,pow_add]
    linarith [mul_le_mul_of_nonneg_left hU (show 0 ≤ δ*U^n*U^m by positivity)]

theorem Close.pow (hU : 2 ≤ U) (hδ : 0 ≤ δ) (h : Close δ U 1 x y) (j : ℕ) :
    Close δ U (2*j) (x^j) (y^j) := by
  induction j with
  | zero => simpa using (show Close δ U 0 1 1 from
      ⟨by simp,by simp,by simpa using hδ⟩)
  | succ j ih =>
    rw [pow_succ,pow_succ,show 2*(j+1)=2*j+1+1 by omega]
    exact ih.mul hU hδ h

theorem Close.mono (hU : 1 ≤ U) (hδ : 0 ≤ δ) (h : Close δ U n x y) (hle : n ≤ m) :
    Close δ U m x y :=
  let hu := pow_le_pow_right₀ hU hle
  ⟨h.left.trans hu,h.right.trans hu,h.gap.trans (mul_le_mul_of_nonneg_left hu hδ)⟩

theorem Close.half (h : Close δ U 1 x y) : Close δ U 1 (x/2) (y/2) := by
  constructor
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [h.left,abs_nonneg x]
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [h.right,abs_nonneg y]
  · rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [h.gap,abs_nonneg (x-y)]

private theorem fact_bound (j : ℕ) (hj : (j:ℝ) ≤ U) :
    (j.factorial : ℝ) ≤ U^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    exact mul_le_mul hj (ih ((Nat.cast_le.mpr (Nat.le_succ _)).trans hj))
      (by positivity) ((Nat.cast_nonneg _).trans hj)

def coeff (j i : ℕ) : ℝ := (j.factorial : ℝ) / (i.factorial * ((j-2*i).factorial : ℝ))

theorem coeff_close (hδ : 0 ≤ δ) (hj : (j:ℝ) ≤ U) (i : ℕ) :
    Close δ U j (coeff j i) (coeff j i) := by
  have hf (l : ℕ) : (1:ℝ) ≤ l.factorial := by
    exact_mod_cast (show 1 ≤ l.factorial from Nat.factorial_pos l)
  have hd := one_le_mul_of_one_le_of_one_le (hf i) (hf (j-2*i))
  have h0 : 0 ≤ U := (Nat.cast_nonneg _).trans hj
  have h : |coeff j i| ≤ U^j := by
    unfold coeff
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_self (by positivity) hd).trans (fact_bound j hj)
  exact ⟨h,h,by rw [sub_self, abs_zero]; positivity⟩

theorem Close.sum {A : Type*} {s : Finset A} {f g : A → ℝ}
    (hU : 2 ≤ U) (hδ : 0 ≤ δ) (hs : (s.card:ℝ) ≤ U) (h : ∀ i ∈ s, Close δ U n (f i) (g i)) :
    Close δ U (n+1) (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  have h₀ : 0 ≤ U := by linarith
  have hh (a : A → ℝ) (b : ℝ) (hb : 0 ≤ b) (ha : ∀ i ∈ s, |a i| ≤ b) :
      |∑ i ∈ s, a i| ≤ b * U := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ha).trans ?_)
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hs hb
  constructor
  · rw [pow_succ]
    exact hh f _ (by positivity) (fun i hi => (h i hi).left)
  · rw [pow_succ]
    exact hh g _ (by positivity) (fun i hi => (h i hi).right)
  · rw [← sum_sub_distrib,pow_succ,← mul_assoc]
    exact hh _ _ (by positivity) (fun i hi => (h i hi).gap)

theorem heat_close {x y : Node} (hU : 2 ≤ U) (hδ : 0 ≤ δ) (hj : (j:ℝ)+1 ≤ U)
    (hm : Close δ U 1 x.1 y.1) (hv : Close δ U 1 x.2 y.2) :
    Close δ U (5*j+3) (heat x j) (heat y j) := by
  have h₁ : 1 ≤ U := by linarith
  unfold heat
  refine Close.sum (n := 5*j+2) hU hδ ?_ ?_
  · rw [card_range,Nat.cast_add,Nat.cast_one]
    exact (add_le_add_left (Nat.cast_le.mpr (Nat.div_le_self j 2)) _).trans hj
  intro i hi
  have := mem_range.mp hi
  have h := ((coeff_close hδ (show (j:ℝ) ≤ U by linarith) i).mul hU hδ
    (hv.half.pow hU hδ i)).mul hU hδ (hm.pow hU hδ (j-2*i))
  exact h.mono h₁ hδ (by omega)

/-- Polynomial Lipschitz bound for the whole univariate moment vector
through order 4k−2. -/
theorem mixture {x y : Fin k → Node} {w u : Fin k → ℝ} (hU : 2 ≤ U) (hδ : 0 ≤ δ)
    (hk : 1 ≤ k) (hkU : 4 * (k:ℝ)+1 ≤ U) (hj : j ≤ 4*k-2)
    (hw : ∀ i, Close δ U 1 (w i) (u i))
    (hm : ∀ i, Close δ U 1 (x i).1 (y i).1)
    (hv : ∀ i, Close δ U 1 (x i).2 (y i).2) :
    |(∑ i, w i * heat (x i) j) - ∑ i, u i * heat (y i) j| ≤ δ * U^(24*k) := by
  have h₁ : 1 ≤ U := by linarith
  have hj' : (j:ℝ)+1 ≤ U := by
    have hj'' : (j:ℝ) ≤ 4*k := by exact_mod_cast (by omega : j ≤ 4*k)
    linarith
  have hk' : ((univ : Finset (Fin k)).card : ℝ) ≤ U := by
    rw [card_univ,Fintype.card_fin]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h (i : Fin k) (hi : i ∈ univ) :=
    (hw i).mul hU hδ (heat_close (x := x i) (y := y i) hU hδ hj' (hm i) (hv i))
  exact ((Close.sum hU hδ hk' h).mono h₁ hδ (by omega : 1+(5*j+3)+1+1 ≤ 24*k)).gap

#print axioms GMM.MomentMesh.mixture

def rounds (k : ℕ) (Z : ℝ) : ℕ := ⌈((4100*k:ℕ) : ℝ) * Real.log Z / Real.log 2⌉₊

theorem rounds_spec {Z : ℝ} (hz : 1 ≤ Z) (k : ℕ) :
    Z^(4100*k) ≤ (2:ℝ)^(rounds k Z) ∧
    (rounds k Z : ℝ) ≤ 4100*(k:ℝ) * Real.log Z / Real.log 2 + 1 := by
  have h₀ : 0 < Z := by linarith
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    exact (div_le_iff₀ h₂).mp (Nat.le_ceil _)
  unfold rounds
  have hl : 0 ≤ Real.log Z := Real.log_nonneg hz
  push_cast
  exact (Nat.ceil_lt_add_one (by positivity)).le

theorem mesh_small {B τ Z : ℝ} (hz : 100 ≤ Z) (hb : 1 ≤ B) (hbz : B ≤ Z)
    (hτ : 0 < τ) (hτz : τ⁻¹ ≤ Z) (hk : 1 ≤ k) :
    ((2:ℝ)^(rounds k Z))⁻¹ * (Z^40)^(24*k) ≤ (τ / B^(3000*k)) / 50 := by
  have hz' : 1 ≤ Z := by linarith
  have hz₀ : 0 < Z := by linarith
  have hb₀ : 0 < B := by linarith
  have h : (50:ℝ) * τ⁻¹ * B^(3000*k) * (Z^40)^(24*k) ≤ 2^(rounds k Z) := by
    calc
      _ ≤ Z * Z * Z^(3000*k) * (Z^40)^(24*k) := by gcongr; linarith
      _ = Z^(2+3000*k+40*(24*k)) := by rw [pow_add,pow_add,sq,pow_mul Z 40]
      _ ≤ Z^(4100*k) := pow_le_pow_right₀ hz' (by omega)
      _ ≤ _ := (rounds_spec hz' k).1
  field_simp at h ⊢
  linarith

#print axioms GMM.MomentMesh.mesh_small

end GMM.MomentMesh
end
end PartMomentMesh

section PartScalarSearch
noncomputable section
namespace GMM.Direction
open GMM.Bisection GMM.MomentMesh GMM.Lift
open GMM.Transport (heat)
open Finset

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-! A finite implementation of the scalar-fitting step relative to Boolean
decisions of real polynomial feasibility in a box. The output uses lower
endpoints, ensuring that total mass never increases and that every variance
stays nonnegative. -/

variable {k d : ℕ} {B τ : ℝ} {M : ℕ → ℝ}

abbrev Axes (k : ℕ) := Fin k × Fin 3

def encode (f : ScalarFit k) (p : Axes k) : ℝ :=
  if p.2 = 0 then f.weight p.1 else if p.2 = 1 then (f.node p.1).1 else (f.node p.1).2

def decode (x : Axes k → ℝ) : ScalarFit k :=
  ⟨fun i => (x (i,1),x (i,2)), fun i => x (i,0)⟩

theorem decode_encode (f : ScalarFit k) : decode (encode f) = f := by
  cases f
  simp [decode,encode]

def amax (d : ℕ) (B τ : ℝ) := 3 * Real.sqrt d * (B^30/τ)
def vmax (d : ℕ) (B : ℝ) := 9 * (d:ℝ) * B^20

def domain (k d : ℕ) (B τ : ℝ) : Box (Axes k) :=
  ⟨fun p => if p.2 = 1 then -(amax d B τ) else 0,
   fun p => if p.2 = 0 then 1 else if p.2 = 1 then amax d B τ else vmax d B⟩

def problem (k d : ℕ) (B τ : ℝ) (M : ℕ → ℝ) (x : Axes k → ℝ) :=
  Constraints k d B τ M (decode x)

theorem domain_ok {f : ScalarFit k} (hf : Constraints k d B τ M f) :
    Feasible (problem k d B τ M) (domain k d B τ) := by
  refine ⟨encode f,by simpa only [problem,decode_encode] using hf,?_⟩
  rintro ⟨i,j⟩
  have hw : f.weight i ≤ 1 :=
    (single_le_sum (f := f.weight) (fun a _ => hf.1 a) (mem_univ i)).trans hf.2.1
  fin_cases j
  · simpa [domain,encode] using And.intro (hf.1 i) hw
  · simpa [domain,encode,amax] using abs_le.mp (hf.2.2.1 i)
  · simpa [domain,encode,vmax] using hf.2.2.2.1 i

private theorem box_sizes (hB : 100 ≤ B) (hd : (d:ℝ) ≤ B) (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    2 * amax d B τ ≤ (B/τ)^40 ∧ vmax d B ≤ (B/τ)^40 := by
  let Z := B/τ
  have hz : B ≤ Z := (le_div_iff₀ hτ).mpr (mul_le_of_le_one_right (by linarith) hτ')
  have ht : τ⁻¹ ≤ Z := by rw [← one_div]; exact div_le_div_of_nonneg_right (by linarith) hτ.le
  have h1 : 1 ≤ Z := by linarith
  have h0 : 0 < B := by linarith
  have hs : Real.sqrt d ≤ Z := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith,hd.trans (hz.trans (by nlinarith))⟩
  constructor
  · unfold amax
    rw [div_eq_mul_inv]
    calc
      _ ≤ Z * (Z * Z * (Z^30 * Z)) := by gcongr <;> linarith
      _ = Z^34 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by norm_num)
  · unfold vmax
    calc
      _ ≤ Z * Z * Z^20 := by gcongr <;> linarith
      _ = Z^22 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by norm_num)

theorem coordinate_close {x y : Axes k → ℝ} {n : ℕ} (hB : 100 ≤ B)
    (hd : (d:ℝ) ≤ B) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hx : Inside (domain k d B τ) x) (hy : Inside (domain k d B τ) y)
    (p : Axes k) (hxy : |x p-y p| ≤ width (domain k d B τ) p / 2^n) :
    Close ((2:ℝ)^n)⁻¹ ((B/τ)^40) 1 (x p) (y p) := by
  have hz : B ≤ B/τ := (le_div_iff₀ hτ).mpr (mul_le_of_le_one_right (by linarith) hτ')
  have h1 : 1 ≤ (B/τ)^40 := one_le_pow₀ (by linarith)
  obtain ⟨ha,hv⟩ := box_sizes hB hd hτ hτ'
  have ha' : 0 ≤ amax d B τ := by unfold amax; positivity
  have hm (z : Axes k → ℝ) (h : Inside (domain k d B τ) z) : |z p| ≤ (B/τ)^40 := by
    refine abs_le.mpr ⟨le_trans ?_ (h p).1, le_trans (h p).2 ?_⟩
    all_goals
      rcases p with ⟨i,j⟩
      fin_cases j <;> simp [domain] <;> linarith
  have hw : width (domain k d B τ) p ≤ (B/τ)^40 := by
    rcases p with ⟨i,j⟩
    fin_cases j <;> simp [domain,width] <;> linarith
  constructor
  · simpa using hm x hx
  · simpa using hm y hy
  rw [pow_one,mul_comm,← div_eq_mul_inv]
  exact hxy.trans (div_le_div_of_nonneg_right hw (by positivity))

def search (k d : ℕ) (B τ : ℝ) (O : Box (Axes k) → Bool) : ScalarFit k :=
  decode (refineBox O (domain k d B τ) (rounds k (B/τ))).lo

structure Successful (k d : ℕ) (B τ : ℝ) (M : ℕ → ℝ) (f : ScalarFit k) : Prop where
  positive : ∀ i, 0 ≤ f.weight i
  mass : ∑ i, f.weight i ≤ 1
  means : ∀ i, |(f.node i).1| ≤ amax d B τ
  variances : ∀ i, 0 ≤ (f.node i).2 ∧ (f.node i).2 ≤ vmax d B
  fits : ∀ j ≤ 4*k-2, |(∑ i, f.weight i * heat (f.node i) j) - M j| ≤
    (τ / B^(3000*k)) / 4 + (τ / B^(3000*k)) / 50

theorem search_ok {O : Box (Axes k) → Bool} (hO : Valid (problem k d B τ M) O)
    (hB : 100 ≤ B) (hk : 1 ≤ k) (hk' : (k : ℝ) ≤ B)
    (hd : (d:ℝ) ≤ B) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    {f : ScalarFit k} (hf : Constraints k d B τ M f) :
    Successful k d B τ M (search k d B τ O) := by
  let Z := B / τ
  let n := rounds k Z
  let x := (refineBox O (domain k d B τ) n).lo
  have h1 : 1 ≤ B := by linarith
  have hbz : B ≤ Z := (le_div_iff₀ hτ).mpr (mul_le_of_le_one_right (by linarith) hτ')
  have hτz : τ⁻¹ ≤ Z := by rw [← one_div]; exact div_le_div_of_nonneg_right h1 hτ.le
  have hz : 100 ≤ Z := hB.trans hbz
  obtain ⟨hx,y,hy,hy',hxy⟩ := approximation hO (domain_ok hf) n
  change Constraints k d B τ M (decode y) at hy
  change Inside (domain k d B τ) x at hx
  have hclose (p : Axes k) : Close ((2:ℝ)^n)⁻¹ (Z^40) 1 (x p) (y p) :=
    coordinate_close hB hd hτ hτ' hx hy' p (hxy p).2
  change Successful k d B τ M (decode x)
  constructor
  · intro i
    simpa [decode,domain] using (hx (i,0)).1
  · exact (sum_le_sum (fun i _ => (hxy (i,0)).1)).trans hy.2.1
  · intro i
    rw [abs_le]
    simpa [decode,domain] using hx (i,1)
  · intro i
    simpa [decode,domain] using hx (i,2)
  intro j hj
  have hbig : Z^2 ≤ Z^40 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hU : 2 ≤ Z^40 := by nlinarith
  have hu : 4 * (k:ℝ) + 1 ≤ Z^40 := by nlinarith
  have h := GMM.MomentMesh.mixture (x := (decode x).node) (y := (decode y).node)
    (w := (decode x).weight) (u := (decode y).weight) hU
    (by positivity : 0 ≤ ((2:ℝ)^n)⁻¹) hk hu hj
    (fun i => hclose (i,0)) (fun i => hclose (i,1)) (fun i => hclose (i,2))
  have hsmall := h.trans (mesh_small hz h1 hbz hτ hτz hk)
  refine (abs_sub_le _ (∑ i, (decode y).weight i * heat ((decode y).node i) j) _).trans ?_
  rw [add_comm]
  exact add_le_add (hy.2.2.2.2 j hj) hsmall

theorem query_count (k : ℕ) (Z : ℝ) (hz : 1 ≤ Z) :
    ((univ : Finset (Axes k)).toList.length : ℝ) * rounds k Z ≤
      3*(k:ℝ)*(4100*(k:ℝ)*Real.log Z / Real.log 2 + 1) := by
  rw [length_toList, card_univ, Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_ofNat,mul_comm (k:ℝ)]
  exact mul_le_mul_of_nonneg_left (rounds_spec hz k).2 (by positivity)

#print axioms GMM.Direction.search_ok
#print axioms GMM.Direction.query_count

variable {I : Type*} [Fintype I] [DecidableEq I] {m : Fin k → Vec I}
  {V : Fin k → Mat I} {u : Fin k → ℝ} {v g : Vec I}

omit [DecidableEq I] in
theorem finite_solver {O : Box (Axes k) → Bool}
    (hO : Valid (problem k (Fintype.card I) B τ M) O)
    (hB : 100 ≤ B) (hk : 1 ≤ k) (hk' : (k:ℝ) ≤ B) (hd : (Fintype.card I : ℝ) ≤ B)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hu : ∀ a, 0 ≤ u a) (hsum : ∑ a, u a ≤ 1)
    (he : ∀ a, u a ≤ Real.exp (-(nrm (m a)^2 / (2*B^20))))
    (hp : ∀ a, PSD (V a)) (hcap : ∀ a x, bil (V a) x x ≤ nrm x ^ 2 * B^20)
    (hv : nrm v ≤ 3 * Real.sqrt (Fintype.card I))
    (hm : Accurate m V u B τ M v) :
    let f := search k (Fintype.card I) B τ O
    Successful k (Fintype.card I) B τ M f ∧
    ∀ j ≤ 4*k-2, |(∑ i, u i * heat (proj m V v i) j) - ∑ i, f.weight i * heat (f.node i) j| ≤
      τ / B^(3000*k) := by
  let f := search k (Fintype.card I) B τ O
  have hf := search_ok hO hB hk hk' hd hτ hτ'
    (solve_scalar hB hk hk' hd hτ hτ' hu hsum he hp hcap hv hm)
  refine ⟨hf,?_⟩
  intro j hj
  have h0 : 0 < B := by linarith
  have h := hf.fits j hj
  rw [abs_sub_comm] at h
  refine (abs_sub_le _ (M j) _).trans ?_
  linarith [hm j hj, show 0 ≤ τ / B^(3000*k) by positivity]

/-- The decision problem has an implementation by classical decidability.
This existence result does not bound its running time. -/
theorem oracle_exists (k d : ℕ) (B τ : ℝ) (M : ℕ → ℝ) :
    ∃ O, Valid (problem k d B τ M) O := by
  classical
  exact ⟨fun b => decide (Feasible (problem k d B τ M) b),fun b => by simp⟩

#print axioms GMM.Direction.finite_solver

end GMM.Direction
end
end PartScalarSearch

section PartRandomList
noncomputable section
namespace GMM.Direction
open MeasureTheory Finset GMM.Lift

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {k : ℕ} {B τ : ℝ}
  {m : Fin k → Vec I} {V : Fin k → Mat I} {u : Fin k → ℝ}
  (μ : Measure (Vec I)) [μ.IsAddHaarMeasure]

/-- Proposition CrudeList, statistical guarantee. The same measurable event
works for every oracle whose answers in the queried directions are accurate.
The solver is defined by exact choice in a bounded semialgebraic set. -/
theorem randomized_list
    (hB : 100 ≤ B) (hk : 1 ≤ k) (hd : (Fintype.card I : ℝ) ≤ B)
    (hCk : 2000000*(k : ℝ) ≤ B)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hu : ∀ a, 0 ≤ u a) (hsum : ∑ a, u a ≤ 1)
    (he : ∀ a, u a ≤ Real.exp (-(nrm (m a)^2 / (2*B^20))))
    (hs : ∀ a, Sym (V a)) (hp : ∀ a, PSD (V a))
    (hcap : ∀ a x, bil (V a) x x ≤ nrm x ^ 2 * B^20) :
    ∃ S : Set (Vec I), MeasurableSet S ∧ 1 - (B^12)⁻¹ ≤ (uniformCube μ).real S ∧
      ∀ g ∈ S, (directions g (1/B^65)).card ≤ 1 + 2*Fintype.card I + (Fintype.card I)^2 ∧
        (∀ v ∈ directions g (1/B^65), nrm v ≤ 3 * Real.sqrt (Fintype.card I)) ∧
        ∀ M : Vec I → ℕ → ℝ,
          (∀ v ∈ directions g (1/B^65), Accurate m V u B τ (M v) v) →
          (crude k B τ g M).card ≤ 10*k*(Fintype.card I)^2 ∧
          Represents m V u B τ (crude k B τ g M) := by
  have h₀ : 16 ≤ B := by linarith
  have hd₀ : 1 ≤ Fintype.card I := Fintype.card_pos
  have h₁ : (Fintype.card (Fin k) : ℝ) ≤ B := by
    rw [Fintype.card_fin]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨S,hS,hprob,horder⟩ := uniform_order μ m (moments m V)
    (fun a => KOf_sym _ (hs a)) h₀ hd h₁
  refine ⟨S,hS,hprob,?_⟩
  intro g hg
  obtain ⟨hbound,ho⟩ := horder g hg
  refine ⟨directions_card _ _,fun _ h => query_norm h₀ hbound (mem_queried h),?_⟩
  intro M hm
  exact ⟨crude_card hk hd₀ M,crude_on_order hB hk hd hd₀ (by norm_num : (2:ℝ) ≤ 2000000)
    hCk hτ hτ' hu hsum he hs hp hcap (GMM.Transport.cut_4k hk le_rfl) hbound ho M hm⟩

#print axioms GMM.Direction.randomized_list

end GMM.Direction
end
end PartRandomList

section PartOracleList
noncomputable section
namespace GMM.Direction
open MeasureTheory Finset GMM.Lift GMM.Bisection

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ} {B τ : ℝ}
  {m : Fin k → Vec I} {V : Fin k → Mat I} {u : Fin k → ℝ}
  {O : (ℕ → ℝ) → Box (Axes k) → Bool} {g : Vec I}

def bisectFit (k : ℕ) (B τ : ℝ) (g : Vec I) (M : Vec I → ℕ → ℝ)
    (O : (ℕ → ℝ) → Box (Axes k) → Bool) (v : Vec I) : ScalarFit k :=
  search k (Fintype.card I) B τ (O (readout k B g M v))

def bisectList (k : ℕ) (B τ : ℝ) (g : Vec I) (M : Vec I → ℕ → ℝ)
    (O : (ℕ → ℝ) → Box (Axes k) → Bool) : Finset (Vec I × Mat I) :=
  listing g B (τ / (20 * budget k (Fintype.card I)))
    (fun v => (bisectFit k B τ g M O v).node) (fun v => (bisectFit k B τ g M O v).weight)

theorem bisect_queries {M N : Vec I → ℕ → ℝ}
    (h : ∀ v ∈ directions g (1/B^65), ∀ j ≤ 4*k-2, M v j = N v j) :
    bisectList k B τ g M O = bisectList k B τ g N O := by
  have heq : readout k B g M = readout k B g N := by
    funext v j
    unfold readout
    split
    · rename_i hv
      exact h _ hv.1 _ hv.2
    · rfl
  unfold bisectList bisectFit
  rw [heq]

theorem bisect_on_order {C : ℝ} (hO : ∀ M, Valid (problem k (Fintype.card I) B τ M) (O M))
    (hB : 100 ≤ B) (hk : 1 ≤ k) (hd : (Fintype.card I : ℝ) ≤ B)
    (hd₀ : 1 ≤ Fintype.card I) (hC : 2 ≤ C) (hCk : C*k ≤ B)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hu : ∀ a, 0 ≤ u a) (hsum : ∑ a, u a ≤ 1)
    (he : ∀ a, u a ≤ Real.exp (-(nrm (m a)^2 / (2*B^20))))
    (hs : ∀ a, Sym (V a)) (hp : ∀ a, PSD (V a))
    (hcap : ∀ a x, bil (V a) x x ≤ nrm x ^ 2 * B^20)
    (hc : GMM.Transport.CutBound (2*k) (4*k-2) ((C*k)^(32*k)))
    (hg : ∀ i, |g i| ≤ 1) (ho : SameOrder m (moments m V) g B)
    (M : Vec I → ℕ → ℝ)
    (hm : ∀ v ∈ directions g (1/B^65), Accurate m V u B τ (M v) v) :
    Represents m V u B τ (bisectList k B τ g M O) := by
  have hk' : (k:ℝ) ≤ B :=
    (le_mul_of_one_le_left (Nat.cast_nonneg k) (by linarith : 1 ≤ C)).trans hCk
  have hv (v : Vec I) (hv : v ∈ directions g (1/B^65)) :
      nrm v ≤ 3 * Real.sqrt (Fintype.card I) :=
    query_norm (by linarith : 16 ≤ B) hg (mem_queried hv)
  have hm' (v : Vec I) (hv : v ∈ directions g (1/B^65)) :
      Accurate m V u B τ (readout k B g M v) v := by
    intro j hj
    rw [readout,ite_eq_left ⟨hv,hj⟩]
    exact hm v hv j hj
  have hf (v : Vec I) (h : v ∈ directions g (1/B^65)) :=
    finite_solver (hO (readout k B g M v)) hB hk hk' hd hτ hτ' hu hsum he hp hcap (hv v h) (hm' v h)
  have hJ : 0 < budget k (Fintype.card I) := by unfold budget; positivity
  have hc₀ : Fintype.card (Fin k) ≤ k := (Fintype.card_fin k).le
  have var_cap {d : ℕ} (hB : 100 ≤ B) (hd : (d:ℝ) ≤ B) :
      9 * (d : ℝ) * B^20 ≤ B^100 := by
    have h : 1 ≤ B := by linarith
    calc
      _ ≤ B * B * B^20 := by gcongr; linarith
      _ = B^22 := by ring
      _ ≤ _ := pow_le_pow_right₀ h (by norm_num)
  have budget_le {d : ℕ} (hB : 100 ≤ B) (hd : (d : ℝ) ≤ B) (hk : (k : ℝ) ≤ B) :
      (budget k d : ℝ) ≤ B^5 := by
    have h : 1 ≤ B := by linarith
    unfold budget
    push_cast
    calc
      _ ≤ B*B*B^2 := by gcongr; linarith
      _ = B^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ h (by norm_num)
  obtain ⟨E,hE,hE',hcells⟩ := cells_of_moments
    (z := fun v => (bisectFit k B τ g M O v).node) (w := fun v => (bisectFit k B τ g M O v).weight)
    (m := m) (V := V) (g := g) hB hd hτ hk hC hCk hJ (budget_le hB hd hk') hc₀ hc₀
    hu (fun v h => (hf v h).1.positive)
    (fun v h i => ⟨hp i v, (projected_var (hv v h) (hp i) (hcap i)).2.trans (var_cap hB hd)⟩)
    (fun v h i => ⟨((hf v h).1.variances i).1, ((hf v h).1.variances i).2.trans (var_cap hB hd)⟩)
    hc (fun v h => (hf v h).2)
  exact reconstruct hB hd hd₀ hg hτ hk hc₀ hJ le_rfl hu hsum hs hp ho (hE.trans_lt hE') hcells

variable [Nonempty I] (μ : Measure (Vec I)) [μ.IsAddHaarMeasure]

/-- The same statistical guarantee for the finite bisection procedure.
The only algorithmic hypothesis here is correctness of the Boolean
polynomial-feasibility decisions. -/
theorem oracle_randomized_list (hO : ∀ M, Valid (problem k (Fintype.card I) B τ M) (O M))
    (hB : 100 ≤ B) (hk : 1 ≤ k) (hd : (Fintype.card I : ℝ) ≤ B)
    (hCk : 2000000*(k : ℝ) ≤ B)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hu : ∀ a, 0 ≤ u a) (hsum : ∑ a, u a ≤ 1)
    (he : ∀ a, u a ≤ Real.exp (-(nrm (m a)^2 / (2*B^20))))
    (hs : ∀ a, Sym (V a)) (hp : ∀ a, PSD (V a))
    (hcap : ∀ a x, bil (V a) x x ≤ nrm x ^ 2 * B^20) :
    ∃ S : Set (Vec I), MeasurableSet S ∧ 1 - (B^12)⁻¹ ≤ (uniformCube μ).real S ∧
      ∀ g ∈ S, (directions g (1/B^65)).card ≤ 1 + 2*Fintype.card I + (Fintype.card I)^2 ∧
        (∀ v ∈ directions g (1/B^65), nrm v ≤ 3 * Real.sqrt (Fintype.card I)) ∧
        ∀ M : Vec I → ℕ → ℝ,
          (∀ v ∈ directions g (1/B^65), Accurate m V u B τ (M v) v) →
          (bisectList k B τ g M O).card ≤ 10*k*(Fintype.card I)^2 ∧
          Represents m V u B τ (bisectList k B τ g M O) := by
  have h₀ : 16 ≤ B := by linarith
  have hd₀ : 1 ≤ Fintype.card I := Fintype.card_pos
  have h₁ : (Fintype.card (Fin k) : ℝ) ≤ B := by
    rw [Fintype.card_fin]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨S,hS,hprob,horder⟩ := uniform_order μ m (moments m V)
    (fun a => KOf_sym _ (hs a)) h₀ hd h₁
  refine ⟨S,hS,hprob,?_⟩
  intro g hg
  obtain ⟨hbound,ho⟩ := horder g hg
  refine ⟨directions_card _ _,fun _ h => query_norm h₀ hbound (mem_queried h),?_⟩
  intro M hm
  exact ⟨listing_card hk (Fintype.card_fin k).le hd₀,bisect_on_order hO hB hk hd hd₀ (by norm_num : (2:ℝ) ≤ 2000000)
    hCk hτ hτ' hu hsum he hs hp hcap (GMM.Transport.cut_4k hk le_rfl) hbound ho M hm⟩

#print axioms GMM.Direction.oracle_randomized_list

end GMM.Direction
end
end PartOracleList

section PartFrame
noncomputable section
namespace GMM.Pilot
open Matrix Finset GMM.Fit
variable {d n : ℕ}

/-!
# Choosing coordinates by determinant growth

The first d scans maximize the current absolute response along one
dual coordinate at a time. Keep the dual row from the moment each
maximal pivot is installed. Their product with the final basis is
upper triangular with ones on the diagonal. Their product with every
sample matrix has entries in [-1,1]. Thus this initialization achieves
the same d! determinant ratio as the residual-norm initialization.
-/

def column (M : Mat d) (j : Fin d) : V d := fun i => M i j

def install (M : Mat d) (j : Fin d) (v : V d) := M.updateCol j v

@[simp] theorem installed (M : Mat d) (j : Fin d) (v : V d) :
    column (install M j v) j = v := by
  funext i
  simp [column, install, Matrix.updateCol_self]

theorem kept {i j : Fin d} (h : i ≠ j) (M : Mat d) (v : V d) :
    column (install M j v) i = column M i := by
  funext l
  exact Matrix.updateCol_ne h

theorem det_install {M : Mat d} (hm : M.det ≠ 0) (j : Fin d) (v : V d) :
    (install M j v).det = M.det * (M⁻¹ *ᵥ v) j := by
  unfold install
  rw [← Matrix.cramer_apply, ← Matrix.det_smul_inv_mulVec_eq_cramer M _
    (isUnit_iff_ne_zero.mpr hm)]
  rfl

theorem dual_column {M : Mat d} (hm : M.det ≠ 0) (i j : Fin d) :
    (M⁻¹ *ᵥ column M j) i = if i = j then 1 else 0 := by
  change (M⁻¹ * M) i j = _
  rw [Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hm), Matrix.one_apply]

theorem dual_install {M : Mat d} (hm : M.det ≠ 0) (j : Fin d) {v : V d}
    (hv : (M⁻¹ *ᵥ v) j ≠ 0) (w : V d) :
    ((install M j v)⁻¹ *ᵥ w) j = (M⁻¹ *ᵥ w) j / (M⁻¹ *ᵥ v) j := by
  have hd : (install M j v).det ≠ 0 := by
    rw [det_install hm]; exact mul_ne_zero hm hv
  have h := det_install hd j w
  have heq : install (install M j v) j w = install M j w := by
    ext a b
    by_cases hb : b = j
    · subst b
      simp [install, Matrix.updateCol_self]
    · simp only [install, Matrix.updateCol_ne hb]
  rw [heq, det_install hm, det_install hm, mul_assoc] at h
  have hu := mul_left_cancel₀ hm h
  rw [eq_div_iff hv, mul_comm]
  exact hu.symm

def Spans (z : Fin n → V d) : Prop :=
  ∀ M : Mat d, M.det ≠ 0 → ∀ j, ∃ i, (M⁻¹ *ᵥ z i) j ≠ 0

variable (z : Fin n → V d) (a : Fin n)

/-- The response maximum is over the finite retained sample. -/
def best (M : Mat d) (j : Fin d) : Fin n :=
  Classical.choose (univ.exists_max_image (fun i => |(M⁻¹ *ᵥ z i) j|)
    ⟨a, mem_univ _⟩)

theorem best_max (M : Mat d) (j : Fin d) (i : Fin n) :
    |(M⁻¹ *ᵥ z i) j| ≤ |(M⁻¹ *ᵥ z (best z a M j)) j| :=
  (Classical.choose_spec (univ.exists_max_image (fun i => |(M⁻¹ *ᵥ z i) j|)
    ⟨a, mem_univ _⟩)).2 i (mem_univ _)

theorem best_nonzero (hz : Spans z) {M : Mat d} (hm : M.det ≠ 0) (j : Fin d) :
    (M⁻¹ *ᵥ z (best z a M j)) j ≠ 0 := by
  obtain ⟨i,hi⟩ := hz M hm j
  exact abs_pos.mp ((abs_pos.mpr hi).trans_le (best_max z a M j i))

def grow : ℕ → Mat d
  | 0 => 1
  | m+1 =>
    let M := grow m
    if h : m < d then
      let j : Fin d := ⟨m,h⟩
      install M j (z (best z a M j))
    else M

theorem grow_succ (m : ℕ) (h : m < d) :
    grow z a (m+1) =
      install (grow z a m) ⟨m,h⟩ (z (best z a (grow z a m) ⟨m,h⟩)) := by
  rw [grow]
  simp only [dite_eq_left h]

theorem grow_det (hz : Spans z) (m : ℕ) (h : m ≤ d) :
    (grow z a m).det ≠ 0 := by
  induction m with
  | zero => simp [grow]
  | succ m ih =>
    have hn := ih (by omega)
    rw [grow_succ z a m h, det_install hn]
    exact mul_ne_zero hn (best_nonzero z a hz hn _)

theorem grow_fixed (i : Fin d) (l m : ℕ) (hi : i.val < l) (hl : l ≤ m) (hm : m ≤ d) :
    column (grow z a m) i = column (grow z a l) i := by
  induction m, hl using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    have hne : i ≠ (⟨m,hm⟩ : Fin d) := by
      intro he
      have := congrArg Fin.val he
      simp only at this
      omega
    rw [grow_succ z a m hm, kept hne, ih (by omega)]

def Valid (M : Mat d) : Prop := ∀ i, ∃ l, column M i = z l

theorem grow_valid : Valid z (grow z a d) := by
  intro i
  refine ⟨best z a (grow z a i.val) i, ?_⟩
  rw [grow_fixed z a i (i.val+1) d (by omega) i.isLt le_rfl, grow_succ z a i.val i.isLt]
  exact installed _ _ _

def frozen : Mat d := Matrix.of fun i j => (grow z a (i.val+1))⁻¹ i j

theorem frozen_apply (i j : Fin d) :
    (frozen z a * grow z a d) i j =
      ((grow z a (i.val+1))⁻¹ *ᵥ column (grow z a d) j) i := rfl

theorem frozen_tri (hz : Spans z) (i j : Fin d) (hji : j ≤ i) :
    (frozen z a * grow z a d) i j = if i = j then 1 else 0 := by
  rw [frozen_apply, grow_fixed z a j (i.val+1) d (by omega) i.isLt le_rfl,
    dual_column (grow_det z a hz _ i.isLt)]

theorem frozen_bound (hz : Spans z) (i : Fin d) (k : Fin n) :
    |(frozen z a *ᵥ z k) i| ≤ 1 := by
  have hm := grow_det z a hz i.val i.isLt.le
  have hv := best_nonzero z a hz hm i
  change |((grow z a (i.val+1))⁻¹ *ᵥ z k) i| ≤ 1
  rw [grow_succ z a i.val i.isLt, dual_install hm i hv, abs_div,
    div_le_iff₀ (abs_pos.mpr hv), one_mul]
  exact best_max z a _ _ k

theorem frozen_det (hz : Spans z) :
    (frozen z a).det * (grow z a d).det = 1 := by
  have hu : (frozen z a * grow z a d).IsUpperTriangular := by
    intro i j hij
    have hl : j < i := hij
    rw [frozen_tri z a hz i j hl.le, ite_eq_right hl.ne']
  rw [← Matrix.det_mul, Matrix.det_of_isUpperTriangular hu]
  exact prod_eq_one (fun i _ => by rw [frozen_tri z a hz i i le_rfl, ite_eq_left rfl])

theorem det_ratio (hz : Spans z) {M : Mat d} (hm : Valid z M) :
    |M.det| ≤ d.factorial * |(grow z a d).det| := by
  have hb : ∀ i j, |(frozen z a * M) i j| ≤ 1 := by
    intro i j
    change |(frozen z a *ᵥ column M j) i| ≤ 1
    obtain ⟨l,hl⟩ := hm j
    rw [hl]
    exact frozen_bound z a hz i l
  have hd : |(frozen z a * M).det| ≤ d.factorial := by
    simpa [nsmul_eq_mul, AbsoluteValue.abs_apply] using
      (Matrix.det_le (A := frozen z a * M) (abv := AbsoluteValue.abs) (x := 1) hb)
  calc
    _ = |(frozen z a * M).det| * |(grow z a d).det| := by
      rw [← abs_mul, Matrix.det_mul, mul_right_comm, frozen_det z a hz, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (abs_nonneg _)

def failures (M : Mat d) : Finset (Fin d × Fin n) :=
  univ.filter (fun p => 2 < |(M⁻¹ *ᵥ z p.2) p.1|)

def improve : ℕ → Mat d → Mat d
  | 0, M => M
  | fuel+1, M =>
    if h : (failures z M).Nonempty then
      let p := Classical.choose h
      improve fuel (install M p.1 (z p.2))
    else M

theorem install_valid {M : Mat d} (hv : Valid z M) (p : Fin d × Fin n) :
    Valid z (install M p.1 (z p.2)) := by
  intro i
  by_cases hi : i = p.1
  · subst i
    exact ⟨p.2, installed _ _ _⟩
  · rw [kept hi]
    exact hv i

theorem improve_correct (hz : Spans z) {fuel : ℕ} {M : Mat d}
    (hv : Valid z M) (hm : M.det ≠ 0)
    (hcap : d.factorial * |(grow z a d).det| < (2:ℝ)^fuel * |M.det|) :
    Valid z (improve z fuel M) ∧ (improve z fuel M).det ≠ 0 ∧
      ∀ t i, |((improve z fuel M)⁻¹ *ᵥ z t) i| ≤ 2 := by
  induction fuel generalizing M with
  | zero =>
    rw [pow_zero, one_mul] at hcap
    exact False.elim ((not_lt.mpr (det_ratio z a hz hv)) hcap)
  | succ fuel ih =>
    rw [improve]
    split
    next h =>
      let p := Classical.choose h
      have hh : 2 < |(M⁻¹ *ᵥ z p.2) p.1| :=
        (mem_filter.mp (Classical.choose_spec h)).2
      have hg : 2 * |M.det| < |(install M p.1 (z p.2)).det| := by
        rw [det_install hm, abs_mul, mul_comm 2]
        exact mul_lt_mul_of_pos_left hh (abs_pos.mpr hm)
      refine ih (install_valid z hv p) ?_ ?_
      · exact abs_pos.mp ((by positivity : (0:ℝ) ≤ 2 * |M.det|).trans_lt hg)
      · rw [pow_succ, mul_assoc] at hcap
        exact hcap.trans (mul_lt_mul_of_pos_left hg (by positivity))
    next h =>
      refine ⟨hv, hm, ?_⟩
      intro t i
      by_contra! hbad
      exact h ⟨(i,t),mem_filter.mpr ⟨mem_univ _,hbad⟩⟩

def budget (d : ℕ) : ℕ := Nat.log 2 d + 1

theorem budget_gt (d : ℕ) : d < 2 ^ budget d :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) d

def chooseBasis : Mat d := improve z (budget d * d) (grow z a d)

theorem basis_spec (hz : Spans z) (hd : 0 < d) :
    Valid z (chooseBasis z a) ∧ (chooseBasis z a).det ≠ 0 ∧
      ∀ t i, |((chooseBasis z a)⁻¹ *ᵥ z t) i| ≤ 2 := by
  have hm := grow_det z a hz d le_rfl
  refine improve_correct z a hz (grow_valid z a) hm ?_
  apply mul_lt_mul_of_pos_right _ (abs_pos.mpr hm)
  have hfac : (d.factorial : ℝ) ≤ (d:ℝ)^d := by exact_mod_cast Nat.factorial_le_pow d
  rw [pow_mul]
  exact hfac.trans_lt (pow_lt_pow_left₀ (by exact_mod_cast budget_gt d) (by positivity) hd.ne')

/-- The d initialization scans and all bounded rescans use at most
2 d² scans. If a scan of n samples costs at most b n operations, the
full search costs at most 2 d² b n, including on an unsuccessful call. -/
theorem scan_budget (d n b : ℕ) (hd : 0 < d) :
    (d + budget d * d) * (b*n) ≤ 2 * d^2 * b * n := by
  have hh : budget d ≤ d := Nat.log_lt_self _ hd.ne'
  have hd' : d ≤ d*d := by simpa using Nat.mul_le_mul_right d hd
  have hs : d + budget d*d ≤ 2*d^2 := by
    rw [sq]
    have h := Nat.mul_le_mul_right d hh
    omega
  rw [Nat.mul_assoc (2*d^2) b n]
  exact Nat.mul_le_mul_right _ hs

/-- The affine span condition guarantees that each initial scan
has a strictly positive pivot, even with repeated retained points. -/
theorem centered_spans (x : Fin n → V d) (a : Fin n)
    (h : affineSpan ℝ (Set.range x) = ⊤) : Spans (fun i => x i - x a) := by
  have hS : vectorSpan ℝ (Set.range x) = ⊤ := by
    rw [← direction_affineSpan, h, AffineSubspace.direction_top]
  rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_range_self a)] at hS
  intro M hm j
  by_contra! hzero
  have mem : column M j ∈ Submodule.span ℝ
      ((fun y => y -ᵥ x a) '' Set.range x) := by
    rw [hS]
    trivial
  have vanish : (M⁻¹ *ᵥ column M j) j = 0 := by
    refine Submodule.span_induction (p := fun y _ => (M⁻¹ *ᵥ y) j = 0) ?_ ?_ ?_ ?_ mem
    · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      exact hzero i
    · simp
    · intro u v _ _ hu hv
      rw [Matrix.mulVec_add, Pi.add_apply, hu, hv, add_zero]
    · intro c u _ hu
      rw [Matrix.mulVec_smul, Pi.smul_apply, hu, smul_zero]
  rw [dual_column hm, ite_eq_left rfl] at vanish
  exact one_ne_zero vanish

def transform (M : Mat d) (b v : V d) := M⁻¹ *ᵥ (v - b)

theorem invertible {M : Mat d} (hm : M.det ≠ 0) (b : V d) :
    Function.Bijective (transform M b) := by
  let f := fun w => M *ᵥ w + b
  have hl : Function.LeftInverse f (transform M b) := by
    intro v
    change M *ᵥ (M⁻¹ *ᵥ (v-b)) + b = v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hm),
      Matrix.one_mulVec, sub_add_cancel]
  have hr : Function.RightInverse f (transform M b) := by
    intro w
    change M⁻¹ *ᵥ (M *ᵥ w + b - b) = w
    rw [add_sub_cancel_right, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M
      (isUnit_iff_ne_zero.mpr hm), Matrix.one_mulVec]
  exact ⟨hl.injective,hr.surjective⟩

/-- Pilot coordinates. The input is the retained sample, with an
arbitrary retained anchor. The matrix is the actual result of d
maximizing pivots and d (⌊log₂ d⌋ + 1) bounded-rescan steps. -/
theorem frame (x : Fin n → V d) (a : Fin n) (hd : 0 < d)
    (hs : affineSpan ℝ (Set.range x) = ⊤) :
    let M := chooseBasis (fun i => x i - x a) a
    let T := transform M (x a)
    M.det ≠ 0 ∧ Function.Bijective T ∧
    (∀ i j, |T (x i) j| ≤ 2) ∧ T (x a) = 0 ∧
    ∀ j : Fin d, ∃ i, T (x i) = Pi.single j 1 := by
  let z := fun i => x i - x a
  let M := chooseBasis z a
  obtain ⟨hv,hm,hb⟩ := basis_spec z a (centered_spans x a hs) hd
  refine ⟨hm,invertible hm _,hb,?_,?_⟩
  · simp [transform]
  · intro j
    obtain ⟨i,hi⟩ := hv j
    refine ⟨i,?_⟩
    change M⁻¹ *ᵥ z i = Pi.single j 1
    rw [← hi]
    funext l
    rw [dual_column hm]
    by_cases h : l = j
    · subst l; simp
    · simp [h]

end GMM.Pilot
end

#print axioms GMM.Pilot.frame

noncomputable section
namespace GMM.Pilot
open MeasureTheory Matrix GMM.Fit Finset
open scoped BigOperators
variable {p N d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def energy (a : V p) := ∑ i, (a i)^2

def form (a : V p) (M : Mat p) := ∑ i, ∑ j, a i * M i j * a j

theorem quadratic_bound {M U : Mat p} (a : V p) (hp : 0 < p)
    (hb : ∀ i j, |M i j - U i j| ≤ 1 / (4 * (p : ℝ))) :
    form a U ≤ form a M + energy a / 4 := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hterm (i j : Fin p) :
      a i * U i j * a j ≤ a i * M i j * a j +
        (a i ^ 2 + a j ^ 2) / (8 * (p : ℝ)) := by
    rw [← sub_le_iff_le_add']
    calc
      _ = (a i * a j) * (U i j - M i j) := by ring
      _ ≤ |a i * a j| * |U i j - M i j| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ (a i ^ 2 + a j ^ 2) / 2 * (1 / (4 * p)) := by
        apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
        · rw [abs_le]
          constructor <;> nlinarith [sq_nonneg (a i + a j), sq_nonneg (a i - a j)]
        · rw [abs_sub_comm]
          exact hb i j
      _ = _ := by ring
  have hsum := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => hterm i j
  refine hsum.trans_eq ?_
  simp only [sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, form, energy]
  field_simp
  ring

def gram (μ : Measure Ω) (u : Ω → V p) : Mat p :=
  Matrix.of fun i j => ∫ t, u t i * u t j ∂μ

def sampleGram (u : Fin N → V p) : Mat p :=
  Matrix.of fun i j => (∑ t, u t i * u t j)/(N:ℝ)

theorem square_dot (a v : V p) :
    (a ⬝ᵥ v)^2 = ∑ i, ∑ j, a i * (v i * v j) * a j := by
  simp only [dotProduct, sq, sum_mul, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem gram_action (μ : Measure Ω) (u : Ω → V p)
    (hi : ∀ i j, Integrable (fun t => u t i * u t j) μ) (a : V p) :
    (∫ t, (a ⬝ᵥ u t)^2 ∂μ) = form a (gram μ u) := by
  have hi' (i j) : Integrable (fun t => a i * (u t i * u t j) * a j) μ :=
    ((hi i j).const_mul _).mul_const _
  simp only [square_dot]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi' i j)]
  unfold form
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi' i j)]
  simp only [integral_mul_const, integral_const_mul, gram, Matrix.of_apply]

theorem sample_action (u : Fin N → V p) (a : V p) :
    (∑ t, (a ⬝ᵥ u t)^2) / (N:ℝ) = form a (sampleGram u) := by
  simp only [square_dot, sampleGram, form, Matrix.of_apply]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_div]
  simp only [← mul_div_assoc, div_mul_eq_mul_div, mul_sum, sum_mul]

theorem fourth_tail (μ : Measure Ω) (f b u : Ω → ℝ) {s : ℝ}
    (hs : 0 ≤ s) (h2 : Integrable (fun x => f x ^ 2) μ)
    (h4 : Integrable (fun x => f x ^ 4) μ)
    (hb : Integrable b μ) (hu : Integrable (fun x => u x ^ 2) μ)
    (hm : (∫ x, f x^2 ∂μ) = s) (hm4 : (∫ x, f x^4 ∂μ) ≤ 3*s^2)
    (ht : (∫ x, b x ∂μ) ≤ 1/48)
    (hc : ∀ x, (b x = 0 ∧ u x = f x) ∨ (b x = 1 ∧ u x = 0)) :
    3*s/4 ≤ ∫ x, u x^2 ∂μ := by
  by_cases hz : s = 0
  · rw [hz, mul_zero, zero_div]
    exact integral_nonneg (fun x => sq_nonneg _)
  have hp : 0 < s := lt_of_le_of_ne hs (Ne.symm hz)
  have h : (∫ x, (24*s) * (f x^2 - u x^2) ∂μ) ≤
      ∫ x, f x^4 + (144*s^2)*b x ∂μ := by
    refine integral_mono ((h2.sub hu).const_mul _) (h4.add (hb.const_mul _)) ?_
    intro x
    change 24*s*(f x ^ 2 - u x ^ 2) ≤ f x ^ 4 + 144*s^2*b x
    rcases hc x with ⟨hb',hu'⟩ | ⟨hb',hu'⟩
    · rw [hb',hu', sub_self, mul_zero, mul_zero, add_zero]
      positivity
    · rw [hb',hu']
      nlinarith only [sq_nonneg (f x ^ 2 - 12*s)]
  rw [integral_const_mul, integral_sub h2 hu, hm, integral_add h4 (hb.const_mul _),
    integral_const_mul] at h
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [h, hm4, mul_le_mul_of_nonneg_left ht (sq_nonneg s)]

/-- Comparing every affine functional on one pilot block. The proof uses
only scalar second and fourth moments and entrywise covariance deviation. -/
theorem uniform_transfer (μ : Measure Ω) (u v : Ω → V p) (b : Ω → ℝ)
    (x : Fin N → Ω) (hp : 0 < p)
    (hi : ∀ i j, Integrable (fun t => u t i * u t j) μ)
    (h2 : ∀ a, Integrable (fun t => (a ⬝ᵥ v t)^2) μ)
    (h4 : ∀ a, Integrable (fun t => (a ⬝ᵥ v t)^4) μ)
    (hm2 : ∀ a, (∫ t, (a ⬝ᵥ v t)^2 ∂μ) = energy a)
    (hm4 : ∀ a, (∫ t, (a ⬝ᵥ v t)^4 ∂μ) ≤ 3*(energy a)^2)
    (hb : Integrable b μ) (ht : (∫ t, b t ∂μ) ≤ 1/48)
    (hc : ∀ t, (b t = 0 ∧ u t = v t) ∨ (b t = 1 ∧ u t = 0))
    (hG : ∀ i j, |sampleGram (fun l => u (x l)) i j - gram μ u i j| ≤
      1 / (4 * (p : ℝ))) (a : V p) :
    energy a ≤ 2 * ((∑ l, (a ⬝ᵥ u (x l))^2) / (N:ℝ)) := by
  have hu : Integrable (fun t => (a ⬝ᵥ u t)^2) μ := by
    simp only [square_dot]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hi i j).const_mul _).mul_const _
  have h := fourth_tail μ (fun t => a ⬝ᵥ v t) b (fun t => a ⬝ᵥ u t)
    (show 0 ≤ energy a from sum_nonneg fun _ _ => sq_nonneg _)
    (h2 a) (h4 a) hb hu (hm2 a) (hm4 a) ht (by
      intro t
      rcases hc t with ⟨hb',hu'⟩ | ⟨hb',hu'⟩
      · exact Or.inl ⟨hb', by rw [hu']⟩
      · exact Or.inr ⟨hb', by rw [hu', dotProduct_zero]⟩)
  rw [gram_action μ u hi a] at h
  have hq := quadratic_bound a hp hG
  have he := sample_action (fun l => u (x l)) a
  rw [← he] at hq
  exact le_of_sub_nonneg (by linarith)

end GMM.Pilot
end
#print axioms GMM.Pilot.uniform_transfer

noncomputable section
namespace GMM.Pilot
open MeasureTheory Matrix GMM.Fit Finset

variable {N d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def augmented (z : V d) : V (d+1) := Fin.cons (1:ℝ) z

def location (m : V d) (L : Mat d) (z : V d) := m + L *ᵥ z

def affineRow (M L : Mat d) (b m : V d) (j : Fin d) : V (d+1) :=
  Fin.cons ((M⁻¹ *ᵥ (m-b)) j) ((M⁻¹ * L) j)

theorem affineRow_apply (M L : Mat d) (b m : V d) (j : Fin d) (z : V d) :
    affineRow M L b m j ⬝ᵥ augmented z =
      transform M b (location m L z) j := by
  unfold transform location
  rw [show m + L *ᵥ z - b = (m-b) + L *ᵥ z by abel, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Pi.add_apply]
  change (∑ i, affineRow M L b m j i * augmented z i) = _
  rw [Fin.sum_univ_succ]
  simp only [augmented,affineRow,Fin.cons_zero,Fin.cons_succ,mul_one]
  rfl

theorem energy_pos {p : ℕ} (a : V p) (ha : a ≠ 0) : 0 < energy a := by
  have he : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  obtain ⟨i,hi⟩ := he
  refine (sq_pos_of_ne_zero hi).trans_le ?_
  exact single_le_sum (fun j _ => sq_nonneg (a j)) (mem_univ i)

theorem affineRow_ne_zero {M L : Mat d} (hm : M.det ≠ 0) (hl : L.det ≠ 0)
    (b m : V d) (j : Fin d) : affineRow M L b m j ≠ 0 := by
  let z := L⁻¹ *ᵥ (column M j + b - m)
  have hz : location m L z = column M j + b := by
    unfold z location
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L (isUnit_iff_ne_zero.mpr hl),
      Matrix.one_mulVec]
    abel
  have h := affineRow_apply M L b m j z
  intro hzero
  rw [hzero, zero_dotProduct, hz, transform, add_sub_cancel_right, dual_column hm,
    ite_eq_left rfl] at h
  exact zero_ne_one h

theorem affine_span_of_matrix {x : Fin n → V d} (a : Fin n)
    {M : Mat d} (hm : M.det ≠ 0) (hv : Valid (fun i => x i - x a) M) :
    affineSpan ℝ (Set.range x) = ⊤ := by
  apply (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty
    ℝ (V d) (V d) (show (Set.range x).Nonempty from ⟨x a,Set.mem_range_self a⟩)).mpr
  rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_range_self a)]
  apply top_unique
  intro y _
  have he : M *ᵥ (M⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hm),
      Matrix.one_mulVec]
  have hs : y = ∑ i, ((M⁻¹ *ᵥ y) i) • column M i := by
    refine he.symm.trans ?_
    funext j
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, column]
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  obtain ⟨l,hl⟩ := hv i
  exact ⟨x l, Set.mem_range_self l, hl.symm⟩

/-- Every rank and expectation assertion follows on the one covariance
event. Here u is augmented latent data, masked by zero outside the
central set. x is the entire retained list, across all components. -/
theorem pilot_geometry (μ : Measure Ω) (z : Ω → V d) (u : Fin N → V (d+1))
    (x : Fin n → V d) (a : Fin n) (m : V d) (L : Mat d)
    (hd : 0 < d) (hl : L.det ≠ 0)
    (hc : ∀ t, u t = 0 ∨ ∃ y, u t = augmented y ∧ ∃ i, x i = location m L y)
    (hi : ∀ c, Integrable (fun t => (c ⬝ᵥ augmented (z t))^2) μ)
    (hm : ∀ c, (∫ t, (c ⬝ᵥ augmented (z t))^2 ∂μ) = energy c)
    (hG : ∀ c, energy c ≤ 2 * ((∑ t, (c ⬝ᵥ u t)^2)/(N:ℝ))) :
    affineSpan ℝ (Set.range x) = ⊤ ∧
      (∀ B : Mat d, ∀ b : V d, (∀ i j, |transform B b (x i) j| ≤ 2) →
        (∫ t, ∑ j, (transform B b (location m L (z t)) j)^2 ∂μ) ≤ 8*d) := by
  have hs : Spans (fun i => x i - x a) := by
    intro M hdM j
    by_contra! h
    let c := affineRow M L (x a) m j
    have he : ∀ t, c ⬝ᵥ u t = 0 := by
      intro t
      rcases hc t with h₀ | ⟨y,hy,i,hx⟩
      · rw [h₀,dotProduct_zero]
      · rw [hy,show c = affineRow M L (x a) m j from rfl,affineRow_apply, ← hx]
        exact h i
    have h' := hG c
    simp only [he, zero_pow (by decide : 2 ≠ 0), sum_const_zero, zero_div, mul_zero] at h'
    exact (not_lt.mpr h') (energy_pos c (affineRow_ne_zero hdM hl _ _ _))
  obtain ⟨hv,hdet,_⟩ := basis_spec (fun i => x i - x a) a hs hd
  refine ⟨affine_span_of_matrix a hdet hv, ?_⟩
  intro B b hb
  let c := affineRow B L b m
  have hcoord (j : Fin d) :
      (fun t => (transform B b (location m L (z t)) j)^2) =
      fun t => (c j ⬝ᵥ augmented (z t))^2 := by
    funext t
    rw [← affineRow_apply]
  rw [integral_finsetSum _ (fun j _ => (hcoord j).symm ▸ hi (c j))]
  calc
    _ ≤ ∑ _ : Fin d, (8:ℝ) := by
      refine sum_le_sum (fun j _ => ?_)
      rw [hcoord j, hm]
      apply (hG (c j)).trans
      have hterm (t : Fin N) : (c j ⬝ᵥ u t)^2 ≤ 4 := by
        rcases hc t with h₀ | ⟨y,hy,i,hx⟩
        · rw [h₀, dotProduct_zero]; norm_num
        · rw [hy, show c j = affineRow B L b m j from rfl,affineRow_apply,← hx]
          nlinarith only [sq_abs (transform B b (x i) j), hb i j,
            abs_nonneg (transform B b (x i) j)]
      have hsum : (∑ t, (c j ⬝ᵥ u t)^2) ≤ (N:ℝ)*4 := by
        simpa using sum_le_sum (s := univ) (fun t _ => hterm t)
      by_cases hn : N = 0
      · simp [hn]
      have hp : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hq : (∑ t, (c j ⬝ᵥ u t)^2)/(N:ℝ) ≤ 4 :=
        (div_le_iff₀ hp).mpr (hsum.trans_eq (mul_comm _ _))
      linarith only [hq]
    _ = _ := by simp [mul_comm]

end GMM.Pilot
end

#print axioms GMM.Pilot.pilot_geometry

noncomputable section
namespace GMM.Pilot
open MeasureTheory Finset TreeCost

variable {N d k : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  [NormedAddCommGroup E] {B w : ℝ}

omit [NormedAddCommGroup E] in
/-- For any mixture and any retained region, the probability that one
pilot point comes from a small body is at most the volume cutoff. The
law input is domination by the label weight times volume. -/
theorem small_body (μ : Measure Ω) [IsProbabilityMeasure μ]
    (vol : Measure E) (label : Ω → Fin k) (Z : Ω → E) (K : Fin k → Set E)
    (wt : Fin k → ℝ) (hw : ∀ i, 0 ≤ wt i) (hw1 : ∑ i, wt i = 1)
    (hdom : ∀ i, μ.real {ω | label ω = i ∧ Z ω ∈ K i} ≤ wt i * vol.real (K i))
    {v : ℝ} (hv : 0 ≤ v) :
    μ.real {ω | Z ω ∈ K (label ω) ∧ vol.real (K (label ω)) < v} ≤ v := by
  let bad := fun i => {ω | label ω = i ∧ Z ω ∈ K i ∧ vol.real (K i) < v}
  have hb (i : Fin k) : μ.real (bad i) ≤ wt i * v := by
    by_cases hi : vol.real (K i) < v
    · have h : bad i ⊆ {ω | label ω = i ∧ Z ω ∈ K i} := fun _ h => ⟨h.1,h.2.1⟩
      exact (measureReal_mono h).trans ((hdom i).trans
        (mul_le_mul_of_nonneg_left hi.le (hw i)))
    · have he : bad i = ∅ := Set.eq_empty_of_forall_notMem fun _ h => hi h.2.2
      rw [he,measureReal_empty]
      exact mul_nonneg (hw i) hv
  have hu : {ω | Z ω ∈ K (label ω) ∧ vol.real (K (label ω)) < v} ⊆ ⋃ i ∈ univ, bad i := by
    intro ω hω
    exact Set.mem_iUnion.mpr ⟨label ω,Set.mem_iUnion.mpr ⟨mem_univ _,rfl,hω⟩⟩
  refine (measureReal_mono hu (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((sum_le_sum (fun i _ => hb i)).trans_eq ?_))
  rw [← sum_mul, hw1, one_mul]

/-- The pilot volume guarantee, for any dependence among positions. -/
theorem retained_bodies (μ : Measure Ω) [IsProbabilityMeasure μ]
    (vol : Measure E) (label : Fin N → Ω → Fin k) (Z : Fin N → Ω → E)
    (K : Fin k → Set E) (keep : Fin N → Ω → Prop)
    (wt : Fin k → ℝ) (hw : ∀ i, 0 ≤ wt i) (hw1 : ∑ i, wt i = 1)
    (hdom : ∀ l i, μ.real {ω | label l ω = i ∧ Z l ω ∈ K i} ≤ wt i * vol.real (K i))
    {v r p : ℝ} (hv : 0 ≤ v) (ht : ∀ l, μ.real {ω | r < ‖Z l ω‖} ≤ p)
    (hc : ∀ l ω, keep l ω → ‖Z l ω‖ ≤ r → Z l ω ∈ K (label l ω)) :
    ∃ F : Set Ω, μ.real F ≤ N * (p+v) ∧
      ∀ ω ∉ F, ∀ l, keep l ω → Z l ω ∈ K (label l ω) ∧ v ≤ vol.real (K (label l ω)) := by
  let bad := fun l => {ω | r < ‖Z l ω‖} ∪
      {ω | Z l ω ∈ K (label l ω) ∧ vol.real (K (label l ω)) < v}
  have he (l : Fin N) : μ.real (bad l) ≤ p + v :=
    (measureReal_union_le _ _).trans (add_le_add (ht l)
      (small_body μ vol (label l) (Z l) K wt hw hw1 (hdom l) hv))
  refine ⟨⋃ l ∈ univ, bad l, ?_, ?_⟩
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s := univ) (fun l _ => he l)
  · intro ω hω l hkeep
    have hnot : ω ∉ bad l := fun h => hω (Set.mem_iUnion.mpr
      ⟨l,Set.mem_iUnion.mpr ⟨mem_univ _,h⟩⟩)
    have hm := hc l ω hkeep (le_of_not_gt (fun h => hnot (Or.inl h)))
    exact ⟨hm,le_of_not_gt (fun h => hnot (Or.inr ⟨hm,h⟩))⟩

theorem volume_failure (hB : 1 ≤ B) (hw : 0 < w) (hu : w ≤ 1)
    {p : ℝ} (hp : p ≤ w^5/B^40) :
    (pilots B w : ℝ) * (p + w^5/B^40) ≤ 6 * w^3/B^14 := by
  have hb : 0 < B := by linarith
  have hf : factor B w ≤ B/w := by
    unfold factor
    linarith [Real.log_le_sub_one_of_pos (show 0 < B/w by positivity)]
  calc
    _ ≤ (pilots B w:ℝ) * (2 * (w^5/B^40)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ ≤ (3 * (B^12 / w) * (B/w)) * (2 * (w^5/B^40)) :=
      mul_le_mul_of_nonneg_right ((pilots_le hB hw hu).trans
        (mul_le_mul_of_nonneg_left hf (by positivity))) (by positivity)
    _ = 6 * w^3/B^27 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hB (by decide))

theorem gauss_tail_arithmetic (hB : 20001 ≤ B) (hw : 0 < w) (hu : w ≤ 1)
    (hd : (d:ℝ) ≤ B) :
    (2:ℝ)^d * Real.exp (-((B^3/w)^2)/4) ≤ w^5 / B^40 := by
  have hb : 0 < B := by linarith
  have hwb : 1 ≤ B/w := (le_div_iff₀ hw).mpr (by linarith)
  have hbig : 20001 ≤ B/w := by
    rw [le_div_iff₀ hw]
    linarith
  have h2 : (B/w)^2 ≤ (B^3/w)^2 := by
    have hbb : B ≤ B^3 := by
      simpa using pow_le_pow_right₀ (by linarith : 1 ≤ B) (by decide : 1 ≤ 3)
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hbb hw.le) _
  have hlog : Real.log (1/w) ≤ B/w :=
    (Real.log_le_sub_one_of_pos (by positivity : 0 < 1/w)).trans
      ((sub_le_self _ zero_le_one).trans (div_le_div_of_nonneg_right (by linarith) hw.le))
  have hb' : B ≤ B/w := (le_div_iff₀ hw).mpr (mul_le_of_le_one_right hb.le hu)
  have hh : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_pow, Real.log_exp, Real.log_div (by positivity)
    (by positivity), Real.log_pow, Real.log_pow]
  rw [one_div,Real.log_inv] at hlog
  push_cast
  linarith only [h2,hlog,hb',hd,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) d),
    Real.log_le_sub_one_of_pos hb,
    mul_le_mul_of_nonneg_right hbig (show 0 ≤ B/w by positivity), hwb]

end GMM.Pilot
end
#print axioms GMM.Pilot.retained_bodies
#print axioms GMM.Pilot.gauss_tail_arithmetic

noncomputable section
namespace GMM.Pilot
open MeasureTheory Finset TreeCost
variable {d N : ℕ} {B w : ℝ}

theorem samples_lower (hB : 0 < B) (hw : 0 < w) (hu : w ≤ 1) :
    B^12 * (1 + Real.log (1/w)) ≤ (pilots B w : ℝ) * w := by
  rw [← div_le_iff₀ hw]
  apply le_trans _ (Nat.le_ceil _)
  have hp : 0 ≤ Real.log (1/w) := Real.log_nonneg ((le_div_iff₀ hw).mpr (by linarith))
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : Real.log (1/w) ≤ Real.logb 2 (1/w) := by
    change Real.log (1/w) ≤ Real.log (1/w) / Real.log 2
    exact (le_div_iff₀ ha).mpr (mul_le_of_le_one_right hp hb)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (he.trans (Nat.le_ceil _))) (by positivity)) hw.le

theorem pilot_exp (hB : 20001 ≤ B) (hw : 0 < w) (hu : w ≤ 1)
    (hd : (d:ℝ) ≤ B) :
    Real.exp (-((pilots B w:ℝ)*w/(256*((d:ℝ)+1)^2*B^8))) ≤ w^3/B^18 := by
  have hpos : 0 < B := by linarith
  have hscale : 0 ≤ Real.log (1/w) :=
    Real.log_nonneg ((le_div_iff₀ hw).mpr (by linarith))
  have hbound : 256*((d:ℝ)+1)^2*B^8 ≤ 1024*B^10 := by
    calc
      _ ≤ 256*(2*B)^2*B^8 := by
        have : (d:ℝ) + 1 ≤ 2*B := by linarith
        gcongr
      _ = _ := by ring
  have hm : 18 * Real.log B + 3 * Real.log (1/w) ≤
      (pilots B w:ℝ)*w/(256*((d:ℝ)+1)^2*B^8) := by
    calc
      _ ≤ B^2/1024 * (1 + Real.log (1/w)) := by
        have a : 18 * Real.log B ≤ B^2/1024 := by
          nlinarith only [hB,Real.log_le_sub_one_of_pos hpos]
        have b : 3 ≤ B^2/1024 := by nlinarith only [hB]
        rw [mul_add,mul_one]
        exact add_le_add a (mul_le_mul_of_nonneg_right b hscale)
      _ = B^12*(1+Real.log (1/w))/(1024*B^10) := by field_simp
      _ ≤ _ := (div_le_div_of_nonneg_right (samples_lower hpos hw hu) (by positivity :
          0 ≤ 1024*B^10)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hbound)
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,
    Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  rw [one_div,Real.log_inv] at hm
  push_cast
  linarith

end GMM.Pilot
end
#print axioms GMM.Pilot.pilot_exp

noncomputable section
namespace GMM.Pilot
open MeasureTheory ProbabilityTheory Finset
variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem count_laplace {w : ℝ} (hw : 0 ≤ w) (X : Ω → ℝ)
    (hx : ∀ ω, X ω = 0 ∨ X ω = 1) (hi : Integrable X μ) (hm : w ≤ ∫ ω, X ω ∂μ) :
    (∫ ω, Real.exp (-X ω) ∂μ) ≤ Real.exp (-5*w/8) := by
  have he : (fun ω => Real.exp (-X ω)) = fun ω => 1 + (Real.exp (-1)-1) * X ω := by
    funext ω
    rcases hx ω with h|h <;> simp [h]
  have hsmall : Real.exp (-1) ≤ 3/8 := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.exp_one_gt_d9]
  rw [he, integral_add (integrable_const _) (hi.const_mul _), integral_const,
    integral_const_mul, probReal_univ, one_smul]
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith only [hm, mul_le_mul_of_nonneg_right hsmall (hw.trans hm)]


/-- Multiplicative lower Chernoff bound for the count of one heavy label. -/
theorem label_failure (X : Fin N → Ω → ℝ) (hI : iIndepFun X μ)
    (hi : ∀ i, Integrable (X i) μ) (hx : ∀ i t, X i t = 0 ∨ X i t = 1)
    {w : ℝ} (hw : 0 ≤ w) (hm : ∀ i, w ≤ ∫ t, X i t ∂μ) :
    μ.real {t | ∑ i, X i t ≤ (N:ℝ)*w/2} ≤ Real.exp (-((N:ℝ)*w)/8) := by
  let Y := fun t => Real.exp (-(∑ i, X i t))
  have hY : Integrable Y μ := by
    have hs : Integrable (fun t => ∑ i, X i t) μ := integrable_finsetSum _ (fun i _ => hi i)
    have hmeas : AEStronglyMeasurable Y μ :=
      (Real.measurable_exp.comp_aemeasurable hs.neg.aemeasurable).aestronglyMeasurable
    apply Integrable.of_bound hmeas 1
    exact Filter.Eventually.of_forall (fun t => by
        simp only [Y, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_one_iff.mpr
        apply neg_nonpos.mpr
        refine sum_nonneg fun i _ => ?_
        rcases hx i t with h|h <;> simp [h])
  have he : (∫ t, Y t ∂μ) ≤ Real.exp (↑N * (-5*w/8)) := by
    have hp : Y = fun t => ∏ i, Real.exp (-X i t) := by
      funext t
      rw [← Real.exp_sum, sum_neg_distrib]
    have h := hI.integral_fun_prod_comp (𝕜 := ℝ)
      (f := fun _ x => Real.exp (-x)) (fun i => (hi i).aemeasurable)
      (fun _ => (Real.measurable_exp.comp measurable_neg).aestronglyMeasurable)
    rw [hp,Real.exp_nat_mul]
    refine h.trans_le ?_
    have hle : (∏ i, ∫ t, Real.exp (-X i t) ∂μ) ≤ ∏ _ : Fin N, Real.exp (-5*w/8) :=
      prod_le_prod₀ (fun i _ => integral_nonneg fun _ => (Real.exp_pos _).le)
        (fun i _ => count_laplace hw (X i) (hx i) (hi i) (hm i))
    simpa using hle
  let b := Real.exp (-((N:ℝ)*w/2))
  have hsub : {t | ∑ i, X i t ≤ (N:ℝ)*w/2} ⊆ {t | b ≤ Y t} := by
    intro t ht
    exact Real.exp_le_exp.mpr (neg_le_neg ht)
  apply (measureReal_mono hsub).trans
  apply le_of_mul_le_mul_left _ (Real.exp_pos _ : 0 < b)
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) hY b
  refine hmark.trans (he.trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  ring

open scoped NNReal

/-- Two-sided Hoeffding for an entry of the truncated moment matrix. -/
theorem entry_failure (X : Fin N → Ω → ℝ) (hn : 0 < N) (hI : iIndepFun X μ)
    {R m δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hm : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ t ∂μ, X i t ∈ Set.Icc (-R) R)
    (he : ∀ i, (∫ t, X i t ∂μ) = m) :
    μ.real {t | δ ≤ |(∑ i, X i t)/(N:ℝ) - m|} ≤
      2 * Real.exp (-((N:ℝ) * δ^2 / (2*R^2))) := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  let Z := fun i t => X i t - m
  let c : ℝ≥0 := (‖R - (-R)‖₊ / 2)^2
  have hZ (i : Fin N) : HasSubgaussianMGF (Z i) c μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (hm i) (hb i)
    rw [he i] at h
    exact h
  have hInd : iIndepFun Z μ :=
    hI.comp (γ := fun _ => ℝ) (fun _ y => y-m) (fun _ => measurable_id.sub measurable_const)
  have hNeg : iIndepFun (fun i => -Z i) μ :=
    hInd.comp (γ := fun _ => ℝ) (fun _ y => -y) (fun _ => measurable_neg)
  have hsum : (↑(∑ _ : Fin N, c) : ℝ) = (N:ℝ)*R^2 := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,c]
    push_cast
    rw [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < R - -R)]
    ring
  let u := (N:ℝ) * δ
  have hu : 0 ≤ u := by unfold u; positivity
  have hpos := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (c := fun _ => c) (s := univ) hInd (fun i _ => hZ i) hu
  have hneg := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (c := fun _ => c) (s := univ) hNeg (fun i _ => (hZ i).neg) hu
  have hsub : {t | δ ≤ |(∑ i, X i t)/(N:ℝ) - m|} ⊆
      {t | u ≤ ∑ i, Z i t} ∪ {t | u ≤ ∑ i, (-Z i) t} := by
    intro t ht
    change δ ≤ |(∑ i, X i t)/(N:ℝ) - m| at ht
    have hsum' : ∑ i, Z i t = (∑ i, X i t) - (N:ℝ)*m := by
      simp [Z,sum_sub_distrib,nsmul_eq_mul]
    have hd : (∑ i, X i t)/(N:ℝ) - m = ((∑ i, X i t) - (N:ℝ)*m)/(N:ℝ) := by
      field_simp
    rw [hd, abs_div, abs_of_pos hn', le_div_iff₀ hn'] at ht
    change u ≤ ∑ i, Z i t ∨ u ≤ ∑ i, (-Z i) t
    simp only [Pi.neg_apply, sum_neg_distrib, hsum',u]
    rw [mul_comm δ] at ht
    exact le_abs.mp ht
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hpos hneg).trans_eq ?_))
  rw [hsum,← two_mul]
  have ha : -u^2 / (2 * ((N:ℝ)*R^2)) = -((N:ℝ)*δ^2/(2*R^2)) := by
    unfold u
    field_simp
  rw [ha]


omit [IsProbabilityMeasure μ] in
/-- Combining the label-count and entry events by a union bound. -/
theorem failure_sum {k d : ℕ} {B w : ℝ} (events : Fin k → Set Ω)
    (cells : Fin k → Fin (d+1) → Fin (d+1) → Set Ω)
    (hB : 1 ≤ B) (hw : 0 < w) (hd : (d:ℝ) ≤ B) (hk : (k:ℝ) ≤ B)
    (hcnt : ∀ i, μ.real (events i) ≤ w^3/B^18)
    (hce : ∀ i a b, μ.real (cells i a b) ≤ 2*(w^3/B^18)) :
    ∃ F : Set Ω, μ.real F ≤ 9*w^3 / B^14 ∧
      ∀ ω ∉ F, ∀ i, ω ∉ events i ∧ ∀ a b, ω ∉ cells i a b := by
  let bad := fun i => events i ∪ (⋃ a ∈ univ, ⋃ b ∈ univ, cells i a b)
  let u := w^3/B^18
  have hB' : 0 < B := by linarith
  have hu : 0 ≤ u := by unfold u; positivity
  have hcell (i : Fin k) (a : Fin (d+1)) :
      μ.real (⋃ b ∈ univ, cells i a b) ≤ ((d:ℝ)+1) * (2*u) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    simpa [nsmul_eq_mul,u] using sum_le_sum (s := univ) fun b _ => hce i a b
  have hrow (i : Fin k) : μ.real (⋃ a ∈ univ, ⋃ b ∈ univ, cells i a b)
      ≤ ((d:ℝ)+1) * (((d:ℝ)+1) * (2*u)) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    simpa [nsmul_eq_mul] using sum_le_sum (s := univ) fun a _ => hcell i a
  have hb (i : Fin k) : μ.real (bad i) ≤ 9 * B^2 * u := by
    refine (measureReal_union_le _ _).trans ((add_le_add (hcnt i) (hrow i)).trans ?_)
    have hdb : (d:ℝ)+1 ≤ 2*B := by linarith
    have hb2 : 1 ≤ B^2 := one_le_pow₀ hB
    calc
      _ ≤ B^2*u + (2*B) * ((2*B)*(2*u)) := by
        change u + _ ≤ _
        exact add_le_add (le_mul_of_one_le_left hu hb2) (by gcongr)
      _ = _ := by ring
  refine ⟨⋃ i ∈ univ, bad i,?_,?_⟩
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin k, 9 * B^2 * u := sum_le_sum fun i _ => hb i
      _ = (k:ℝ) * (9 * B^2 * u) := by simp [nsmul_eq_mul]
      _ ≤ B^2 * (9 * B^2 * u) := mul_le_mul_of_nonneg_right
        (hk.trans (by nlinarith only [hB])) (by positivity)
      _ = _ := by unfold u; field_simp
  · intro ω hω i
    have h : ω ∉ bad i := fun h => hω (Set.mem_iUnion.mpr
      ⟨i, Set.mem_iUnion.mpr ⟨mem_univ _,h⟩⟩)
    refine ⟨fun h' => h (Or.inl h'),?_⟩
    intro a b h'
    exact h (Or.inr (Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨mem_univ _,
      Set.mem_iUnion.mpr ⟨b,Set.mem_iUnion.mpr ⟨mem_univ _,h'⟩⟩⟩⟩))

end GMM.Pilot
end

noncomputable section
namespace GMM.Pilot
open MeasureTheory ProbabilityTheory Matrix GMM.Fit Finset TreeCost
variable {d n N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {B w : ℝ}

theorem entry_scale (hB : 20001 ≤ B) (hw : 0 < w) (hu : w ≤ 1)
    (hd : (d:ℝ) ≤ B) (hn : (pilots B w:ℝ) * w / 2 ≤ N) :
    Real.exp (-((N:ℝ) * (1 / (4 * ((d:ℝ)+1)))^2 / (2*(2 * B^4)^2))) ≤ w^3/B^18 := by
  have hb : 0 < B := by linarith
  apply le_trans _ (pilot_exp hB hw hu hd)
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  calc
    _ ≤ (2*(N:ℝ))/(256 * ((d:ℝ)+1)^2 * B^8) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by field_simp; ring

/-- The entry concentration argument uses independent samples of the
latent law, conditional on any heavy label count satisfying its lower
bound. No independence between distinct matrix entries is used. -/
theorem matrix_event (X : Fin N → Ξ → Ω) (hInd : iIndepFun X ν)
    (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, Measure.map (X i) ν = μ)
    (u : Ω → V (d+1)) (hmeas : ∀ j, Measurable (fun t => u t j))
    (hbound : ∀ j t, |u t j| ≤ B^2)
    (hB : 20001 ≤ B) (hw : 0 < w) (hu : w ≤ 1)
    (hd : (d:ℝ) ≤ B) (hn : (pilots B w:ℝ) * w / 2 ≤ N) :
    ∃ F : Set Ξ, ν.real F ≤ ((d:ℝ)+1)^2 * (2*(w^3/B^18)) ∧
      ∀ t ∉ F, ∀ i j, |sampleGram (fun l => u (X l t)) i j - gram μ u i j|
        ≤ 1 / (4 * ((d+1:ℕ) : ℝ)) := by
  have hb : 0 < B := by linarith
  have hnpos : 0 < N := by
    have hlog : 0 ≤ Real.log (1/w) := Real.log_nonneg ((le_div_iff₀ hw).mpr (by linarith))
    have hn' := samples_lower hb hw hu
    have hpos : 0 < (N:ℝ) := by linarith [show 0 < B^12 * (1 + Real.log (1/w)) by positivity]
    exact_mod_cast hpos
  let δ := 1 / (4 * ((d:ℝ)+1))
  let bad := fun i j => {t | δ ≤
    |sampleGram (fun l => u (X l t)) i j - gram μ u i j|}
  have he (i j : Fin (d+1)) : ν.real (bad i j) ≤ 2*(w^3/B^18) := by
    let f := fun t => u t i * u t j
    have hfm : Measurable f := (hmeas i).mul (hmeas j)
    have hfi : iIndepFun (fun l => f ∘ X l) ν :=
      hInd.comp (γ := fun _ => ℝ) (fun _ => f) (fun _ => hfm)
    have hh (l : Fin N) :
        ∀ᵐ t ∂ν, (f ∘ X l) t ∈ Set.Icc (-(2*B^4)) (2*B^4) := by
      refine Filter.Eventually.of_forall fun t => abs_le.mp ?_
      change |u (X l t) i * u (X l t) j| ≤ _
      rw [abs_mul]
      have hx := mul_le_mul (hbound i (X l t)) (hbound j (X l t)) (abs_nonneg _) (sq_nonneg _)
      nlinarith only [hx,sq_nonneg (B^2)]
    have hmean (l : Fin N) : (∫ t, (f ∘ X l) t ∂ν) = gram μ u i j := by
      change (∫ t, f (X l t) ∂ν) = ∫ y, f y ∂μ
      rw [← hlaw l, integral_map (hX l).aemeasurable hfm.aestronglyMeasurable]
    exact (entry_failure _ hnpos hfi (show 0 < 2 * B^4 by positivity)
      (show 0 < δ by unfold δ; positivity) (fun l => (hfm.comp (hX l)).aemeasurable)
      hh hmean).trans (mul_le_mul_of_nonneg_left (entry_scale hB hw hu hd hn) (by norm_num))
  refine ⟨⋃ i, ⋃ j, bad i j, ?_, ?_⟩
  · apply (measureReal_iUnion_fintype_le _).trans
    have hsum (i : Fin (d+1)) : ν.real (⋃ j, bad i j) ≤ ((d:ℝ)+1)*(2*(w^3/B^18)) := by
      apply (measureReal_iUnion_fintype_le _).trans
      simpa [nsmul_eq_mul] using sum_le_sum (s := univ) fun j _ => he i j
    simpa [nsmul_eq_mul,pow_two,mul_assoc] using sum_le_sum (s := univ) fun i _ => hsum i
  · intro t ht i j
    have h : t ∉ bad i j := fun h => ht (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,h⟩⟩)
    push_cast
    exact (lt_of_not_ge h).le


/-- High-probability pilot geometry for one heavy component conditional on
the labels. The latent law enters via the normalized second moment,
a fourth moment bound, and the mass removed by truncation. Retained
lists may depend arbitrarily on all observations. -/
theorem block_success (X : Fin N → Ξ → Ω) (hInd : iIndepFun X ν)
    (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, Measure.map (X i) ν = μ)
    (z : Ω → V d) (u : Ω → V (d+1)) (b : Ω → ℝ)
    (hB : 20001 ≤ B) (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < d)
    (hdb : (d:ℝ) ≤ B) (hn : (pilots B w:ℝ) * w / 2 ≤ N)
    (hmeas : ∀ j, Measurable (fun t => u t j))
    (hbound : ∀ j t, |u t j| ≤ B^2)
    (hi : ∀ i j, Integrable (fun t => u t i * u t j) μ)
    (h2 : ∀ c, Integrable (fun t => (c ⬝ᵥ augmented (z t))^2) μ)
    (h4 : ∀ c, Integrable (fun t => (c ⬝ᵥ augmented (z t))^4) μ)
    (hm2 : ∀ c, (∫ t, (c ⬝ᵥ augmented (z t))^2 ∂μ) = energy c)
    (hm4 : ∀ c, (∫ t, (c ⬝ᵥ augmented (z t))^4 ∂μ) ≤ 3*(energy c)^2)
    (hb : Integrable b μ) (ht : (∫ t, b t ∂μ) ≤ 1/48)
    (hc : ∀ t, (b t = 0 ∧ u t = augmented (z t)) ∨ (b t = 1 ∧ u t = 0)) :
    ∃ F : Set Ξ, ν.real F ≤ ((d:ℝ)+1)^2 * (2*(w^3/B^18)) ∧
      ∀ t ∉ F, ∀ m : V d, ∀ L : Mat d, L.det ≠ 0 →
      ∀ n : ℕ, ∀ x : Fin n → V d, (∀ i, b (X i t) = 0 → ∃ l, x l = location m L (z (X i t))) →
      0 < n ∧ ∀ a : Fin n, affineSpan ℝ (Set.range x) = ⊤ ∧
        let M := chooseBasis (fun i => x i - x a) a
        let T := transform M (x a)
        M.det ≠ 0 ∧ Function.Bijective T ∧ (∀ i j, |T (x i) j| ≤ 2) ∧
        T (x a) = 0 ∧ (∀ j : Fin d, ∃ i, T (x i) = Pi.single j 1) ∧
        (∫ y, ∑ j, (T (location m L (z y)) j)^2 ∂μ) ≤ 8*d := by
  obtain ⟨F,hF,hG⟩ := matrix_event X hInd hX hlaw u hmeas hbound hB hw hu hdb hn
  refine ⟨F,hF,?_⟩
  intro t ht' m L hl n x hkeep
  have he := uniform_transfer μ u (fun s => augmented (z s)) b (fun i => X i t)
    (Nat.succ_pos d) hi h2 h4 hm2 hm4 hb ht hc (hG t ht')
  have hn' : 0 < n := by
    by_contra h
    have he₀ : ∀ i, u (X i t) = 0 := by
      intro i
      rcases hc (X i t) with ⟨hh,_⟩ | ⟨_,hzero⟩
      · obtain ⟨l,_⟩ := hkeep i hh
        exact False.elim (h (Nat.zero_lt_of_lt l.isLt))
      · exact hzero
    let q : V (d+1) := fun _ => 1
    have hnq : q ≠ 0 := by intro e; exact one_ne_zero (congrFun e 0)
    have hpos := energy_pos q hnq
    have hz := he q
    simp only [he₀, dotProduct_zero, zero_pow (by decide : 2 ≠ 0),
      sum_const_zero, zero_div, mul_zero] at hz
    exact (not_lt.mpr hz) hpos
  refine ⟨hn', ?_⟩
  intro a
  have hg := pilot_geometry μ z (fun i => u (X i t)) x a m L hd hl (by
    intro i
    rcases hc (X i t) with ⟨hh,hu'⟩ | ⟨_,hu'⟩
    · exact Or.inr ⟨z (X i t),hu',hkeep i hh⟩
    · exact Or.inl hu') h2 hm2 he
  obtain ⟨hdet,hbij,hbox,hzero,haxis⟩ := frame x a hd hg.1
  exact ⟨hg.1,hdet,hbij,hbox,hzero,haxis,hg.2 _ _ hbox⟩

end GMM.Pilot
end
#print axioms GMM.Pilot.matrix_event

#print axioms GMM.Pilot.label_failure
#print axioms GMM.Pilot.entry_failure
#print axioms GMM.Pilot.block_success
end PartFrame

section PartPilotGaussian
noncomputable section
namespace GMM.Pilot
open MeasureTheory ProbabilityTheory GMM.Fit GMM.Optimize Matrix Finset TreeCost
open scoped RealInnerProductSpace NNReal
variable {d n N k : ℕ} {w B : ℝ}


/-! The standard Gaussian viewed through an arbitrary affine functional.
The scalar moment formula handles zero directional variance as well. -/

def direction (a : V (d+1)) : H d := WithLp.toLp 2 (fun i : Fin d => a i.succ)

def score (a : V (d+1)) (x : H d) : ℝ := a ⬝ᵥ augmented x.ofLp

theorem score_eq (a : V (d+1)) (x : H d) :
    score a x = a 0 + ⟪direction a, x⟫ := by
  rw [score,inner_dot,dotProduct,Fin.sum_univ_succ]
  simp [augmented,direction, dotProduct]

theorem score_measurable (a : V (d+1)) : Measurable (score a) := by
  simp_rw [funext (score_eq a)]
  exact measurable_const.add ((InnerProductSpace.toDual ℝ (H d)) (direction a)).measurable

theorem energy_eq (a : V (d+1)) :
    energy a = (a 0)^2 + ‖direction a‖^2 := by
  rw [energy,Fin.sum_univ_succ,EuclideanSpace.norm_sq_eq]
  simp [direction,Real.norm_eq_abs]

theorem score_law (a : V (d+1)) :
    Measure.map (score a) (stdGaussian (H d)) = gaussianReal (a 0) (‖direction a‖₊^2) := by
  let L := InnerProductSpace.toDual ℝ (H d) (direction a)
  have he : score a = (fun y => a 0 + y) ∘ L := funext (score_eq a)
  have hn : ‖L‖ = ‖direction a‖ := LinearIsometryEquiv.norm_map _ _
  rw [he, ← Measure.map_map (show Measurable (fun y : ℝ => a 0 + y) from measurable_const.add measurable_id) L.measurable,
    IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
    hn, gaussianReal_map_const_add, zero_add]
  congr 1
  apply NNReal.eq
  exact (Real.coe_toNNReal _ (sq_nonneg ‖direction a‖)).trans (by simp)

theorem score_integrable (n : ℕ) (a : V (d+1)) :
    Integrable (fun x : H d => (score a x)^n) (stdGaussian (H d)) := by
  have hm : Measurable (fun y : ℝ => y ^ n) := measurable_id.pow_const _
  apply (integrable_map_measure hm.aestronglyMeasurable (score_measurable a).aemeasurable).mp
  rw [score_law]
  refine integrable_pow_of_mem_interior_integrableExpSet (X := id) ?_ n
  rw [integrableExpSet_id_gaussianReal, interior_univ]
  exact Set.mem_univ 0

theorem score_moment (n : ℕ) (a : V (d+1)) :
    (∫ x : H d, (score a x)^n ∂stdGaussian (H d)) =
      Transport.heat (a 0, ‖direction a‖^2) n := by
  have hm : Measurable (fun y : ℝ => y ^ n) := measurable_id.pow_const _
  rw [← integral_map (score_measurable a).aemeasurable hm.aestronglyMeasurable,
    score_law, Transport.gaussian_moment]
  simp

theorem score_second (a : V (d+1)) :
    (∫ x : H d, (score a x)^2 ∂stdGaussian (H d)) = energy a := by
  rw [score_moment, energy_eq]
  norm_num [Transport.heat, sum_range_succ, Nat.factorial]
  ring

theorem score_fourth (a : V (d+1)) :
    (∫ x : H d, (score a x)^4 ∂stdGaussian (H d)) ≤ 3*(energy a)^2 := by
  rw [score_moment, energy_eq]
  norm_num [Transport.heat, sum_range_succ, Nat.factorial]
  nlinarith only [sq_nonneg ((a 0)^2)]

def cropped (B : ℝ) (x : H d) : V (d+1) := if ‖x‖ ≤ B^2 then augmented x.ofLp else 0

def omitted (B : ℝ) (x : H d) : ℝ := if ‖x‖ ≤ B^2 then 0 else 1

theorem cropped_measurable (j : Fin (d+1)) :
    Measurable (fun x : H d => cropped B x j) := by
  have hm : Measurable (fun x : H d => augmented x.ofLp j) := by
    cases j using Fin.cases with
    | zero => simp [augmented]
    | succ i => simpa [augmented] using
        (show Measurable (fun x : H d => x.ofLp i) from (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable)
  simp only [cropped,ite_apply,Pi.zero_apply]
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const) hm measurable_const

theorem cropped_bound (hB : 1 ≤ B) (j : Fin (d+1)) (x : H d) :
    |cropped B x j| ≤ B^2 := by
  unfold cropped
  split
  next h =>
    cases j using Fin.cases with
    | zero => simpa [augmented] using (one_le_pow₀ hB : 1 ≤ B^2)
    | succ i => simpa [augmented,Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans h
  next => simp [sq_nonneg]

theorem cropped_pair (hB : 1 ≤ B) (i j : Fin (d+1)) :
    Integrable (fun x : H d => cropped B x i * cropped B x j) (stdGaussian (H d)) := by
  apply Integrable.of_bound ((cropped_measurable i).mul
    (cropped_measurable j)).aestronglyMeasurable ((B^2)^2)
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,pow_two (B^2)]
  exact mul_le_mul (cropped_bound hB i x) (cropped_bound hB j x) (abs_nonneg _) (sq_nonneg _)

theorem omitted_int : Integrable (omitted B) (stdGaussian (H d)) := by
  have h : Measurable (omitted B : H d → ℝ) := Measurable.ite
    (measurableSet_le measurable_norm measurable_const) measurable_const measurable_const
  apply Integrable.of_bound h.aestronglyMeasurable 1
  refine Filter.Eventually.of_forall fun x => ?_
  unfold omitted
  split <;> simp

theorem omitted_small (hB : 20001 ≤ B) (hd : (d:ℝ) ≤ B) :
    (∫ x : H d, omitted B x ∂stdGaussian (H d)) ≤ 1/48 := by
  let u := fun i : Fin d => (Pi.single i.succ 1 : V (d+1))
  have hu (i : Fin d) (x : H d) : score (u i) x = x.ofLp i := by
    simp [score,u,dotProduct,Pi.single_apply,augmented]
  have he (i : Fin d) : energy (u i) = 1 := by
    simp [energy,u,Pi.single_apply]
  have hsum (x : H d) : ‖x‖^2 = ∑ i, (score (u i) x)^2 := by
    simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,hu]
  have hi : Integrable (fun x : H d => ‖x‖^2) (stdGaussian (H d)) := by
    simp_rw [hsum]
    exact integrable_finsetSum _ fun i _ => score_integrable 2 (u i)
  have hm : (∫ x : H d, ‖x‖^2 ∂stdGaussian (H d)) = d := by
    simp_rw [hsum]
    rw [integral_finsetSum _ (fun i _ => score_integrable 2 (u i))]
    simp [score_second,he]
  have hb : 0 < B := by linarith
  apply le_of_mul_le_mul_left _ (pow_pos hb 4)
  rw [← integral_const_mul]
  refine (integral_mono (omitted_int.const_mul _) hi ?_).trans (hm.trans_le ?_)
  · intro x
    change B^4 * omitted B x ≤ ‖x‖^2
    unfold omitted
    split
    · simp
    next h =>
      rw [mul_one,show B^4 = (B^2)^2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) (le_of_not_ge h) _
  · have h2 : B^2 ≤ B^4 := pow_le_pow_right₀ (by linarith : 1 ≤ B) (by decide)
    nlinarith only [h2,hB,hd]

/-- A list of retained samples has a valid pilot frame at every anchor. -/
def Good (m : V d) (L : Mat d) (x : Fin n → V d) : Prop :=
  0 < n ∧ ∀ a : Fin n, affineSpan ℝ (Set.range x) = ⊤ ∧
    let M := chooseBasis (fun i => x i - x a) a
    let T := transform M (x a)
    M.det ≠ 0 ∧ Function.Bijective T ∧ (∀ i j, |T (x i) j| ≤ 2) ∧
    T (x a) = 0 ∧ (∀ j : Fin d, ∃ i, T (x i) = Pi.single j 1) ∧
    (∫ y : H d, ∑ j, (T (location m L y.ofLp) j)^2 ∂stdGaussian (H d)) ≤ 8*d

theorem gaussian_block {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (X : Fin N → Ξ → H d) (hInd : iIndepFun X ν)
    (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, Measure.map (X i) ν = stdGaussian (H d))
    (hB : 20001 ≤ B) (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < d)
    (hdb : (d:ℝ) ≤ B) (hn : (pilots B w:ℝ) * w / 2 ≤ N) :
    ∃ F : Set Ξ, ν.real F ≤ ((d:ℝ)+1)^2 * (2*(w^3/B^18)) ∧
      ∀ t ∉ F, ∀ m : V d, ∀ L : Mat d, L.det ≠ 0 →
      ∀ n : ℕ, ∀ x : Fin n → V d, (∀ i, ‖X i t‖ ≤ B^2 → location m L (X i t).ofLp ∈ Set.range x) →
      Good m L x := by
  have hb : 1 ≤ B := by linarith
  obtain ⟨F,hF,hG⟩ := block_success X hInd hX hlaw (fun y => y.ofLp) (cropped B) (omitted B)
    hB hw hu hd hdb hn cropped_measurable (cropped_bound hb) (cropped_pair hb)
    (score_integrable 2) (score_integrable 4) score_second score_fourth omitted_int
    (omitted_small hB hdb) (by
      intro x
      by_cases h : ‖x‖ ≤ B^2 <;> simp [cropped,omitted,h])
  refine ⟨F,hF,fun t ht m L hl n x hkeep => hG t ht m L hl n x ?_⟩
  intro i hi
  apply hkeep
  by_contra h
  simp [omitted,h] at hi

#print axioms gaussian_block

/-- The Lebesgue density of the product Gaussian before applying the
canonical identification with Euclidean space. -/
def productPDF (v : ℝ≥0) (x : V d) := ∏ i, gaussianPDFReal 0 v (x i)

theorem productPDF_nonneg (v : ℝ≥0) (x : V d) : 0 ≤ productPDF v x :=
  prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 v (x i)

theorem productPDF_int (v : ℝ≥0) :
    Integrable (productPDF v : V d → ℝ) volume := by
  rw [volume_pi]
  exact Integrable.fintype_prod (f := fun _ : Fin d => gaussianPDFReal 0 v)
    (fun _ => integrable_gaussianPDFReal _ _)

theorem productPDF_one (v : ℝ≥0) (hv : v ≠ 0) :
    (∫ x : V d, productPDF v x) = 1 := by
  rw [volume_pi, show productPDF v = fun x : V d => ∏ i, gaussianPDFReal 0 v (x i) from rfl,
    integral_fintype_prod_eq_prod (fun i : Fin d => gaussianPDFReal 0 v)]
  simp [integral_gaussianPDFReal_eq_one _ hv]

theorem pi_density :
    Measure.pi (fun _ : Fin d => gaussianReal 0 1) =
    volume.withDensity (fun x : V d => ENNReal.ofReal (productPDF 1 x)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal (productPDF_int 1).integrableOn
      (Filter.Eventually.of_forall (productPDF_nonneg _)),volume_pi,Measure.restrict_pi_pi,
    show productPDF 1 = fun x : V d => ∏ i, gaussianPDFReal 0 1 (x i) from rfl,
    integral_fintype_prod_eq_prod (fun i : Fin d => gaussianPDFReal 0 1)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ =>
    integral_nonneg (fun x => gaussianPDFReal_nonneg 0 1 x))]
  exact prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero (s i)).symm

theorem gaussian_integral {S : Set (H d)} (hS : MeasurableSet S) :
    (stdGaussian (H d)).real S =
      ∫ x : V d in (WithLp.toLp 2) ⁻¹' S, productPDF 1 x := by
  have hm := (PiLp.volume_preserving_toLp (Fin d)).measurable
  rw [Measure.real_def, ← map_pi_eq_stdGaussian, Measure.map_apply hm hS,pi_density,
    withDensity_apply _ (hm hS), integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (productPDF_nonneg 1)) (productPDF_int 1).integrableOn.aestronglyMeasurable]

theorem density_one_le (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  rw [gaussianPDFReal_def, NNReal.coe_one, mul_one,mul_one]
  have hs : 1 ≤ Real.sqrt (2*Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith only [Real.pi_gt_three]
  refine (mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ hs)).trans ?_
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))

theorem gaussian_le_volume {S : Set (H d)} (hS : MeasurableSet S) (hfin : volume S ≠ ⊤) :
    (stdGaussian (H d)).real S ≤ volume.real S := by
  have hp := PiLp.volume_preserving_toLp (Fin d)
  let T : Set (V d) := (WithLp.toLp 2) ⁻¹' S
  have he : volume T = volume S := hp.measure_preimage hS.nullMeasurableSet
  have hi : IntegrableOn (fun _ : V d => (1:ℝ)) T := integrableOn_const (by rw [he]; exact hfin)
  rw [gaussian_integral hS]
  apply (integral_mono (productPDF_int 1).integrableOn hi (fun x => ?_)).trans_eq
  · rw [setIntegral_const, Measure.real_def, he, smul_eq_mul, mul_one, Measure.real_def]
  · simpa [productPDF] using (prod_le_prod₀ (s := univ)
      (fun i _ => gaussianPDFReal_nonneg 0 1 (x i)) (fun i _ => density_one_le (x i)))

theorem density_ratio (x : ℝ) :
    gaussianPDFReal 0 1 x = Real.sqrt 2 * Real.exp (-(x^2)/4) * gaussianPDFReal 0 2 x := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, NNReal.coe_ofNat, mul_one, sub_zero]
  rw [Real.sqrt_mul (show 0 ≤ 2 * Real.pi by positivity) 2,
    show -(x^2)/2 = -(x^2)/4 + -(x^2)/4 by ring, Real.exp_add,
    show (2:ℝ)*2 = 4 by norm_num]
  have h : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

theorem product_ratio (x : V d) :
    productPDF 1 x = (Real.sqrt 2)^d * Real.exp (-(‖(WithLp.toLp 2 x : H d)‖^2)/4) * productPDF 2 x := by
  unfold productPDF
  simp_rw [density_ratio]
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    ← Real.exp_sum, ← sum_div, sum_neg_distrib, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs]

theorem gaussian_tail {r : ℝ} (hr : 0 ≤ r) :
    (stdGaussian (H d)).real {x | r < ‖x‖} ≤
      (Real.sqrt 2)^d * Real.exp (-(r^2)/4) := by
  let T : Set (V d) := (WithLp.toLp 2) ⁻¹' {x : H d | r < ‖x‖}
  let c := (Real.sqrt 2)^d * Real.exp (-(r^2)/4)
  have hc : 0 ≤ c := by unfold c; positivity
  have hm : MeasurableSet {x : H d | r < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have ht : MeasurableSet T := (PiLp.volume_preserving_toLp (Fin d)).measurable hm
  have hi : Integrable (fun x : V d => c * productPDF 2 x) volume := (productPDF_int 2).const_mul _
  have hl : ∀ x ∈ T, productPDF 1 x ≤ c * productPDF 2 x := by
    intro x hx
    rw [product_ratio]
    refine mul_le_mul_of_nonneg_right ?_ (productPDF_nonneg _ _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hr
      (show r < ‖(WithLp.toLp 2 x : H d)‖ from hx).le _)) (by norm_num)
  rw [gaussian_integral hm]
  refine (setIntegral_mono_on (productPDF_int 1).integrableOn hi.integrableOn ht hl).trans ?_
  apply (setIntegral_le_integral hi (Filter.Eventually.of_forall
    fun x => mul_nonneg hc (productPDF_nonneg 2 x))).trans_eq
  rw [integral_const_mul,productPDF_one 2 (by norm_num),mul_one]

theorem pilot_tail (hB : 20001 ≤ B) (hw : 0 < w) (hu : w ≤ 1) (hd : (d:ℝ) ≤ B) :
    (stdGaussian (H d)).real {x | B^3/w < ‖x‖} ≤ w^5/B^40 := by
  have hb : 0 < B := by linarith
  refine (gaussian_tail (by positivity)).trans (le_trans ?_ (gauss_tail_arithmetic hB hw hu hd))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) ((Real.sqrt_le_iff).mpr (by norm_num)) _

#print axioms gaussian_le_volume
#print axioms pilot_tail

/-- The law of an entire batch of independent draws. -/
def batch (N : ℕ) {E : Type*} [MeasurableSpace E] (μ : Measure E) :=
  Measure.pi (fun _ : Fin N => μ)

instance batchProbability (N : ℕ) {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (batch N μ) := by
  unfold batch
  infer_instance

theorem batch_law {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (i : Fin N) :
    Measure.map (fun a : Fin N → E => a i) (batch N μ) = μ := by
  change Measure.map (Function.eval i) (Measure.pi (fun _ : Fin N => μ)) = _
  rw [Measure.pi_map_eval]
  simp

theorem batch_independent {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (N : ℕ) :
    iIndepFun (fun i (a : Fin N → E) => a i) (batch N μ) :=
  iIndepFun_pi (X := fun _ : Fin N => (id : E → E)) (fun _ => measurable_id.aemeasurable)

def hits (a : Fin N → Fin k) (i : Fin k) : Finset (Fin N) :=
  univ.filter (fun r => a r = i)

def frequent (a : Fin N → Fin k) (i : Fin k) (w : ℝ) : Prop :=
  (N : ℝ) * w / 2 ≤ (hits a i).card

theorem one_count (μ : Measure (Fin k)) [IsProbabilityMeasure μ] (i : Fin k)
    (hw : 0 < w) (hi : w ≤ μ.real {i}) :
    (batch N μ).real {a | ¬frequent a i w} ≤ Real.exp (-((N:ℝ)*w)/8) := by
  let f : Fin k → ℝ := ({i} : Set (Fin k)).indicator 1
  have hf : Measurable f := measurable_const.indicator (measurableSet_singleton i)
  let X : Fin N → (Fin N → Fin k) → ℝ := fun r a => f (a r)
  have hI : iIndepFun X (batch N μ) :=
    (batch_independent μ N).comp (γ := fun _ => ℝ) (fun _ => f) (fun _ => hf)
  have hx (r : Fin N) (a : Fin N → Fin k) : X r a = 0 ∨ X r a = 1 := by
    by_cases h : a r = i <;> simp [X,f,h]
  have hInt (r : Fin N) : Integrable (X r) (batch N μ) := by
    apply Integrable.of_bound (hf.comp (measurable_pi_apply r)).aestronglyMeasurable 1
    refine Filter.Eventually.of_forall fun a => ?_
    change ‖X r a‖ ≤ _
    rcases hx r a with h|h <;> simp [h]
  have hmean (r : Fin N) : w ≤ ∫ a, X r a ∂batch N μ := by
    change w ≤ ∫ a, f (a r) ∂batch N μ
    have hm : Measurable (fun a : Fin N → Fin k => a r) := measurable_pi_apply r
    rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, batch_law]
    unfold f
    rw [integral_indicator_one (measurableSet_singleton i)]
    exact hi
  apply le_trans _ (label_failure X hI hInt hx hw.le hmean)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro a ha
  change ¬frequent a i w at ha
  unfold frequent at ha
  change ∑ r, X r a ≤ _
  refine le_trans (le_of_eq ?_) (lt_of_not_ge ha).le
  rw [hits,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro r _
  by_cases h : a r = i <;> simp [X,f,h]

theorem label_batch (μ : Measure (Fin k)) [IsProbabilityMeasure μ]
    (hB : 20001 ≤ B) (hw : 0 < w) (hu : w ≤ 1) (hk : (k:ℝ) ≤ B) :
    ∃ F : Set (Fin (pilots B w) → Fin k), (batch _ μ).real F ≤ w^3/B^14 ∧
      ∀ a ∉ F, ∀ i : Fin k, w ≤ μ.real {i} → frequent a i w := by
  let S := fun i : Fin k => {a : Fin (pilots B w) → Fin k | w ≤ μ.real {i} ∧ ¬frequent a i w}
  have hb : 1 ≤ B := by linarith
  have he : Real.exp (-((pilots B w:ℝ)*w)/8) ≤ w^3/B^18 := by
    apply le_trans _ (pilot_exp hB hw hu (d := 0) (by simpa using (show 0 ≤ B by linarith)))
    rw [neg_div]
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    norm_num
    linarith only [one_le_pow₀ hb (n := 8)]
  have hs (i : Fin k) : (batch _ μ).real (S i) ≤ w^3/B^18 := by
    by_cases hi : w ≤ μ.real {i}
    · exact (measureReal_mono (fun _ h => h.2 : S i ⊆ {a | ¬frequent a i w})).trans
        ((one_count μ i hw hi).trans he)
    · have hem : S i = ∅ := Set.eq_empty_of_forall_notMem (fun _ h => hi h.1)
      rw [hem,measureReal_empty]
      positivity
  refine ⟨⋃ i, S i,?_,?_⟩
  · apply (measureReal_iUnion_fintype_le _).trans
    calc
      _ ≤ ∑ _ : Fin k, w^3/B^18 := sum_le_sum (fun i _ => hs i)
      _ = (k:ℝ) * (w^3/B^18) := by simp [nsmul_eq_mul]
      _ ≤ B^4 * (w^3/B^18) := by
        have hk4 : (k:ℝ) ≤ B^4 := hk.trans (by simpa using pow_le_pow_right₀ hb (by decide : 1 ≤ 4))
        exact mul_le_mul_of_nonneg_right hk4 (by positivity)
      _ = _ := by have : 0 < B := by linarith
                  field_simp
  · intro a ha i hi
    by_contra h
    exact ha (Set.mem_iUnion.mpr ⟨i,hi,h⟩)

def Supports (a : Fin N → Fin k) (z : Fin N → H d) (i : Fin k) (B : ℝ) : Prop :=
  ∀ m : V d, ∀ L : Mat d, L.det ≠ 0 →
    ∀ n : ℕ, ∀ x : Fin n → V d,
    (∀ r, a r = i → ‖z r‖ ≤ B^2 → location m L (z r).ofLp ∈ Set.range x) →
    Good m L x

theorem supports_label (a : Fin (pilots B w) → Fin k) (i : Fin k)
    (hB : 20001 ≤ B) (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < d) (hdb : (d:ℝ) ≤ B) :
    ∃ F : Set (Fin (pilots B w) → H d), (batch _ (stdGaussian _)).real F ≤
      ((d:ℝ)+1)^2 * (2*(w^3/B^18)) ∧ ∀ z ∉ F, frequent a i w → Supports a z i B := by
  by_cases h : frequent a i w
  · let e := (hits a i).orderEmbOfFin rfl
    have he (l) : a (e l) = i :=
      (mem_filter.mp ((hits a i).orderEmbOfFin_mem rfl l)).2
    have hI := (batch_independent (stdGaussian (H d)) (pilots B w)).precomp e.injective
    obtain ⟨F,hF,hG⟩ := gaussian_block _ hI
      (fun l => measurable_pi_apply (e l)) (fun l => batch_law _ (e l)) hB hw hu hd hdb h
    refine ⟨F,hF,?_⟩
    intro z hz _ m L hl n x hx
    exact hG z hz m L hl n x (fun l => hx (e l) (he l))
  · refine ⟨∅,?_,fun _ _ hi => False.elim (h hi)⟩
    rw [measureReal_empty]
    positivity

theorem supports_all (a : Fin (pilots B w) → Fin k)
    (hB : 20001 ≤ B) (hw : 0 < w) (hu : w ≤ 1)
    (hd : 0 < d) (hdb : (d:ℝ) ≤ B) (hk : (k:ℝ) ≤ B) :
    ∃ F : Set (Fin (pilots B w) → H d), (batch _ (stdGaussian _)).real F ≤
      8*w^3/B^14 ∧ ∀ z ∉ F, ∀ i, frequent a i w → Supports a z i B := by
  choose F hF hG using fun i => supports_label a i hB hw hu hd hdb
  have hb : 0 < B := by linarith
  refine ⟨⋃ i, F i,?_,fun z hz i => hG i z (fun h => hz (Set.mem_iUnion.mpr ⟨i,h⟩))⟩
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑ _ : Fin k, ((d:ℝ)+1)^2 * (2*(w^3/B^18)) := sum_le_sum (fun i _ => hF i)
    _ = (k:ℝ) * (((d:ℝ)+1)^2 * (2*(w^3/B^18))) := by simp [nsmul_eq_mul]
    _ ≤ B^2 * ((2*B)^2 * (2*(w^3/B^18))) := by
      have h₁ : (k:ℝ) ≤ B^2 := by nlinarith only [hk,hB]
      have h₂ : (d:ℝ)+1 ≤ 2*B := by linarith
      gcongr
    _ = _ := by field_simp; ring

def body (m : V d) (L : Mat d) (R : Set (V d)) (B w : ℝ) :=
  {z : H d | ‖z‖ ≤ B^3/w ∧ location m L z.ofLp ∈ R}

theorem body_compact (m : V d) (L : Mat d) {R : Set (V d)} (hR : IsClosed R)
    (B w : ℝ) : IsCompact (body m L R B w) := by
  have hc : Continuous (fun z : H d => location m L z.ofLp) := by
    unfold location
    refine continuous_const.add (continuous_pi fun j => ?_)
    simp only [Matrix.mulVec,dotProduct]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i)
  have he : body m L R B w = Metric.closedBall (0 : H d) (B^3/w) ∩
      (fun z : H d => location m L z.ofLp) ⁻¹' R := by
    ext x
    simp [body,Metric.mem_closedBall]
  rw [he]
  exact (isCompact_closedBall _ _).inter_right (hR.preimage hc)

theorem one_body (m : V d) (L : Mat d) {R : Set (V d)} (hR : IsClosed R)
    (hB : 20001 ≤ B) (hw : 0 < w) (hu : w ≤ 1) (hd : (d:ℝ) ≤ B) :
    ∃ F : Set (H d), MeasurableSet F ∧ (stdGaussian (H d)).real F ≤ w^5/B^40 + w^5/B^40 ∧
      ∀ z ∉ F, location m L z.ofLp ∈ R →
        z ∈ body m L R B w ∧ w^5/B^40 ≤ volume.real (body m L R B w) := by
  let K := body m L R B w
  let v := w^5/B^40
  let S := {z : H d | B^3/w < ‖z‖}
  have hs : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  have hp := pilot_tail hB hw hu hd
  have hc := body_compact m L hR B w
  by_cases h : v ≤ volume.real K
  · refine ⟨S,hs,hp.trans (le_add_of_nonneg_right (by positivity)),?_⟩
    intro z hz hzr
    exact ⟨⟨le_of_not_gt hz,hzr⟩,h⟩
  · have hm := gaussian_le_volume hc.measurableSet hc.measure_lt_top.ne
    refine ⟨S ∪ K,hs.union hc.measurableSet,(measureReal_union_le _ _).trans
      (add_le_add hp (hm.trans (lt_of_not_ge h).le)),?_⟩
    intro z hz hzr
    exact False.elim (hz (Or.inr ⟨le_of_not_gt (fun he => hz (Or.inl he)),hzr⟩))

def InBodies (a : Fin N → Fin k) (z : Fin N → H d)
    (m : Fin k → V d) (L : Fin k → Mat d) (R : Set (V d)) (B w : ℝ) : Prop :=
  ∀ r, location (m (a r)) (L (a r)) (z r).ofLp ∈ R →
    z r ∈ body (m (a r)) (L (a r)) R B w ∧
      w^5/B^40 ≤ volume.real (body (m (a r)) (L (a r)) R B w)

theorem body_batch (a : Fin (pilots B w) → Fin k) (m : Fin k → V d) (L : Fin k → Mat d)
    {R : Set (V d)} (hR : IsClosed R)
    (hB : 20001 ≤ B) (hw : 0 < w) (hu : w ≤ 1) (hd : (d:ℝ) ≤ B) :
    ∃ F : Set (Fin (pilots B w) → H d),
      (batch _ (stdGaussian _)).real F ≤ 6*w^3/B^14 ∧ ∀ z ∉ F, InBodies a z m L R B w := by
  choose E hm he hg using fun r => one_body (m (a r)) (L (a r)) hR hB hw hu hd
  let S := fun r => {z : Fin (pilots B w) → H d | z r ∈ E r}
  have hs (r) : (batch _ (stdGaussian _)).real (S r) ≤ w^5/B^40 + w^5/B^40 := by
    have h := he r
    rw [Measure.real_def, ← batch_law (N := pilots B w) (stdGaussian (H d)) r,
      Measure.map_apply (measurable_pi_apply r) (hm r)] at h
    exact h
  refine ⟨⋃ r, S r,?_,?_⟩
  · apply (measureReal_iUnion_fintype_le _).trans
    apply le_trans _ (volume_failure (by linarith : 1 ≤ B) hw hu le_rfl)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => hs i)
  · intro z hz r
    exact hg r (z r) (fun h => hz (Set.mem_iUnion.mpr ⟨r,h⟩))

/-- Combining a label event with failure events depending on the labels.
No measurability assumptions on the chosen bad sets are needed since
there are only finitely many label vectors. -/
theorem combine_batches {A E : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] (μ : Measure A) (ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {p q : ℝ} (F : Set A) (G : A → Set E)
    (hF : μ.real F ≤ p) (hG : ∀ a, ν.real (G a) ≤ q) :
    ∃ U : Set (A × E), MeasurableSet U ∧ (μ.prod ν).real U ≤ p+q ∧
      ∀ t ∉ U, t.1 ∉ F ∧ t.2 ∉ G t.1 := by
  let S (a : A) := ({a} : Set A) ×ˢ G a
  have hs (a) : (μ.prod ν).real (S a) ≤ μ.real {a} * q := by
    unfold S
    rw [measureReal_prod_prod]
    exact mul_le_mul_of_nonneg_left (hG a) measureReal_nonneg
  have hu : (μ.prod ν).real (⋃ a, S a) ≤ q := by
    apply (measureReal_iUnion_fintype_le _).trans
    refine (sum_le_sum (fun i _ => hs i)).trans_eq ?_
    rw [← sum_mul,sum_measureReal_singleton,coe_univ,probReal_univ,one_mul]
  let V := F ×ˢ (Set.univ : Set E) ∪ ⋃ a, S a
  refine ⟨toMeasurable (μ.prod ν) V,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [Measure.real_def, measure_toMeasurable]
    change (μ.prod ν).real V ≤ _
    apply (measureReal_union_le _ _).trans
    rw [measureReal_prod_prod,probReal_univ,mul_one]
    exact add_le_add hF hu
  · intro t ht
    have h : t ∉ V := fun h => ht (subset_toMeasurable _ _ h)
    exact ⟨fun ha => h (Or.inl ⟨ha,Set.mem_univ _⟩),
      fun he => h (Or.inr (Set.mem_iUnion.mpr ⟨t.1,rfl,he⟩))⟩

/-- A sample drawn using an independent component label and standard
Gaussian latent coordinates. -/
def observation (a : Fin N → Fin k) (z : Fin N → H d)
    (m : Fin k → V d) (L : Fin k → Mat d) (r : Fin N) :=
  location (m (a r)) (L (a r)) (z r).ofLp

/-- Enumerate retained observations by their original indices.
Repeated observations need not be removed. -/
theorem retained_list (a : Fin N → Fin k) (z : Fin N → H d)
    (m : Fin k → V d) (L : Fin k → Mat d) (R : Set (V d)) :
    ∃ n : ℕ, n ≤ N ∧ ∃ x : Fin n → V d, Set.range x = R ∩ Set.range (observation a z m L) := by
  classical
  let f := observation a z m L
  let s : Finset (Fin N) := univ.filter fun r => f r ∈ R
  refine ⟨s.card,by simpa using (card_le_univ s),fun i => f (s.equivFin.symm i).val,?_⟩
  ext y
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(mem_filter.mp (s.equivFin.symm i).property).2,_,rfl⟩
  · rintro ⟨hr,r,rfl⟩
    let t : s := ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩⟩
    refine ⟨s.equivFin t,?_⟩
    change f (s.equivFin.symm (s.equivFin t)).val = f r
    rw [Equiv.symm_apply_apply]

def central (m : V d) (L : Mat d) (B : ℝ) : Set (V d) :=
  {x | ∃ z : H d, ‖z‖ ≤ B^2 ∧ x = location m L z.ofLp}

/-- Both assertions of pilot concentration, for each closed region fixed
before the new batch. The retained list can be ordered arbitrarily and
all admissible pilot anchors and all heavy labels work simultaneously.
The proof first conditions on the entire finite label vector. -/
theorem pilot_concentration (μ : Measure (Fin k)) [IsProbabilityMeasure μ]
    (m : Fin k → V d) (L : Fin k → Mat d) (hL : ∀ i, (L i).det ≠ 0)
    {R : Set (V d)} (hR : IsClosed R) (hB : 20001 ≤ B) (hw : 0 < w) (hu : w ≤ 1)
    (hd : 0 < d) (hdb : (d:ℝ) ≤ B) (hk : (k:ℝ) ≤ B) :
    ∃ F : Set ((Fin (pilots B w) → Fin k) × (Fin (pilots B w) → H d)), MeasurableSet F ∧
      ((batch _ μ).prod (batch _ (stdGaussian (H d)))).real F ≤ 15*w^3/B^14 ∧
      ∀ t ∉ F,
        (∀ i, w ≤ μ.real {i} → central (m i) (L i) B ⊆ R →
          ∀ n : ℕ, ∀ x : Fin n → V d,
            Set.range x = R ∩ Set.range (observation t.1 t.2 m L) → Good (m i) (L i) x) ∧
        InBodies t.1 t.2 m L R B w := by
  obtain ⟨C,hC,hc⟩ := label_batch μ hB hw hu hk
  choose E hE he using fun a : Fin (pilots B w) → Fin k => supports_all a hB hw hu hd hdb hk
  choose G hG hg using fun a : Fin (pilots B w) → Fin k => body_batch a m L hR hB hw hu hdb
  have hm (a) := (measureReal_union_le (μ := batch _ (stdGaussian (H d)))
    (E a) (G a)).trans (add_le_add (hE a) (hG a))
  obtain ⟨F,hF,hp,hgood⟩ := combine_batches _ _ C (fun a => E a ∪ G a) hC hm
  refine ⟨F,hF,hp.trans_eq (by ring),?_⟩
  intro t ht
  obtain ⟨hc',hbad⟩ := hgood t ht
  refine ⟨?_,hg t.1 t.2 (fun h => hbad (Or.inr h))⟩
  intro i hi hcent n x hx
  apply he t.1 t.2 (fun h => hbad (Or.inl h)) i (hc t.1 hc' i hi) (m i) (L i) (hL i) n x
  intro r hr hz
  rw [hx]
  exact ⟨hcent ⟨t.2 r,hz,rfl⟩,r,by simp [observation,hr]⟩


open scoped MatrixOrder

def factorOf (Q : Mat d) : Mat d := CFC.sqrt Q

theorem factorOf_det {Q : Mat d} (hq : Q.PosDef) :
    (factorOf Q).det ≠ 0 := by
  have he : factorOf Q * factorOf Q = Q := CFC.sqrt_mul_sqrt_self Q hq.posSemidef.nonneg
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul] at hd
  exact left_ne_zero_of_mul (hd.trans_ne hq.det_pos.ne')

theorem latent_law (m : V d) (Q : Mat d) :
    Measure.map (fun z : H d => WithLp.toLp 2 (location m (factorOf Q) z.ofLp))
      (stdGaussian (H d)) = multivariateGaussian (WithLp.toLp 2 m) Q := by
  unfold multivariateGaussian
  congr 1

/-- The moment bound for the actual multivariate Gaussian pushforward. -/
theorem Good.gaussian_moment {x : Fin n → V d} {m : V d} {Q : Mat d}
    (h : Good m (factorOf Q) x) (a : Fin n) :
    let M := chooseBasis (fun i => x i - x a) a
    let T := transform M (x a)
    (∫ y : H d, ‖(WithLp.toLp 2 (T y.ofLp) : H d)‖^2
        ∂multivariateGaussian (WithLp.toLp 2 m) Q) ≤ 8*d := by
  let M := chooseBasis (fun i => x i - x a) a
  let T := transform M (x a)
  let f : H d → H d := fun z => WithLp.toLp 2 (location m (factorOf Q) z.ofLp)
  let g : H d → ℝ := fun y => ‖(WithLp.toLp 2 (T y.ofLp) : H d)‖^2
  have hf : Continuous f :=
    (show Continuous (fun _ : H d => (WithLp.toLp 2 m : H d)) from continuous_const).add
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)) (factorOf Q)).continuous
  have hg : Continuous g :=
    (((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)) M⁻¹).continuous.comp (continuous_id.sub (continuous_const (y := (WithLp.toLp 2 (x a) : H d))))).norm.pow 2
  change (∫ y, g y ∂multivariateGaussian (WithLp.toLp 2 m) Q) ≤ _
  rw [← latent_law, integral_map hf.measurable.aemeasurable hg.measurable.aestronglyMeasurable]
  obtain ⟨_,_,_,_,_,_,hm⟩ := h.2 a
  simpa only [g,f,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,WithLp.ofLp_toLp] using hm

#print axioms pilot_concentration
#print axioms latent_law
#print axioms Good.gaussian_moment

end GMM.Pilot
end
end PartPilotGaussian

