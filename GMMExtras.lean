module
public import GMM
public import GMMConcentration
public import GMMReferences
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic.Choose

@[expose] public section

section PartSharedBatch
noncomputable section
namespace GMM.VC
open Finset MeasureTheory GMM.Lift GMM.Direction GMM.Bisection

/-- Shared-batch randomized reconstruction. The event E is chosen before
the coordinates and windowed parameters. For each such model the good
direction event S works simultaneously for all batches in E. -/
theorem shared_batch_list {d k n : ℕ} (μ : Measure (Point d)) [IsProbabilityMeasure μ]
    (ρ : Measure (Point d)) [ρ.IsAddHaarMeasure]
    {B w C ξ : ℝ} (hd : 0 < d) (hk : 0 < k) (hw : 0 < w) (hw' : w ≤ 1)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hB : 2000000*(d:ℝ)*k ≤ B) (hC : 10^10 ≤ C)
    (hn : C * ((d:ℝ)^2 + Real.log (1/ξ)) * B^(6120*k) / w^2 ≤ n)
    {O : (ℕ → ℝ) → Box (Axes k) → Bool} (hO : ∀ M, Valid (problem k d B w M) (O M)) :
    ∃ E : Set (Fin n → Point d), MeasurableSet E ∧
      1 - ξ ≤ (Measure.pi fun _ : Fin n => μ).real E ∧
      ∀ (T : Coordinates d) (m : Fin k → Point d) (V : Fin k → Mat (Fin d)) (u : Fin k → ℝ),
      WindowModel μ T B m V u →
      ∃ S : Set (Point d), MeasurableSet S ∧ 1 - (B^12)⁻¹ ≤ (uniformCube ρ).real S ∧
      ∀ g ∈ S, ∀ z ∈ E,
        (bisectList k B w g (observed T B z) O).card ≤ 10*k*d^2 ∧
        Represents m V u B w (bisectList k B w g (observed T B z) O) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hb : 16*(d:ℝ)*k ≤ B := by nlinarith
  obtain ⟨E,hE,hE',ha⟩ := uniform_moments μ hd hk hξ hξ' hw hb hC hn
  refine ⟨E,hE,hE',?_⟩
  intro T m V u hmodel
  obtain ⟨S,hS,hS',hg⟩ := empirical_oracle_list ρ hO hmodel (by nlinarith)
    hk hd (by nlinarith) (by nlinarith) hw hw' n
  exact ⟨S,hS,hS',fun g hgs z hz => hg g hgs z (ha z hz)⟩

end GMM.VC
end
#print axioms GMM.VC.shared_batch_list
end PartSharedBatch

section PartVCMajority
/-! Boosting with the exact repetition count used in local reconstruction. -/
noncomputable section
namespace GMM.VC
open MeasureTheory Finset

def repetitions (w : ℝ) : ℕ := 3 + 2 * ⌈Real.logb 2 (1/w)⌉₊

private theorem vote_cost {B w : ℝ} (hB : 2 ≤ B) (hw : 0 < w) (m : ℕ)
    (hm : 1/w ≤ 2^m) :
    (2:ℝ)^(3+2*m) * ((B^12)⁻¹)^(m+2) ≤ w^3 / B^15 := by
  have hb : 1 ≤ B := by linarith
  have hb' : 0 < B := by linarith
  have ha : 1 ≤ w*2^m := by rw [mul_comm]; exact (div_le_iff₀ hw).mp hm
  have he : (2:ℝ)^(3+2*m) * B^15 * (2^m)^3 ≤ B^(12*(m+2)) := by
    calc
      _ ≤ B^(3+2*m) * B^15 * (B^m)^3 := by gcongr
      _ = B^(3+2*m+15+m*3) := by rw [← pow_mul,← pow_add,← pow_add]
      _ ≤ _ := pow_le_pow_right₀ hb (by omega)
  rw [inv_pow,← pow_mul,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (2^m)^3 by positivity)
  refine he.trans ?_
  rw [mul_right_comm,← mul_pow]
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha)

private def rectangle {n : ℕ} {X : Type*} (S : Set X) (t : Finset (Fin n)) :
    Set (Fin n → X) := {z | ∀ i ∈ t, z i ∉ S}

private theorem rectangle_measurable {n : ℕ} {X : Type*} [MeasurableSpace X]
    {S : Set X} (hS : MeasurableSet S) (t : Finset (Fin n)) :
    MeasurableSet (rectangle S t) := by
  have h : rectangle S t = ⋂ i ∈ t, (fun z : Fin n → X => z i) ⁻¹' Sᶜ := by
    ext z; simp [rectangle]
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    hS.compl.preimage (measurable_pi_apply i)

private theorem rectangle_prob {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (S : Set X) (t : Finset (Fin n)) :
    (Measure.pi fun _ : Fin n => μ).real (rectangle S t) = (μ.real Sᶜ)^t.card := by
  have h : rectangle S t = Set.univ.pi (fun i => if i ∈ t then Sᶜ else Set.univ) := by
    ext z
    simp [rectangle,Set.mem_pi]
  rw [h,Measure.real,Measure.pi_pi]
  have he (i : Fin n) : μ (if i ∈ t then Sᶜ else Set.univ) =
      if i ∈ t then μ Sᶜ else 1 := by split <;> simp
  simp_rw [he]
  rw [prod_ite_mem,inter_eq_right.mpr (subset_univ t),prod_const,ENNReal.toReal_pow]
  rfl

theorem majority {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {S : Set X} (hS : MeasurableSet S)
    {B w : ℝ} (hB : 2 ≤ B) (hw : 0 < w) (hp : 1 - (B^12)⁻¹ ≤ μ.real S) :
    ∃ bad : Set (Fin (repetitions w) → X), MeasurableSet bad ∧
      (Measure.pi fun _ : Fin (repetitions w) => μ).real bad ≤ w^3/B^15 ∧
      ∀ z ∉ bad, ∃ good : Finset (Fin (repetitions w)), repetitions w < 2*good.card ∧
        ∀ i ∈ good, z i ∈ S := by
  classical
  let m := ⌈Real.logb 2 (1/w)⌉₊
  have hm : 1/w ≤ 2^m := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp (Nat.le_ceil _)
  let N := repetitions w
  have hN : N = 3 + 2*m := rfl
  let U := univ.filter fun t : Finset (Fin N) => m+2 ≤ t.card
  let P := Measure.pi fun _ : Fin N => μ
  have hb : 1 ≤ B := by linarith
  have hfail : μ.real Sᶜ ≤ (B^12)⁻¹ := by
    rw [measureReal_compl hS,show μ.real Set.univ = 1 by simp]; linarith
  have hc : U.card ≤ 2^N := by
    simpa only [Fintype.card_finset,Fintype.card_fin] using card_le_univ U
  refine ⟨⋃ t ∈ U,rectangle S t,MeasurableSet.iUnion fun t =>
    MeasurableSet.iUnion fun _ => rectangle_measurable hS t,?_,?_⟩
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ _t ∈ U, ((B^12)⁻¹)^(m+2) := by
        apply sum_le_sum
        intro t ht
        rw [rectangle_prob]
        exact (pow_le_pow_left₀ measureReal_nonneg hfail _).trans
          (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hb))
            (mem_filter.mp ht).2)
      _ = (U.card:ℝ) * ((B^12)⁻¹)^(m+2) := by simp
      _ ≤ (2:ℝ)^N * ((B^12)⁻¹)^(m+2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ ≤ _ := vote_cost hB hw m hm
  · intro z hz
    let T := univ.filter fun i => z i ∉ S
    have ht : T.card < m+2 := by
      by_contra! hn
      apply hz
      exact Set.mem_iUnion.mpr ⟨T,Set.mem_iUnion.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hn⟩,fun _ hi => (mem_filter.mp hi).2⟩⟩
    refine ⟨univ.filter fun i => z i ∈ S,?_,fun _ hi => (mem_filter.mp hi).2⟩
    have hh : (univ.filter fun i => z i ∈ S).card + T.card = N := by
      rw [show N = (univ : Finset (Fin N)).card by simp]
      exact card_filter_add_card_filter_not _
    change N < _
    omega

end GMM.VC
end
#print axioms GMM.VC.majority
end PartVCMajority

section PartVCBoost
noncomputable section
namespace GMM.VC
open Finset MeasureTheory GMM.Lift GMM.Direction GMM.Bisection

/-- Exact majority guarantee after independent repetitions on the same
batch. The exceptional set of direction tuples is measurable and can
be chosen independently of the particular accurate batch. -/
theorem boosted_oracle_list {d k n : ℕ} (ρ : Measure (Point d)) [ρ.IsAddHaarMeasure]
    {μ : Measure (Point d)} {T : Coordinates d} {B w : ℝ}
    {m : Fin k → Point d} {V : Fin k → Mat (Fin d)} {u : Fin k → ℝ}
    {O : (ℕ → ℝ) → Box (Axes k) → Bool}
    (hO : ∀ M, Valid (problem k d B w M) (O M))
    (h : WindowModel μ T B m V u) (hB : 100 ≤ B) (hk : 1 ≤ k)
    (hd : 1 ≤ d) (hdB : (d:ℝ) ≤ B) (hkB : 2000000*(k:ℝ) ≤ B)
    (hw : 0 < w) (hw' : w ≤ 1) :
    ∃ bad : Set (Fin (repetitions w) → Point d), MeasurableSet bad ∧
      (Measure.pi fun _ : Fin (repetitions w) => uniformCube ρ).real bad ≤ w^3/B^15 ∧
      ∀ g ∉ bad, ∃ good : Finset (Fin (repetitions w)), repetitions w < 2*good.card ∧
        ∀ i ∈ good, ∀ z : Fin n → Point d, GMM.VC.Accurate k μ B w z →
        (bisectList k B w (g i) (observed T B z) O).card ≤ 10*k*d^2 ∧
        Represents m V u B w (bisectList k B w (g i) (observed T B z) O) := by
  have : NeZero d := ⟨by omega⟩
  have _ := probability_cube ρ
  obtain ⟨S,hS,hp,hg⟩ := empirical_oracle_list ρ hO h hB hk hd hdB hkB hw hw' n
  obtain ⟨bad,hm,hbad,hgood⟩ := majority (uniformCube ρ) hS (by linarith : 2 ≤ B) hw hp
  refine ⟨bad,hm,hbad,?_⟩
  intro g hgb
  obtain ⟨good,hmajor,hmem⟩ := hgood g hgb
  exact ⟨good,hmajor,fun i hi => hg _ (hmem i hi)⟩

end GMM.VC
end
#print axioms GMM.VC.boosted_oracle_list
end PartVCBoost

section PartBisectCost
noncomputable section
namespace GMM.Bisection

/-! Exact record of the feasibility queries in one sweep and over all rounds.
Agreeing with the answers on the recorded boxes suffices to reproduce the
same scalar output. -/

variable {ι : Type*} [DecidableEq ι]
  {O Q : Box ι → Bool} {b : Box ι}

def queries (O : Box ι → Bool) : List ι → Box ι → List (Box ι)
  | [], _ => []
  | i :: L, b => low b i :: queries O L (step O b i)

theorem queries_length (O : Box ι → Bool) (L : List ι) (b : Box ι) :
    (queries O L b).length = L.length := by
  induction L generalizing b with
  | nil => rfl
  | cons i L ih => simp [queries,ih]

theorem replay_sweep (L : List ι) (h : ∀ c ∈ queries O L b, O c = Q c) :
    sweep O L b = sweep Q L b := by
  induction L generalizing b with
  | nil => rfl
  | cons i L ih =>
    have hs : step O b i = step Q b i := by
      unfold step
      rw [h (low b i) (by simp [queries])]
    rw [sweep,sweep,← hs]
    exact ih fun c hc => h c (by simp [queries,hc])

variable [Fintype ι]

def history (O : Box ι → Bool) (b : Box ι) : ℕ → List (Box ι)
  | 0 => []
  | n+1 => history O b n ++ queries O Finset.univ.toList (refineBox O b n)

theorem history_length (O : Box ι → Bool) (b : Box ι) (n : ℕ) :
    (history O b n).length = (Finset.univ : Finset ι).toList.length * n := by
  induction n with
  | zero => simp [history]
  | succ n ih => rw [history,List.length_append,ih,queries_length,Nat.mul_succ]

theorem replay {n : ℕ} (h : ∀ c ∈ history O b n, O c = Q c) :
    refineBox O b n = refineBox Q b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hr := ih fun c hc => h c (by simp [history,hc])
    rw [refineBox,refineBox,← hr]
    exact replay_sweep _ fun c hc => h c (by simp [history,hc])

end GMM.Bisection

namespace GMM.Direction
open GMM.Bisection GMM.MomentMesh

theorem search_queries {k d : ℕ} {B τ : ℝ} (O : Box (Axes k) → Bool)
    (hz : 1 ≤ B / τ) :
    ∃ L : List (Box (Axes k)),
      (L.length : ℝ) ≤ 3*(k:ℝ)*(4100*(k:ℝ)*Real.log (B/τ) / Real.log 2 + 1) ∧
      ∀ Q : Box (Axes k) → Bool, (∀ c ∈ L, O c = Q c) →
        search k d B τ O = search k d B τ Q := by
  refine ⟨history O (domain k d B τ) (rounds k (B/τ)),?_,?_⟩
  · rw [history_length,Nat.cast_mul]
    exact query_count k (B/τ) hz
  intro Q h
  unfold search
  rw [replay h]

#print axioms GMM.Direction.search_queries

end GMM.Direction
end
end PartBisectCost

section PartPolyOracle
noncomputable section
namespace GMM.PolyOracle
open GMM.Direction GMM.Bisection
open GMM.Transport (heat)
open Finset MvPolynomial

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

abbrev Poly (k : ℕ) := MvPolynomial (Axes k) ℝ
abbrev Pt (k : ℕ) := Axes k → ℝ

variable {n m k l r : ℕ} {f g : Pt k → ℝ} {P Q : Pt k → Prop}

def Expr (n : ℕ) (f : Pt k → ℝ) : Prop :=
  ∃ p : Poly k, p.totalDegree ≤ n ∧ ∀ x, eval x p = f x

theorem const (n : ℕ) (c : ℝ) : Expr (k := k) n (fun _ => c) :=
  ⟨C c,by simp,by simp⟩

theorem coord (i : Axes k) (j : ℕ) : Expr j (fun x => x i ^ j) :=
  ⟨(X i)^j,by simp only [totalDegree_X_pow,le_refl],by simp⟩

theorem Expr.mono (h : Expr n f) (hn : n ≤ m) : Expr m f := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,hp.trans hn,he⟩

theorem Expr.mul (h : Expr n f) (h' : Expr m g) : Expr (n+m) (fun x => f x*g x) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,he'⟩ := h'
  exact ⟨p*q,(totalDegree_mul _ _).trans (Nat.add_le_add hp hq),by simp [he,he']⟩

theorem Expr.add (h : Expr n f) (h' : Expr n g) : Expr n (fun x => f x+g x) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,he'⟩ := h'
  exact ⟨p+q,(totalDegree_add _ _).trans (max_le hp hq),by simp [he,he']⟩

theorem Expr.sub (h : Expr n f) (h' : Expr n g) : Expr n (fun x => f x-g x) := by
  have hh : Expr n (fun x => (-1:ℝ)*g x) := ((const 0 (-1)).mul h').mono (by omega)
  simpa [sub_eq_add_neg] using h.add hh

theorem finite {ι : Type*} (s : Finset ι) (F : ι → Pt k → ℝ)
    (h : ∀ i ∈ s, Expr n (F i)) : Expr n (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (k := k) n 0)
  | @insert a s ha ih =>
    have hx := (h a (mem_insert_self _ _)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))
    simpa [ha] using hx

theorem variable_one (i : Axes k) : Expr 1 (fun x => x i) := by
  simpa using coord i 1

theorem heat_term (a : Axes k) (j : ℕ) :
    Expr j (fun x => heat ((decode x).node a.1) j) := by
  refine finite (range (j/2+1)) (fun i (x : Pt k) =>
    ((j.factorial:ℝ) / (i.factorial * ((j-2*i).factorial : ℝ))) *
    (x (a.1,2)/2)^i * x (a.1,1)^(j-2*i)) ?_
  intro i hi
  have := mem_range.mp hi
  let c := (j.factorial:ℝ) / (i.factorial * ((j-2*i).factorial : ℝ))
  have h : Expr i (fun x : Pt k => (x (a.1,2)/2)^i) := by
    have hx := (coord (a.1,2) i).mul (const 0 ((2:ℝ)^i)⁻¹)
    simpa [div_eq_mul_inv,mul_pow,inv_pow] using hx
  exact (((const 0 c).mul h).mul (coord (a.1,1) (j-2*i))).mono (by omega)

theorem moment (j : ℕ) (hj : j ≤ 4*k-2) :
    Expr (4*k+1) (fun x : Pt k =>
      ∑ i, (decode x).weight i * heat ((decode x).node i) j) := by
  refine finite univ (fun i (x : Pt k) => (decode x).weight i * heat ((decode x).node i) j) ?_
  intro i _
  exact ((variable_one (i,0)).mul (heat_term (i,0) j)).mono (by omega)

def System (n l : ℕ) (P : Pt k → Prop) : Prop :=
  ∃ S : Finset (Poly k), S.card ≤ l ∧ (∀ p ∈ S, p.totalDegree ≤ n) ∧
    ∀ x, P x ↔ ∀ p ∈ S, 0 ≤ eval x p

theorem System.mono (h : System n l P) (hl : l ≤ r) : System n r P := by
  obtain ⟨S,hc,h⟩ := h
  exact ⟨S,hc.trans hl,h⟩

theorem System.and (h : System n l P) (h' : System n r Q) :
    System n (l+r) (fun x => P x ∧ Q x) := by
  classical
  obtain ⟨S,hc,hd,he⟩ := h
  obtain ⟨T,hc',hd',he'⟩ := h'
  refine ⟨S ∪ T,(card_union_le _ _).trans (Nat.add_le_add hc hc'),?_,?_⟩
  · intro p hp
    exact (mem_union.mp hp).elim (hd p) (hd' p)
  intro x
  change (P x ∧ Q x) ↔ _
  rw [he,he']
  constructor
  · exact fun h p hp => (mem_union.mp hp).elim (h.1 p) (h.2 p)
  exact fun h => ⟨fun p hp => h p (mem_union_left _ hp),fun p hp => h p (mem_union_right _ hp)⟩

theorem forall_system {ι : Type*} [Fintype ι] {P : ι → Pt k → Prop}
    (h : ∀ i, System n l (P i)) : System n (Fintype.card ι * l) (fun x => ∀ i, P i x) := by
  classical
  unfold System at h
  choose S hc hd he using h
  refine ⟨univ.biUnion S,card_biUnion_le.trans ?_,?_,?_⟩
  · simpa using sum_le_sum (s := univ) (f := fun i => (S i).card) (g := fun _ => l)
      (fun i _ => hc i)
  · intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact hd i p hi
  intro x
  constructor
  · intro hx p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact (he i x).mp (hx i) p hi
  exact fun hx i => (he i x).mpr fun p hp => hx p (mem_biUnion.mpr ⟨i,mem_univ _,hp⟩)

theorem ineq (h : Expr n f) (h' : Expr n g) : System n 1 (fun x => f x ≤ g x) := by
  classical
  obtain ⟨p,hp,he⟩ := h'.sub h
  exact ⟨{p},by simp,by simpa using hp,fun x => by simp [he]⟩

theorem absolute (h : Expr n f) (c : ℝ) : System n 2 (fun x => |f x| ≤ c) := by
  simpa only [abs_le] using (ineq (const n (-c)) h).and (ineq h (const n c))

theorem variable_degree (a : Axes k) : Expr (4*k+1) (fun x => x a) :=
  (variable_one a).mono (by omega)

theorem inside_polys (b : Box (Axes k)) :
    System (4*k+1) (6*k) (Inside b) := by
  have h := forall_system (P := fun a x => b.lo a ≤ x a ∧ x a ≤ b.hi a)
    (fun a => (ineq (const _ (b.lo a)) (variable_degree a)).and
      (ineq (variable_degree a) (const _ (b.hi a))))
  refine h.mono ?_
  simp [Axes]
  omega

theorem moment_polys (k : ℕ) (B τ : ℝ) (M : ℕ → ℝ) :
    System (4*k+1) (8*k+2) (fun x : Pt k => ∀ j ≤ 4*k-2,
      |(∑ i, (decode x).weight i * heat ((decode x).node i) j) - M j| ≤ (τ/B^(3000*k))/4) := by
  let P := fun j (x : Pt k) =>
    |(∑ i, (decode x).weight i * heat ((decode x).node i) j) - M j| ≤ (τ/B^(3000*k))/4
  have h (j : Fin (4*k-2+1)) : System (4*k+1) 2 (P j.val) :=
    absolute ((moment j.val (Nat.le_of_lt_succ j.isLt)).sub (const _ (M j.val))) _
  obtain ⟨S,hc,hd,he⟩ := forall_system h
  refine ⟨S,?_,hd,?_⟩
  · rw [Fintype.card_fin] at hc
    omega
  intro x
  rw [← he]
  exact ⟨fun hh j => hh j (Nat.le_of_lt_succ j.isLt),
    fun hh j hj => hh ⟨j,Nat.lt_succ_of_le hj⟩⟩

theorem constraint_polys (k d : ℕ) (B τ : ℝ) (M : ℕ → ℝ) :
    System (4*k+1) (13*k+3) (problem k d B τ M) := by
  have hw (i : Fin k) : System (4*k+1) 1 (fun x : Pt k => 0 ≤ (decode x).weight i) :=
    ineq (const _ 0) (variable_degree (i,0))
  have hs : System (4*k+1) 1 (fun x : Pt k => ∑ i, (decode x).weight i ≤ 1) :=
    ineq (finite univ (fun i (x : Pt k) => x (i,0)) (fun i _ => variable_degree (i,0))) (const _ 1)
  have hm (i : Fin k) : System (4*k+1) 2
      (fun x : Pt k => |((decode x).node i).1| ≤ 3 * Real.sqrt d * (B^30 / τ)) :=
    absolute (variable_degree (i,1)) _
  have hv (i : Fin k) : System (4*k+1) 2
      (fun x : Pt k => 0 ≤ ((decode x).node i).2 ∧ ((decode x).node i).2 ≤ 9*(d:ℝ)*B^20) :=
    (ineq (const _ 0) (variable_degree (i,2))).and (ineq (variable_degree (i,2)) (const _ _))
  refine ((forall_system hw).and (hs.and ((forall_system hm).and
    ((forall_system hv).and (moment_polys k B τ M))))).mono ?_
  rw [Fintype.card_fin]
  omega

/-- Every Boolean oracle query asks for feasibility of a conjunction
of at most 19k+3 real polynomial inequalities in exactly 3k variables,
of total degree at most 4k+1. This includes the shrinking box. -/
theorem polynomial_query (k d : ℕ) (B τ : ℝ) (M : ℕ → ℝ) (b : Box (Axes k)) :
    Fintype.card (Axes k) = 3*k ∧
    ∃ S : Finset (Poly k), S.card ≤ 19*k+3 ∧
      (∀ p ∈ S, p.totalDegree ≤ 4*k+1) ∧
      (Feasible (problem k d B τ M) b ↔ ∃ x : Pt k, ∀ p ∈ S, 0 ≤ eval x p) := by
  obtain ⟨S,hc,hd,he⟩ := (constraint_polys k d B τ M).and (inside_polys b)
  exact ⟨by simp [Axes,Nat.mul_comm],S,by omega,hd,exists_congr he⟩

#print axioms GMM.PolyOracle.polynomial_query

/-- Compilation from real polynomial feasibility to the Boolean test
used in the bisection implementation. -/
theorem solver_of_polynomial_decisions
    (d : ℕ) (B τ : ℝ) (solve : Finset (Poly k) → Bool)
    (ok : ∀ S : Finset (Poly k), S.card ≤ 19*k+3 → (∀ p ∈ S, p.totalDegree ≤ 4*k+1) →
      (solve S = true ↔ ∃ x : Pt k, ∀ p ∈ S, 0 ≤ eval x p)) :
    ∃ O : (ℕ → ℝ) → Box (Axes k) → Bool, ∀ M, Valid (problem k d B τ M) (O M) := by
  have h := fun M b => (polynomial_query k d B τ M b).2
  choose S hc hd he using h
  refine ⟨fun M b => solve (S M b), fun M b => ?_⟩
  exact (ok _ (hc M b) (hd M b)).trans (he M b).symm

#print axioms GMM.PolyOracle.solver_of_polynomial_decisions

end GMM.PolyOracle
end
end PartPolyOracle

section PartProjectionLaw
noncomputable section
namespace GMM.Direction
open GMM.Lift MeasureTheory ProbabilityTheory Finset
open GMM.Transport (heat gaussian_moment)

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {I : Type*} [Fintype I] {k : ℕ} {m : Fin k → Vec I}
  {V : Fin k → Mat I} {u : Fin k → ℝ}

def projection (v : Vec I) : StrongDual ℝ (Vec I) :=
  ∑ i, v i • (ContinuousLinearMap.proj i : StrongDual ℝ (Vec I))

theorem projection_apply (v x : Vec I) :
    projection v x = ∑ i, v i * x i := by
  simp [projection]

def components (ν : Fin k → Measure (Vec I)) (u : Fin k → ℝ) : Measure (Vec I) :=
  ∑ a, ENNReal.ofReal (u a) • ν a

/-- Means are specified on coordinate functions. The covariance matrix is
specified by its quadratic form on all real linear functionals. -/
structure Parameters (ν : Fin k → Measure (Vec I)) (m : Fin k → Vec I)
    (V : Fin k → Mat I) : Prop where
  means : ∀ a i, (∫ x, x i ∂ν a) = m a i
  covariances : ∀ a v, ProbabilityTheory.variance (projection v) (ν a) = bil (V a) v v

variable {ν : Fin k → Measure (Vec I)} [∀ a, IsGaussian (ν a)]

theorem projection_gaussian (h : Parameters ν m V) (a : Fin k) (v : Vec I) :
    Measure.map (projection v) (ν a) =
      gaussianReal (proj m V v a).1 (proj m V v a).2.toNNReal := by
  have hmean : (∫ x, projection v x ∂ν a) = ∑ i, v i * m a i := by
    simp_rw [projection_apply]
    rw [integral_finsetSum]
    · exact sum_congr rfl (fun i _ => by rw [integral_const_mul,h.means])
    intro i _
    exact (IsGaussian.integrable_dual (μ := ν a)
      (ContinuousLinearMap.proj i : StrongDual ℝ (Vec I))).const_mul (v i)
  rw [IsGaussian.map_eq_gaussianReal,hmean,h.covariances]
  rfl

theorem projection_integrable (h : Parameters ν m V) (a : Fin k) (v : Vec I) (j : ℕ) :
    Integrable (fun x => (projection v x)^j) (ν a) := by
  have hm : Measurable (fun y : ℝ => y ^ j) := measurable_id.pow_const _
  apply (integrable_map_measure hm.aestronglyMeasurable (projection v).measurable.aemeasurable).mp
  rw [projection_gaussian h]
  refine integrable_pow_of_mem_interior_integrableExpSet (X := id) ?_ j
  rw [integrableExpSet_id_gaussianReal, interior_univ]
  exact Set.mem_univ 0

theorem projection_moments (h : Parameters ν m V) (hu : ∀ a, 0 ≤ u a)
    (v : Vec I) (j : ℕ) :
    (∫ x, (projection v x)^j ∂components ν u) =
      ∑ a, u a * heat (proj m V v a) j := by
  have hm : Measurable (fun y : ℝ => y^j) := measurable_id.pow_const _
  have hf (a : Fin k) (_ : a ∈ univ) :
      Integrable (fun x => (projection v x)^j) (ENNReal.ofReal (u a) • ν a) :=
    (projection_integrable h a v j).smul_measure ENNReal.ofReal_ne_top
  rw [components,integral_finsetSum_measure hf]
  refine sum_congr rfl fun a _ => ?_
  have hp : 0 ≤ (proj m V v a).2 := by
    change 0 ≤ bil (V a) v v
    rw [← h.covariances]
    exact ENNReal.toReal_nonneg
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hu a),
    ← integral_map (projection v).measurable.aemeasurable hm.aestronglyMeasurable,
    projection_gaussian h,gaussian_moment,Real.coe_toNNReal _ hp]

#print axioms GMM.Direction.projection_moments

end GMM.Direction
end
end PartProjectionLaw

section PartProjectionLink
noncomputable section
namespace GMM.VC
open GMM.Direction GMM.Lift MeasureTheory ProbabilityTheory

variable {d k : ℕ} {B : ℝ} {μ : Measure (Point d)} {T : Coordinates d}
  {m : Fin k → Point d} {V : Fin k → Mat (Fin d)} {u : Fin k → ℝ}
  {ν : Fin k → Measure (Point d)} [∀ a, IsGaussian (ν a)]

theorem affine_measurable (T : Coordinates d) : Measurable (affine T) := by
  apply Measurable.of_eval
  intro i
  simp_rw [affine_eq]
  exact measurable_const.add (Finset.measurable_fun_sum _
    fun j _ => measurable_const.mul (measurable_pi_apply j))

/-- The actual population moments in the VC estimate coincide with
the heat moments as soon as the windowed pushforward has the Gaussian
mixture law. There are no assumptions on the moments themselves. -/
theorem projected_of_window (h : Parameters ν m V) (hu : ∀ a, 0 ≤ u a)
    (hlaw : Measure.map (affine T)
      (μ.withDensity fun x => ENNReal.ofReal (Real.exp (-energy T (B^10) x))) =
        components ν u) :
    Projected μ T B m V u := by
  intro v _ j _
  have ht := projection_moments h hu v j
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (-energy T (B^10) x))) :=
    (measurable_energy T (B^10)).neg.exp.ennreal_ofReal
  have hf : ∀ᵐ x ∂μ, ENNReal.ofReal (Real.exp (-energy T (B^10) x)) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hp := ((projection v).measurable.pow_const j).aestronglyMeasurable
    (μ := Measure.map (affine T)
      (μ.withDensity fun x => ENNReal.ofReal (Real.exp (-energy T (B^10) x))))
  rw [← hlaw,integral_map (affine_measurable T).aemeasurable hp,
    integral_withDensity_eq_integral_toReal_smul hm hf] at ht
  simpa only [windowed,score,dotProduct,projection_apply,smul_eq_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] using ht

#print axioms GMM.VC.projected_of_window

theorem projected_mass [IsProbabilityMeasure μ] (h : Projected μ T B m V u) :
    ∑ a, u a ≤ 1 := by
  have h0 : nrm (0 : Point d) ≤ 3 * Real.sqrt d := by
    have h : nrm (0 : Point d) = 0 := by simp [nrm]
    rw [h]
    positivity
  have hh := h 0 h0 0 (Nat.zero_le _)
  have hsum : (∫ x, Real.exp (-energy T (B^10) x) ∂μ) = ∑ a, u a := by
    simpa [windowed,GMM.Transport.heat] using hh
  rw [← hsum]
  have hle (x : Point d) : Real.exp (-energy T (B^10) x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (energy_nonneg _ _ _))
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall
    (fun _ => (Real.exp_pos _).le)) (integrable_const (1:ℝ)) (Filter.Eventually.of_forall hle)).trans ?_
  simp

theorem model_of_window [IsProbabilityMeasure μ]
    (h : Parameters ν m V) (hu : ∀ a, 0 ≤ u a)
    (hlaw : Measure.map (affine T)
      (μ.withDensity fun x => ENNReal.ofReal (Real.exp (-energy T (B^10) x))) =
        components ν u)
    (hdamp : ∀ a, u a ≤ Real.exp (-(nrm (m a)^2 / (2*B^20))))
    (hsym : ∀ a, Sym (V a)) (hcap : ∀ a x, bil (V a) x x ≤ nrm x^2 * B^20) :
    WindowModel μ T B m V u := by
  have hh := projected_of_window h hu hlaw
  refine ⟨hh,hu,projected_mass hh,hdamp,hsym,?_,hcap⟩
  intro a v
  rw [← h.covariances]
  exact ENNReal.toReal_nonneg

#print axioms GMM.VC.model_of_window

end GMM.VC
end
end PartProjectionLink

section PartMatrixWindow
noncomputable section
namespace GMM.Window
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ
local notation "Vec" => I → ℝ

/-- The real multivariate normal density in the original coordinates. -/
def matrixDensity (m : Vec) (S : Mat) (x : Vec) : ℝ :=
  Real.exp (-((x-m) ⬝ᵥ (S⁻¹ *ᵥ (x-m))) / 2) /
    Real.sqrt ((2*Real.pi)^(Fintype.card I) * S.det)

def contraction (r : ℝ) (S : Mat) : Mat := (1 + r⁻¹ • S)⁻¹

omit [DecidableEq I] in
private theorem symmetric_dot {B : Mat} (hB : B.PosDef) (x y : Vec) :
    x ⬝ᵥ (B *ᵥ y) = (B *ᵥ x) ⬝ᵥ y := by
  have he : Bᵀ = B := by simpa using hB.isHermitian.eq
  rw [dotProduct_mulVec,← mulVec_transpose,he]

omit [DecidableEq I] in
private theorem expand_quad {B : Mat} (hB : B.PosDef) (x m : Vec) :
    (x-m) ⬝ᵥ (B *ᵥ (x-m)) =
      x ⬝ᵥ (B *ᵥ x) - 2 * (x ⬝ᵥ (B *ᵥ m)) + m ⬝ᵥ (B *ᵥ m) := by
  have he : m ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (B *ᵥ m) := by
    rw [symmetric_dot hB m x, dotProduct_comm]
  rw [mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,he]
  ring

private theorem bump_dot (B : Mat) (u : ℝ) (x y : Vec) :
    x ⬝ᵥ ((B + u • (1:Mat)) *ᵥ y) =
      x ⬝ᵥ (B *ᵥ y) + u * (x ⬝ᵥ y) := by
  rw [add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]

/-- The updated covariance is positive definite, with precision obtained
by adding r⁻¹ times the identity. No commutativity between available
matrix estimates is required. -/
theorem contraction_spec {S : Mat} {r : ℝ} (hS : S.PosDef) (hr : 0 < r) :
    let A := contraction r S
    A.PosDef ∧ (S*A).PosDef ∧ (S*A)⁻¹ = S⁻¹ + r⁻¹ • (1:Mat) ∧
      (S⁻¹ + r⁻¹ • (1:Mat))*A = S⁻¹ ∧
      (1 + r⁻¹ • S)*A = 1 ∧ A*(1 + r⁻¹ • S) = 1 := by
  let A := contraction r S
  let G := S⁻¹ + r⁻¹ • (1:Mat)
  have hI : (1:Mat).PosDef := PosDef.one
  have hW : (1 + r⁻¹ • S).PosDef := hI.add (hS.smul (inv_pos.mpr hr))
  have hG : G.PosDef := hS.inv.add (hI.smul (inv_pos.mpr hr))
  have hSinv : S⁻¹*S = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hright : (1 + r⁻¹ • S)*A = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hW.det_pos.ne')
  have hleft : A*(1 + r⁻¹ • S) = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hW.det_pos.ne')
  have hprec : G * (S*A) = 1 := by
    unfold G
    rw [← mul_assoc,add_mul,hSinv,Matrix.smul_mul,one_mul,hright]
  have hm : G*A = S⁻¹ := by
    have hh : G = S⁻¹*(1 + r⁻¹ • S) := by
      unfold G
      rw [mul_add,mul_one,Matrix.mul_smul,hSinv]
    rw [hh,mul_assoc,hright,mul_one]
  have ht : S*A = G⁻¹ := (Matrix.inv_eq_right_inv hprec).symm
  exact ⟨hW.inv,ht.symm ▸ hG.inv,Matrix.inv_eq_left_inv hprec,hm,hright,hleft⟩

/-- Completion of the square in the original, potentially correlated,
coordinates. -/
theorem complete_matrix {S : Mat} {r : ℝ} (hS : S.PosDef) (hr : 0 < r)
    (x m : Vec) :
    let A := contraction r S
    (x-m) ⬝ᵥ (S⁻¹ *ᵥ (x-m)) + r⁻¹ * (x ⬝ᵥ x) =
      (x-A *ᵥ m) ⬝ᵥ ((S*A)⁻¹ *ᵥ (x-A *ᵥ m)) + r⁻¹ * (m ⬝ᵥ (A *ᵥ m)) := by
  let A := contraction r S
  let G := S⁻¹ + r⁻¹ • (1:Mat)
  obtain ⟨_,hT,hP,hA,_,_⟩ := contraction_spec hS hr
  have hm : G *ᵥ (A *ᵥ m) = S⁻¹ *ᵥ m := by rw [mulVec_mulVec,hA]
  have hc : (A *ᵥ m) ⬝ᵥ (S⁻¹ *ᵥ m) + r⁻¹ * (m ⬝ᵥ (A *ᵥ m)) =
      m ⬝ᵥ (S⁻¹ *ᵥ m) := by
    calc
      _ = m ⬝ᵥ (G *ᵥ (A *ᵥ m)) := by
        unfold G
        rw [bump_dot,symmetric_dot hS.inv m _,dotProduct_comm (S⁻¹ *ᵥ m)]
      _ = _ := by rw [hm]
  dsimp only
  rw [expand_quad hS.inv,expand_quad hT.inv,hP]
  change _ = x ⬝ᵥ (G *ᵥ x) - 2 * (x ⬝ᵥ (G *ᵥ (A *ᵥ m))) +
    (A *ᵥ m) ⬝ᵥ (G *ᵥ (A *ᵥ m)) + r⁻¹ * (m ⬝ᵥ (A *ᵥ m))
  rw [hm, ← hc]
  unfold G
  rw [bump_dot]
  ring

/-- Exact weighted-density formula for an isotropic Gaussian window
and a Gaussian with arbitrary real positive definite covariance. Here r
is the squared window radius. -/
theorem matrix_identity {S : Mat} {r : ℝ} (hS : S.PosDef) (hr : 0 < r)
    (w : ℝ) (m x : Vec) :
    let A := contraction r S
    w * Real.exp (-(x ⬝ᵥ x)/(2*r)) * matrixDensity m S x =
      (w * Real.sqrt A.det * Real.exp (-(m ⬝ᵥ (A *ᵥ m))/(2*r))) *
        matrixDensity (A *ᵥ m) (S*A) x := by
  let A := contraction r S
  have ha : 0 < A.det := (contraction_spec hS hr).1.det_pos
  have hs := hS.det_pos
  have he : Real.exp (-(x ⬝ᵥ x)/(2*r)) * Real.exp (-((x-m) ⬝ᵥ (S⁻¹ *ᵥ (x-m)))/2) =
      Real.exp (-(m ⬝ᵥ (A *ᵥ m))/(2*r)) *
      Real.exp (-((x-A *ᵥ m) ⬝ᵥ ((S*A)⁻¹ *ᵥ (x-A *ᵥ m)))/2) := by
    rw [← Real.exp_add,← Real.exp_add]
    apply congrArg Real.exp
    have h := complete_matrix hS hr x m
    unfold A
    dsimp only at h
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    linear_combination -h / 2
  change _ = (w * Real.sqrt A.det * Real.exp (-(m ⬝ᵥ (A *ᵥ m))/(2*r))) *
    matrixDensity (A *ᵥ m) (S*A) x
  unfold matrixDensity
  rw [det_mul, ← mul_assoc ((2*Real.pi)^(Fintype.card I)),
    Real.sqrt_mul (show 0 ≤ (2*Real.pi)^(Fintype.card I)*S.det by positivity)]
  have hs' : Real.sqrt A.det ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  rw [mul_div_assoc',mul_div_assoc',mul_assoc w,he]
  field_simp

#print axioms GMM.Window.matrix_identity
end GMM.Window
end
end PartMatrixWindow

section PartWindowMass
noncomputable section
namespace GMM.Window
open Matrix Finset
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ
local notation "Vec" => I → ℝ

private theorem det_trace {S : Mat} (hs : S.PosDef) :
    S.det ≤ Real.exp (S.trace - Fintype.card I) := by
  let e := hs.isHermitian.eigenvalues
  have hd : S.det = ∏ i, e i := by
    simpa [RCLike.ofReal_real_eq_id, e] using hs.isHermitian.det_eq_prod_eigenvalues
  have ht : S.trace = ∑ i, e i := by
    simpa [RCLike.ofReal_real_eq_id, e] using hs.isHermitian.trace_eq_sum_eigenvalues
  rw [hd,ht]
  calc
    _ ≤ ∏ i, Real.exp (e i - 1) := by
      refine prod_le_prod₀ (fun i _ => (hs.eigenvalues_pos i).le) ?_
      intro i _
      simpa using Real.add_one_le_exp (e i - 1)
    _ = _ := by rw [← Real.exp_sum,sum_sub_distrib]; simp

omit [DecidableEq I] in
private theorem dot_nonneg {S : Mat} (hs : S.PosDef) (x : Vec) :
    0 ≤ x ⬝ᵥ (S *ᵥ x) := by
  simpa using hs.posSemidef.dotProduct_mulVec_nonneg x

theorem contraction_bounds {S : Mat} {r : ℝ} (hs : S.PosDef) (hr : 0 < r) (x : Vec) :
    let A := contraction r S
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) ∧
    x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ x ∧
    x ⬝ᵥ ((S*A) *ᵥ x) ≤ r * (x ⬝ᵥ x) := by
  obtain ⟨ha,ht,_,_,hw,_⟩ := contraction_spec hs hr
  let A := contraction r S
  have he : A + r⁻¹ • (S*A) = 1 := by
    rw [add_mul,one_mul,Matrix.smul_mul] at hw
    exact hw
  have hh := congrArg (fun B : Mat => x ⬝ᵥ (B *ᵥ x)) he
  rw [add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,one_mulVec] at hh
  have h₂ := dot_nonneg ht x
  have h₁ := dot_nonneg ha x
  change _ ≤ x ⬝ᵥ (A *ᵥ x) ∧ x ⬝ᵥ (A *ᵥ x) ≤ _ ∧ x ⬝ᵥ ((S*A) *ᵥ x) ≤ _
  refine ⟨?_, ?_, ?_⟩
  · have hh' := congrArg (fun B : Mat => (A *ᵥ x) ⬝ᵥ (B *ᵥ x)) hw
    rw [← mulVec_mulVec,add_mulVec,one_mulVec,smul_mulVec,dotProduct_add,
      dotProduct_smul,smul_eq_mul,one_mulVec,dotProduct_comm (A *ᵥ x) x] at hh'
    exact (le_add_of_nonneg_right
      (mul_nonneg (inv_nonneg.mpr hr.le) (dot_nonneg hs (A *ᵥ x)))).trans_eq hh'
  · exact (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hr.le) h₂)).trans_eq hh
  · rw [mul_comm r, ← div_le_iff₀ hr, div_eq_inv_mul]
    exact (le_add_of_nonneg_left h₁).trans_eq hh

theorem contraction_det {S : Mat} {r : ℝ} (hs : S.PosDef) (hr : 0 < r) :
    Real.exp (-(r⁻¹ * S.trace)) ≤ (contraction r S).det ∧
      (contraction r S).det ≤ 1 := by
  obtain ⟨ha,ht,_,_,hw,_⟩ := contraction_spec hs hr
  have hW : (1 + r⁻¹ • S).PosDef := PosDef.one.add (hs.smul (inv_pos.mpr hr))
  constructor
  · have h := det_trace hW
    rw [trace_add, trace_one, trace_smul, smul_eq_mul,add_sub_cancel_left] at h
    rw [Real.exp_neg,contraction,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact inv_anti₀ hW.det_pos h
  · apply (det_trace ha).trans
    rw [Real.exp_le_one_iff,sub_nonpos]
    rw [add_mul,one_mul,Matrix.smul_mul] at hw
    have he := congrArg Matrix.trace hw
    rw [trace_add,trace_smul,smul_eq_mul,trace_one] at he
    exact (le_add_of_nonneg_right
      (mul_nonneg (inv_nonneg.mpr hr.le) ht.posSemidef.trace_nonneg)).trans_eq he

/-- The reweighting coefficient for a correlated Gaussian is bounded above
by mean damping, and below by the exponential of its original second moment. -/
theorem matrix_mass {S : Mat} {r : ℝ} (hs : S.PosDef) (hr : 0 < r) (m : Vec) :
    let A := contraction r S
    let c := Real.sqrt A.det * Real.exp (-(m ⬝ᵥ (A *ᵥ m))/(2*r))
    Real.exp (-(m ⬝ᵥ m + S.trace)/(2*r)) ≤ c ∧
      c ≤ Real.exp (-((A *ᵥ m) ⬝ᵥ (A *ᵥ m))/(2*r)) := by
  obtain ⟨hl,hu⟩ := contraction_det hs hr
  obtain ⟨ha,hb,_⟩ := contraction_bounds hs hr m
  let A := contraction r S
  have hd : Real.exp (-S.trace/(2*r)) ≤ Real.sqrt A.det := by
    refine le_trans (le_of_eq ?_) (Real.sqrt_le_sqrt hl)
    rw [← Real.sqrt_sq (Real.exp_nonneg (-S.trace/(2*r))), sq, ← Real.exp_add]
    congr 2
    field_simp
    ring
  have hD : Real.sqrt A.det ≤ 1 := by simpa using Real.sqrt_le_sqrt hu
  constructor
  · have he := mul_le_mul_of_nonneg_right hd
      (Real.exp_nonneg (-(m ⬝ᵥ (A *ᵥ m))/(2*r)))
    apply le_trans _ he
    rw [← Real.exp_add,Real.exp_le_exp,← add_div]
    exact div_le_div_of_nonneg_right (by unfold A; linarith) (by positivity)
  · apply (mul_le_of_le_one_left (Real.exp_nonneg _) hD).trans
    rw [Real.exp_le_exp]
    exact div_le_div_of_nonneg_right (neg_le_neg ha) (by positivity)


/-- A bounded second moment contracts and retains at least half the
original component mass whenever the squared radius dominates that moment. -/
theorem matrix_heavy {S : Mat} {r d : ℝ} (hs : S.PosDef) (hr : 0 < r) (m : Vec)
    (hm : m ⬝ᵥ m + S.trace ≤ 8*d) (hd : 8*d ≤ r) :
    let A := contraction r S
    1/2 ≤ Real.sqrt A.det * Real.exp (-(m ⬝ᵥ (A *ᵥ m))/(2*r)) ∧
      (A *ᵥ m) ⬝ᵥ (A *ᵥ m) + (S*A).trace ≤ 8*d := by
  obtain ⟨ha,_,_,_,_,hw⟩ := contraction_spec hs hr
  obtain ⟨hu,hv,_⟩ := contraction_bounds hs hr m
  constructor
  · apply le_trans _ (matrix_mass hs hr m).1
    apply le_trans _ (Real.add_one_le_exp _)
    have hc : -(1/2:ℝ) ≤ -(m ⬝ᵥ m + S.trace)/(2*r) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  · let A := contraction r S
    have hp : (S * A * S).PosSemidef := by
      simpa only [hs.isHermitian.eq] using ha.posSemidef.conjTranspose_mul_mul_same S
    have he : S * A + r⁻¹ • (S * A * S) = S := by
      have he' : S*A*(1+r⁻¹ • S) = S := by unfold A; rw [mul_assoc,hw,mul_one]
      rwa [mul_add,mul_one,Matrix.mul_smul] at he'
    have ht := congrArg Matrix.trace he
    rw [trace_add,trace_smul,smul_eq_mul] at ht
    exact (add_le_add (hu.trans hv) ((le_add_of_nonneg_right
      (mul_nonneg (inv_nonneg.mpr hr.le) hp.trace_nonneg)).trans_eq ht)).trans hm

#print axioms GMM.Window.matrix_heavy

#print axioms GMM.Window.matrix_mass
end GMM.Window
end
end PartWindowMass

section PartWindowProjection
noncomputable section
namespace GMM.VC
open GMM.Lift GMM.Direction GMM.Window MeasureTheory ProbabilityTheory Matrix

set_option maxHeartbeats 800000

variable {d k : ℕ} {B : ℝ} {μ : Measure (Point d)} {T : Coordinates d}
  {m : Fin k → Point d} {S : Fin k → Matrix (Fin d) (Fin d) ℝ} {w : Fin k → ℝ}
  {ν : Fin k → Measure (Point d)} [∀ a, IsGaussian (ν a)]

def newMean (B : ℝ) (m : Point d) (S : Matrix (Fin d) (Fin d) ℝ) : Point d :=
  contraction (B^20) S *ᵥ m

def newCov (B : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) : Mat (Fin d) :=
  fun i j => (S * contraction (B^20) S) i j

def newMass (B w : ℝ) (m : Point d) (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  w * Real.sqrt (contraction (B^20) S).det * Real.exp (-(m ⬝ᵥ newMean B m S)/(2*B^20))

private theorem nrm_as_dot (x : Point d) : nrm x^2 = x ⬝ᵥ x := by
  rw [nrm,Real.sq_sqrt (by positivity)]
  simp [dotProduct,sq]

theorem newCov_sym {s : Matrix (Fin d) (Fin d) ℝ} (hB : 0 < B) (hs : s.PosDef) :
    Sym (newCov B s) := by
  intro i j
  have h := (contraction_spec hs (by positivity : 0 < B^20)).2.1.isHermitian
  simpa [newCov] using h.apply j i

theorem newCov_bound {s : Matrix (Fin d) (Fin d) ℝ} (hB : 0 < B) (hs : s.PosDef)
    (x : Point d) : bil (newCov B s) x x ≤ nrm x^2 * B^20 := by
  rw [nrm_as_dot, mul_comm]
  exact (contraction_bounds hs (by positivity : 0 < B^20) x).2.2

theorem newMass_bound {s : Matrix (Fin d) (Fin d) ℝ} {p : ℝ} (hB : 0 < B)
    (hs : s.PosDef) (hp : p ≤ 1) (x : Point d) :
    newMass B p x s ≤ Real.exp (-(nrm (newMean B x s)^2 / (2*B^20))) := by
  rw [nrm_as_dot,← neg_div,newMass,mul_assoc]
  refine (mul_le_of_le_one_left (by positivity) hp).trans ?_
  exact (matrix_mass hs (by positivity : 0 < B^20) x).2

/-- Combine the correlated Gaussian matrix identities and the induced
window law with the exact population moment formula. -/
theorem model_of_matrix [IsProbabilityMeasure μ]
    (hB : 0 < B) (hs : ∀ a, (S a).PosDef) (hw : ∀ a, 0 ≤ w a ∧ w a ≤ 1)
    (h : Parameters ν (fun a => newMean B (m a) (S a)) (fun a => newCov B (S a)))
    (hlaw : Measure.map (affine T)
      (μ.withDensity fun x => ENNReal.ofReal (Real.exp (-energy T (B^10) x))) =
        components ν (fun a => newMass B (w a) (m a) (S a))) :
    WindowModel μ T B (fun a => newMean B (m a) (S a)) (fun a => newCov B (S a))
      (fun a => newMass B (w a) (m a) (S a)) := by
  refine model_of_window h ?_ hlaw
    (fun a => newMass_bound hB (hs a) (hw a).2 _)
    (fun a => newCov_sym hB (hs a)) (fun a => newCov_bound hB (hs a))
  intro a
  unfold newMass
  exact mul_nonneg (mul_nonneg (hw a).1 (Real.sqrt_nonneg _)) (Real.exp_pos _).le

#print axioms GMM.VC.model_of_matrix

end GMM.VC
end
end PartWindowProjection

section PartWindowWeighted
noncomputable section
namespace GMM.VC
open GMM.Direction GMM.Window MeasureTheory ProbabilityTheory Matrix Finset

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d k : ℕ} {B : ℝ} {μ : Measure (Point d)} {T : Coordinates d}
  {m : Fin k → Point d} {S : Fin k → Matrix (Fin d) (Fin d) ℝ} {w : Fin k → ℝ}

def matrixLaw (m : Point d) (S : Matrix (Fin d) (Fin d) ℝ) : Measure (Point d) :=
  volume.withDensity (fun x => ENNReal.ofReal (matrixDensity m S x))

def factor (B : ℝ) (x : Point d) :=
  ENNReal.ofReal (Real.exp (-(x ⬝ᵥ x)/(2*B^20)))

theorem factor_meas (B : ℝ) : Measurable (factor (d := d) B) := by
  unfold factor dotProduct
  fun_prop

theorem matrix_meas (m : Point d) (S : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (fun x => ENNReal.ofReal (matrixDensity m S x)) := by
  unfold matrixDensity Matrix.mulVec dotProduct
  fun_prop

theorem push_window (μ : Measure (Point d)) (T : Coordinates d) (B : ℝ) :
    Measure.map (affine T)
      (μ.withDensity fun x => ENNReal.ofReal (Real.exp (-energy T (B^10) x))) =
      (Measure.map (affine T) μ).withDensity (factor B) := by
  have he : (fun x => ENNReal.ofReal (Real.exp (-energy T (B^10) x))) =
      (fun x => factor B (affine T x)) := by
    funext x
    simp only [factor,energy,neg_div,dotProduct,← sq,← pow_mul]
  ext A hA
  have hm := affine_measurable T
  rw [he,Measure.map_apply hm hA,withDensity_apply _ (hm hA),withDensity_apply _ hA,
    setLIntegral_map hA (factor_meas B) hm]

theorem weight_one {s : Matrix (Fin d) (Fin d) ℝ} {p : ℝ} (hB : 0 < B)
    (hs : s.PosDef) (hp : 0 ≤ p) (m : Point d) :
    (ENNReal.ofReal p • matrixLaw m s).withDensity (factor B) =
      ENNReal.ofReal (newMass B p m s) • matrixLaw (newMean B m s) (s * contraction (B^20) s) := by
  have hnew : 0 ≤ newMass B p m s := by unfold newMass; positivity
  rw [matrixLaw, matrixLaw,withDensity_smul_measure,
    ← withDensity_mul volume (matrix_meas _ _) (factor_meas B)]
  ext A hA
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,withDensity_apply _ hA,
    withDensity_apply _ hA,← lintegral_const_mul _ ((matrix_meas _ _).mul (factor_meas B)),
    ← lintegral_const_mul _ (matrix_meas _ _)]
  refine lintegral_congr (fun x => ?_)
  have h := matrix_identity hs (by positivity : 0 < B^20) p m x
  have hf : 0 ≤ matrixDensity m s x := by unfold matrixDensity; positivity
  simp only [Pi.mul_apply,factor,← ENNReal.ofReal_mul hf,← ENNReal.ofReal_mul hp,
    ← ENNReal.ofReal_mul hnew]
  rw [mul_comm (matrixDensity m s x),← mul_assoc]
  exact congrArg ENNReal.ofReal h

theorem weighted_pushforward (hB : 0 < B) (hs : ∀ a, (S a).PosDef)
    (hw : ∀ a, 0 ≤ w a)
    (hμ : Measure.map (affine T) μ = components (fun a => matrixLaw (m a) (S a)) w) :
    Measure.map (affine T)
      (μ.withDensity fun x => ENNReal.ofReal (Real.exp (-energy T (B^10) x))) =
      components (fun a => matrixLaw (newMean B (m a) (S a)) (S a * contraction (B^20) (S a)))
        (fun a => newMass B (w a) (m a) (S a)) := by
  rw [push_window,hμ]
  unfold components
  generalize (univ : Finset (Fin k)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha,withDensity_add_measure,ih,weight_one hB (hs a) (hw a)]

#print axioms GMM.VC.weighted_pushforward

/-- Equivalent parameter inputs stated in the original affine coordinates.
The density and Gaussian parameters of the new components are identified
separately so the component law can be supplied in any representation. -/
theorem model_from_affine_density [IsProbabilityMeasure μ]
    {ν : Fin k → Measure (Point d)} [∀ a, IsGaussian (ν a)]
    (hB : 0 < B) (hs : ∀ a, (S a).PosDef) (hw : ∀ a, 0 ≤ w a ∧ w a ≤ 1)
    (hμ : Measure.map (affine T) μ = components (fun a => matrixLaw (m a) (S a)) w)
    (hν : ∀ a, ν a =
      matrixLaw (newMean B (m a) (S a)) (S a * contraction (B^20) (S a)))
    (h : Parameters ν (fun a => newMean B (m a) (S a)) (fun a => newCov B (S a))) :
    WindowModel μ T B (fun a => newMean B (m a) (S a)) (fun a => newCov B (S a))
      (fun a => newMass B (w a) (m a) (S a)) := by
  refine model_of_matrix hB hs hw h ?_
  rw [funext hν]
  exact weighted_pushforward hB hs (fun a => (hw a).1) hμ

#print axioms GMM.VC.model_from_affine_density

end GMM.VC
end
end PartWindowWeighted

section PartDualCache
noncomputable section
namespace GMM.Fit.BasisData
open Matrix Finset

variable {r n : ℕ}

/-- A basis and the rows of its dual, maintained by elementary row operations. -/
structure Cache (r : ℕ) where
  data : BasisData r
  rows : Mat r

namespace Cache
def init (r : ℕ) (η : ℝ) : Cache r :=
  ⟨start r η, Matrix.diagonal (fun _ => η⁻¹)⟩

def Good (A : Cache r) : Prop :=
  ∀ i j, A.rows i ⬝ᵥ A.data.column j = if i = j then 1 else 0

theorem good_init (r : ℕ) {η : ℝ} (hη : 0 < η) : (init r η).Good := by
  intro i j
  have hu : (init r η).rows i = Pi.single i η⁻¹ := by
    funext k
    simp [init, Matrix.diagonal_apply,Pi.single_apply,eq_comm]
  rw [hu,single_dotProduct]
  by_cases h : i = j
  · subst j
    simp [column,init,start,hη.ne']
  · simp [column,init,start,h]

theorem Good.dual {A : Cache r} (h : A.Good) (i : Fin r) : A.rows i = A.data.dual i := by
  have hm : A.rows * A.data.B = 1 := by
    ext k j
    rw [Matrix.one_apply]
    exact h k j
  rw [BasisData.dual, Matrix.inv_eq_left_inv hm]

/-- Divide the pivot row first, then use it to eliminate the new column
from all other rows. No matrix inversion is performed by this update. -/
def replace (A : Cache r) (i : Fin r) (q : V r) (b : ℝ) : Cache r :=
  let d := fun k => A.rows k ⬝ᵥ q
  let u := (d i)⁻¹ • A.rows i
  let rows := Matrix.of fun k => if k = i then u else A.rows k - d k • u
  ⟨⟨A.data.B.updateCol i q, Function.update A.data.y i b⟩, rows⟩

theorem Good.replace {A : Cache r} (h : A.Good) {i : Fin r} {q : V r} (b : ℝ)
    (hp : 2 < A.rows i ⬝ᵥ q) : (A.replace i q b).Good := by
  let u := (A.rows i ⬝ᵥ q)⁻¹ • A.rows i
  have hu : u ⬝ᵥ q = 1 := by
    rw [show u = (A.rows i ⬝ᵥ q)⁻¹ • A.rows i from rfl,smul_dotProduct,smul_eq_mul,
      inv_mul_cancel₀ (by linarith)]
  have hz (j : Fin r) (hj : j ≠ i) : u ⬝ᵥ A.data.column j = 0 := by
    unfold u
    rw [smul_dotProduct,h,ite_eq_right (Ne.symm hj),smul_zero]
  intro k j
  have he : (A.replace i q b).rows k =
      if k = i then u else A.rows k - (A.rows k ⬝ᵥ q) • u := rfl
  rw [he]
  by_cases hj : j = i
  · subst j
    have hcol : (A.replace i q b).data.column i = q := by
      funext a
      simp [BasisData.column,Cache.replace]
    rw [hcol]
    by_cases hk : k = i
    · simp [hk,hu]
    · simp [hk,sub_dotProduct,smul_dotProduct,hu]
  · have hcol : (A.replace i q b).data.column j = A.data.column j := by
      funext a
      exact Matrix.updateCol_ne hj
    rw [hcol]
    by_cases hk : k = i
    · simp [hk,hz j hj,Ne.symm hj]
    · simp [hk,sub_dotProduct,smul_dotProduct,hz j hj]
      exact h k j

def bad (A : Cache r) (w : V r → V r) :=
  univ.filter fun i => 2 < A.rows i ⬝ᵥ w (A.rows i)

def loop (w : V r → V r) (y : V r → ℝ) : ℕ → Cache r → Cache r
  | 0, A => A
  | fuel+1, A =>
    if h : (A.bad w).Nonempty then
      let i := (A.bad w).min' h
      loop w y fuel (A.replace i (w (A.rows i)) (y (A.rows i)))
    else A

theorem loop_eq (w : V r → V r) (y : V r → ℝ) (fuel : ℕ) {A : Cache r} (h : A.Good) :
    (loop w y fuel A).data = run w y fuel A.data ∧ (loop w y fuel A).Good := by
  induction fuel generalizing A with
  | zero => exact ⟨rfl,h⟩
  | succ fuel ih =>
    have he : A.bad w = A.data.violations w := by
      ext k
      simp [bad,violations,h.dual]
    rw [loop,run]
    by_cases hb : (A.bad w).Nonempty
    · have hv : (A.data.violations w).Nonempty := he ▸ hb
      rw [dite_eq_left hb,dite_eq_left hv]
      let i := (A.bad w).min' hb
      have hi : i = (A.data.violations w).min' hv := by unfold i; congr
      have hp : 2 < A.rows i ⬝ᵥ w (A.rows i) := (mem_filter.mp (min'_mem _ hb)).2
      obtain ⟨h₁,h₂⟩ := ih (h.replace (y (A.rows i)) hp)
      refine ⟨h₁.trans ?_,h₂⟩
      rw [← hi, h.dual]
      rfl
    · have hv : ¬(A.data.violations w).Nonempty := he ▸ hb
      rw [dite_eq_right hb,dite_eq_right hv]
      exact ⟨rfl,h⟩

def selectCached (z : Fin n → V r) (y : V r → ℝ) (η : ℝ) (fuel : ℕ) : Cache r :=
  loop (empirical z) y fuel (init r η)

theorem selectCached_eq (z : Fin n → V r) (y : V r → ℝ) {η : ℝ} (hη : 0 < η) (fuel : ℕ) :
    (selectCached z y η fuel).data = select z y η fuel :=
  (loop_eq (empirical z) y fuel (good_init _ hη)).1

end Cache
end GMM.Fit.BasisData
end
#print axioms GMM.Fit.BasisData.Cache.selectCached_eq
end PartDualCache

section PartScanOps
noncomputable section
namespace GMM.Fit.BasisData.Cache
open Matrix Finset

variable {r n : ℕ}

/-! Operation model for real arithmetic and comparisons, with the feature
arrays already evaluated. Matrix indices, array access and copies are free.
A dot product of length r uses r multiplications and r additions to an
accumulator initially equal to zero. Each sign uses one comparison. We allow
the implementation to recompute a candidate's score for every feature. -/

structure Charged (α : Type) where
  value : α
  ops : ℕ

namespace Charged

def dot (u v : V r) : Charged ℝ := ⟨u ⬝ᵥ v, r+r⟩

def test (u v : V r) : Charged ℝ :=
  let q := dot u v
  ⟨sgn q.value,q.ops+1⟩

def mean (t : Fin n → Charged ℝ) : Charged ℝ :=
  ⟨(∑ i, (t i).value)/n, (∑ i, (t i).ops) + n + 1⟩

def array {α : Type} (t : Fin r → Charged α) : Charged (Fin r → α) :=
  ⟨fun i => (t i).value, ∑ i, (t i).ops⟩

def feature (z : Fin n → V r) (u : V r) : Charged (V r) :=
  array fun j => mean fun i =>
    let s := test u (z i)
    ⟨z i j * s.value, s.ops+1⟩

def label (z' : Fin n → V r) (u : V r) : Charged ℝ :=
  mean fun i => test u (z' i)

def scan (A : Cache r) (z : Fin n → V r) : Charged (Finset (Fin r)) :=
  let scores := array fun i =>
    let q := feature z (A.rows i)
    let s := dot (A.rows i) q.value
    ⟨s.value,q.ops+s.ops⟩
  ⟨univ.filter (fun i => 2 < scores.value i),scores.ops + r⟩

def update (A : Cache r) (z z' : Fin n → V r) (i : Fin r) : Charged (Cache r) :=
  let q := feature z (A.rows i)
  let b := label z' (A.rows i)
  let d := array fun k => dot (A.rows k) q.value
  -- One reciprocal, r multiplications to normalize the pivot row, then
  -- at most r² multiplications and r² subtractions to clear the column.
  ⟨A.replace i q.value b.value, q.ops + b.ops + d.ops + 1 + r + 2*r^2⟩

def execute (z z' : Fin n → V r) : ℕ → Cache r → Charged (Cache r)
  | 0, A => ⟨A,0⟩
  | fuel+1, A =>
    let tests := scan A z
    if h : tests.value.Nonempty then
      let next := update A z z' (tests.value.min' h)
      let ans := execute z z' fuel next.value
      ⟨ans.value,tests.ops + next.ops + ans.ops⟩
    else ⟨A,tests.ops⟩

theorem execute_eq (z z' : Fin n → V r) (fuel : ℕ) (A : Cache r) :
    (execute z z' fuel A).value = loop (empirical z) (labels z') fuel A := by
  induction fuel generalizing A with
  | zero => rfl
  | succ fuel ih =>
    rw [execute,loop]
    by_cases h : (scan A z).value.Nonempty
    · rw [dite_eq_left h,dite_eq_left (show (A.bad (empirical z)).Nonempty from h)]
      exact ih _
    · rw [dite_eq_right h,dite_eq_right (show ¬(A.bad (empirical z)).Nonempty from h)]

/-- Cost of an empirical vector, and the cost of a scan followed by one pivot.
The scan computes the score once per candidate, then recomputes the selected
feature vector. The pivot also computes one empirical label. -/
def featureOps (n r : ℕ) := r * (n * (r+r+1+1) + n + 1)
def scanOps (n r : ℕ) := r * (featureOps n r + (r+r)) + r
def pivotOps (n r : ℕ) :=
  featureOps n r + (n * (r+r+1) + n + 1) + r * (r+r) + 1 + r + 2*r^2

theorem scan_ops (A : Cache r) (z : Fin n → V r) :
    (scan A z).ops = scanOps n r := by
  simp [scan,scanOps,dot,feature,featureOps,mean,array,test]

theorem update_ops (A : Cache r) (z z' : Fin n → V r) (i : Fin r) :
    (update A z z' i).ops = pivotOps n r := by
  simp [update,pivotOps,feature,featureOps,label,dot,mean,array,test]

theorem execute_ops (z z' : Fin n → V r) (fuel : ℕ) (A : Cache r) :
    (execute z z' fuel A).ops ≤ fuel * (scanOps n r + pivotOps n r) := by
  induction fuel generalizing A with
  | zero => simp [execute]
  | succ fuel ih =>
    rw [execute,Nat.succ_mul]
    dsimp only
    split
    · rename_i h
      simp only [scan_ops,update_ops]
      exact (Nat.add_le_add_left (ih _) _).trans_eq (Nat.add_comm _ _)
    · rw [scan_ops]
      omega

def solve (z z' : Fin n → V r) (η : ℝ) (fuel : ℕ) : Charged (BasisData r) :=
  let ans := execute z z' fuel (init r η)
  ⟨ans.value.data,1+ans.ops⟩

/-- One reciprocal initializes the cached dual. Each later pivot is
included in the operation count. -/
theorem solve_spec (z z' : Fin n → V r) {η : ℝ} (hη : 0 < η) (fuel : ℕ) :
    (solve z z' η fuel).value = select z (labels z') η fuel ∧
    (solve z z' η fuel).ops ≤ 1 + fuel * (scanOps n r + pivotOps n r) := by
  constructor
  · simp only [solve,execute_eq]
    exact selectCached_eq z _ hη _
  · exact Nat.add_le_add_left (execute_ops z z' fuel _) _

theorem per_scan_le (hn : 0 < n) (hr : 0 < r) :
    scanOps n r + pivotOps n r ≤ 26 * r^3 * n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  unfold scanOps pivotOps featureOps
  simp only [Nat.succ_eq_add_one]
  ring_nf
  omega

theorem solve_budget (z z' : Fin n → V r) {η : ℝ} (hη : 0 < η)
    (hn : 0 < n) (hr : 0 < r) (fuel : ℕ) :
    (solve z z' η fuel).ops ≤ 26 * r^3 * n * (fuel+1) := by
  have hp : 0 < 26 * r^3 * n := by positivity
  apply (solve_spec z z' hη fuel).2.trans
  rw [Nat.mul_succ, Nat.add_comm _ (26*r^3*n), Nat.mul_comm _ fuel]
  exact Nat.add_le_add hp (Nat.mul_le_mul_left _ (per_scan_le hn hr))

end Charged
end GMM.Fit.BasisData.Cache
end
#print axioms GMM.Fit.BasisData.Cache.Charged.solve_budget
end PartScanOps

