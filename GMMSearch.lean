module
public import GMM
public import GMMGeometry
public import GMMNode
public import GMMWindow
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

section PartCertificate
noncomputable section
namespace GMM.Concrete
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree MeasureTheory
open scoped Classical
variable {d k n : ℕ} {B w : ℝ}

variable (hd : 0 < d) (Z : Data d n B w) (t : Target d k)

theorem volume_charges (hB : 100 ≤ B) (hdb : (d:ℝ) ≤ B) (hw : 0 < w)
    (h : Success t hd Z (TreeCost.depth B w d k)) :
    (analyzed hd Z t).Charges (TreeEvent.initial d B w) (TreeEvent.minimum B w) := by
  apply Pilot.charges_of_pilots _ t.m t.L (region hd Z) hd (by linarith) hdb hw
    (fun _ _ => rfl) rfl
  intro p a hv ht
  have hr := (valid_iff hd Z t _).mp hv
  obtain ⟨hn,ha⟩ := hr p a (edge_last _ _)
  obtain ⟨_,⟨hl,hf⟩,hs⟩ := branch_info hd Z k (by linarith) ha
  obtain ⟨u,z,he,hu⟩ := (h p ((valid_iff hd Z t p).mp hv.pre) hn hl).1.2
  have ha' := chart_anchors hd hf
  have hv' := axis_spec hs (mt (terminal_snoc B p a).mpr ht)
  refine ⟨_,u,z,(current hd Z p).act,_,_,_,_,hu,(current hd Z p).apply,?_,?_,
    hv'.1,region_snoc hd Z p a⟩
  · rw [← he]; exact ha'.1
  · rw [← he]; exact ha'.2

theorem good_repetitions (hB : 100 ≤ B) (hdb : (d:ℝ) ≤ B)
    (p : Path d) (hl : p.length < TreeCost.depth B w d k) (h : Hits t hd Z p) :
    ∃ G : Finset (Fin (VC.repetitions w)), Fintype.card (Fin (VC.repetitions w)) < 2 * G.card ∧
    (∀ r ∈ G, ∀ x ∈ runs hd Z k p r, ∃ i, dist x (truth hd Z t p i) ≤ (B^300)⁻¹) ∧
    (∀ i, w ≤ t.weight i ∧ Pilot.central (t.m i) (t.L i) B ⊆ region hd Z p → ∀ r ∈ G,
      ∃ x ∈ runs hd Z k p r, dist x (truth hd Z t p i) ≤ (B^300)⁻¹) := by
  rw [Fintype.card_fin]
  by_cases he : ready hd Z p
  · have hv : live hd Z k p := ⟨hl,he⟩
    obtain ⟨G,hG,hg⟩ := h.2
    have hc (r) (hr : r ∈ G) := Unwindow.local_list hB hdb
      (fun i => (current hd Z p).pd (t.m i) (t.L i) (t.hL i)) t.hw (hg r hr)
    refine ⟨G,hG,?_,?_⟩
    · intro r hr x hx
      rw [runs,ite_eq_left hv] at hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨i,_,hi⟩ := (hc r hr).sound y hy
      exact ⟨i,hi⟩
    · rintro i ⟨hw,hi⟩ r hr
      have hp := h.1.1 i hw hi
      obtain ⟨y,hy,hy'⟩ := (hc r hr).covers i hw (energy_from_pilot hd Z hp)
      rw [runs,ite_eq_left hv]
      exact ⟨decode y,mem_image.mpr ⟨y,hy,rfl⟩,hy'⟩
  · refine ⟨univ,?_,?_,?_⟩
    · rw [card_univ,Fintype.card_fin,VC.repetitions]; omega
    · intro r _ x hx
      simp [runs,live,he] at hx
    · rintro i ⟨hw,hi⟩
      exact (he (ready_of_good (h.1.1 i hw hi))).elim

def stopped (finish : Path d → Prop) (loss : Path d → Fin k → ℝ) :=
  { analyzed hd Z t with
    terminal := finish
    active := fun p a =>
      (∀ q c, Edge q c p → ¬finish q ∧ c ∈ branches hd Z k q) ∧
      ¬finish p ∧ a ∈ branches hd Z k p
    err := loss }

theorem certify (hB : 100 ≤ B) (hdb : (d:ℝ) ≤ B)
    (finish : Path d → Prop) (loss : Path d → Fin k → ℝ)
    (hroot : ¬finish []) (hstop : ∀ p, terminal B p → finish p)
    (hcost : ∀ p i, finish p → loss p i ≤ (B^5)⁻¹ ∨
      (terminal B p ∧ loss p i = dist (t.g i) (emit hd Z p)))
    (h : ∀ p, reachable hd Z k p → ¬finish p → p.length < TreeCost.depth B w d k ∧
      Hits t hd Z p) : (stopped hd Z t finish loss).Runs (runs hd Z k) B := by
  let s := stopped hd Z t finish loss
  have hv (p) (hp : s.Valid p) : reachable hd Z k p :=
    fun q a he => ⟨mt (hstop q) (hp q a he).1,(hp q a he).2.2.2⟩
  have hb : 0 < B := by linarith
  refine ⟨hroot,fun _ => Set.subset_univ _,?_,fun _ _ _ => rfl,?_,?_,
    fun _ _ _ => rfl,?_,?_,?_⟩
  · intro p hp hn
    obtain ⟨hl,hg⟩ := h p (hv p hp) hn
    exact good_repetitions hd Z t hB hdb p hl hg
  · intro p _ _ q a he x hx i
    have hr := (candidate_info hd Z k hb hx).1.2
    have hu := transfer_bound hd Z (by linarith) hdb hr he x (truth hd Z t p i)
    have heq : transfer hd Z p q (truth hd Z t p i) = truth hd Z t q i :=
      Chart.target_reframe _ _ _ _
    rw [heq] at hu
    exact hu
  · intro p a
    constructor
    · rintro ⟨hp,ha⟩
      refine ⟨?_,ha⟩
      intro q c he
      refine ⟨(hp q c he).1,?_,hp q c he⟩
      obtain ⟨u,rfl⟩ := he
      exact fun r b hr => hp r b (hr.extend _)
    · rintro ⟨hp,ha⟩
      exact ⟨fun q c he => ⟨(hp q c he).1,(hp q c he).2.2.2⟩,ha⟩
  · intro p a ha
    exact (branch_info hd Z k hb ha.2.2).1
  · intro p a hp ha ht i hw hi hn
    have hg := (h p (hv p hp) ha.2.1).2.1.1 i hw hi
    exact keep_central hd Z (by linarith) hdb hi hg (branch_info hd Z k hb ha.2.2).2.2
      (mt (hstop _) ht) hn
  · intro p a _ _ ht i hn
    change loss _ _ ≤ _
    rcases hcost _ i ht with h' | ⟨hs,he⟩
    · exact h'
    rw [he,emit_snoc]
    exact stop_accurate _ _ _ _ (by linarith) ((terminal_snoc B p a).mp hs) hn

theorem valid_tree (hB : 100 ≤ B) (hdb : (d:ℝ) ≤ B) (hw : 0 < w)
    (h : Success t hd Z (TreeCost.depth B w d k)) :
    TreeEvent.Valid (call hd Z t) t.g t.weight d B w := by
  have hc := volume_charges hd Z t hB hdb hw h
  refine ⟨?_,hc,fun _ => Iff.rfl,fun _ _ _ => rfl⟩
  refine certify hd Z t hB hdb (terminal B) (analyzed hd Z t).err (by simp [terminal])
    (fun _ => id) (fun _ _ ht => Or.inr ⟨ht,rfl⟩) ?_
  intro p hp hn
  have hl := (Pilot.depth_of_charges hc (by linarith) hw p ((valid_iff hd Z t p).mpr hp)).1 hn
  exact ⟨hl,h _ hp hn hl⟩

theorem execute_spec (hB : 100 ≤ B) (hdb : (d:ℝ) ≤ B) (hkb : (k:ℝ) ≤ B) (hw : 0 < w)
    (h : Success t hd Z (TreeCost.depth B w d k)) :
    TreeEvent.Good t.g t.weight B w (execute hd Z k) := by
  rw [← output_eq hd Z t]
  exact TreeEvent.valid_output (valid_tree hd Z t hB hdb hw h) (by linarith) hw hkb

theorem execute_length (k : ℕ) : (execute hd Z k).length ≤ k :=
  TreeEvent.length_output ⟨program hd Z k,_,runs hd Z k,emit hd Z⟩ d B w

end GMM.Concrete
end
#print axioms GMM.Concrete.volume_charges
#print axioms GMM.Concrete.valid_tree
#print axioms GMM.Concrete.execute_spec
#print axioms GMM.Concrete.execute_length
end PartCertificate

section PartChartMeas
noncomputable section
namespace GMM.Concrete
open GMM.Fit GMM.Pilot Matrix Finset MeasureTheory
open scoped Classical

variable {X : Type*} [MeasurableSpace X] {d N : ℕ}
  {z : X → Fin N → V d} {M : X → Fit.Mat d}

theorem matrix_inv_measurable (hm : Measurable M) : Measurable (fun x => (M x)⁻¹) := by
  have hdet : Measurable (fun x => (M x).det) :=
    (continuous_id (X := Fit.Mat d)).matrix_det.measurable.comp hm
  have hadj : Measurable (fun x => (M x).adjugate) :=
    (continuous_id (X := Fit.Mat d)).matrix_adjugate.measurable.comp hm
  apply Measurable.of_eval_matrix
  intro i j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact hdet.inv.mul hadj.eval_matrix

#print axioms matrix_inv_measurable

private theorem select_measurable {I Y : Type*} [MeasurableSpace I] [Countable I]
    [MeasurableSingletonClass I] [MeasurableSpace Y]
    {a : X → I} (ha : Measurable a) (f : I → X → Y) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => f (a x) x) := by
  intro s hs
  rw [show (fun x => f (a x) x) ⁻¹' s = ⋃ i, a ⁻¹' {i} ∩ (f i) ⁻¹' s by
    ext x; simp]
  exact MeasurableSet.iUnion fun i => (ha (measurableSet_singleton i)).inter (hf i hs)

private theorem response_measurable (hz : Measurable z) (hm : Measurable M)
    (j : Fin d) (i : Fin N) :
    Measurable (fun x => |((M x)⁻¹ *ᵥ z x i) j|) := by
  apply continuous_abs.measurable.comp
  change Measurable (fun x => ∑ k, (M x)⁻¹ j k * z x i k)
  exact Finset.measurable_sum _ fun k _ =>
    (matrix_inv_measurable hm).eval_matrix.mul hz.eval.eval

/-- Tie-breaking is a fixed function of the finite set of maximizers. -/
theorem best_measurable (hz : Measurable z) (hm : Measurable M) (a : Fin N) (j : Fin d) :
    Measurable (fun x => best (z x) a (M x) j) := by
  let r := fun x i => |((M x)⁻¹ *ᵥ z x i) j|
  let ties := fun x i => i ∈ (univ : Finset (Fin N)) ∧ ∀ l ∈ univ, r x l ≤ r x i
  have ht : Measurable ties := by
    apply Measurable.of_eval
    intro i
    apply measurableSet_setOfPred.mp
    rw [show {x | ties x i} = ⋂ l, {x | r x l ≤ r x i} by ext x; simp [ties]]
    exact MeasurableSet.iInter fun l =>
      measurableSet_le (response_measurable hz hm j l) (response_measurable hz hm j i)
  let pick (p : Fin N → Prop) := if h : ∃ i, p i then Classical.choose h else a
  have hbest : (fun x => best (z x) a (M x) j) = pick ∘ ties := by
    funext x
    change best (z x) a (M x) j = pick (ties x)
    unfold pick
    rw [dite_eq_left (show ∃ i, ties x i from univ.exists_max_image (r x) ⟨a,mem_univ _⟩)]
    rfl
  rw [hbest]
  exact (measurable_of_countable pick).comp ht

#print axioms best_measurable

private theorem install_measurable {v : X → V d} (hm : Measurable M)
    (j : Fin d) (hv : Measurable v) : Measurable (fun x => install (M x) j (v x)) := by
  apply Measurable.of_eval_matrix
  intro i k
  by_cases hj : k = j
  · subst k
    simp only [install,Matrix.updateCol_self]
    exact hv.eval
  · simp only [install,Matrix.updateCol_ne hj]
    exact hm.eval_matrix

theorem grow_measurable (hz : Measurable z) (a : Fin N) (n : ℕ) :
    Measurable (fun x => grow (z x) a n) := by
  induction n with
  | zero => simp only [grow]; exact measurable_const
  | succ n ih =>
    by_cases hn : n < d
    · simp_rw [fun x => grow_succ (z x) a n hn]
      exact install_measurable ih _ (select_measurable (best_measurable hz ih a ⟨n,hn⟩)
        (fun i x => z x i) fun i => hz.eval)
    · simp only [grow,dite_eq_right hn]
      exact ih

#print axioms grow_measurable

/-- The test granting a rescan and the replacement pivot together depend
only on the Boolean pattern of all current failed inequalities. -/
theorem improve_measurable (hz : Measurable z) (hm : Measurable M) (n : ℕ) :
    Measurable (fun x => improve (z x) n (M x)) := by
  induction n generalizing M with
  | zero => simp only [improve]; exact hm
  | succ n ih =>
    let bad := fun x (p : Fin d × Fin N) => 2 < |((M x)⁻¹ *ᵥ z x p.2) p.1|
    have hb : Measurable bad := by
      apply Measurable.of_eval
      intro p
      exact measurableSet_setOfPred.mp
        (measurableSet_lt measurable_const (response_measurable hz hm p.1 p.2))
    let step := fun (s : Finset (Fin d × Fin N)) (x : X) =>
      if h : s.Nonempty then
        improve (z x) n (install (M x) (Classical.choose h).1 (z x (Classical.choose h).2))
      else M x
    have hs (s : Finset (Fin d × Fin N)) : Measurable (step s) := by
      by_cases h : s.Nonempty
      · simp only [step,dite_eq_left h]
        exact ih (install_measurable hm _ hz.eval)
      · simp only [step,dite_eq_right h]
        exact hm
    have he : (fun x => improve (z x) (n+1) (M x)) =
        fun x => step (univ.filter (bad x)) x := by
      funext x
      have hfilter : univ.filter (bad x) = failures (z x) (M x) := by
        ext p; simp [bad,failures]
      rw [hfilter,improve]
    rw [he]
    exact select_measurable hb (fun p => step (univ.filter p)) fun _ => hs _

theorem chooseBasis_measurable (hz : Measurable z) (a : Fin N) :
    Measurable (fun x => chooseBasis (z x) a) :=
  improve_measurable hz (grow_measurable hz a d) _

#print axioms chooseBasis_measurable

/-- In the nonempty case the span test is equivalent to the pivot
determinant test, even on the degenerate outcomes. -/
theorem ready_measurable (hz : Measurable z) : MeasurableSet {x | BasisReady (z x)} := by
  by_cases hn : 0 < N
  · let a : Fin N := ⟨0,hn⟩
    let u := fun x i => z x i - z x a
    have hu : Measurable u := by
      apply Measurable.of_eval
      intro i
      exact hz.eval.sub hz.eval
    have hm := grow_measurable hu a d
    have hdet : Measurable (fun x => (grow (u x) a d).det) :=
      (continuous_id (X := Fit.Mat d)).matrix_det.measurable.comp hm
    have he : {x | BasisReady (z x)} = {x | (grow (u x) a d).det = 0}ᶜ := by
      ext x
      change BasisReady (z x) ↔ (grow (u x) a d).det ≠ 0
      refine ⟨fun h => grow_det _ _ (centered_spans (z x) a h.2) _ le_rfl,fun h => ⟨hn,?_⟩⟩
      exact affine_span_of_matrix a h (grow_valid _ _)
    rw [he]
    exact (measurableSet_eq_fun hdet measurable_const).compl
  · simp [BasisReady,hn]

#print axioms ready_measurable

private def totalChart (hd : 0 < d) (y : Fin N → V d) : Chart d :=
  if h : BasisReady y then basisChart hd y h else unitChart d

private theorem total_measurable (hd : 0 < d) (hz : Measurable z) :
    Measurable (fun x => (totalChart hd (z x)).c) ∧
    Measurable (fun x => (totalChart hd (z x)).M) := by
  by_cases hn : 0 < N
  · let a : Fin N := ⟨0,hn⟩
    have hu : Measurable (fun x i => z x i - z x a) :=
      Measurable.of_eval fun i => hz.eval.sub hz.eval
    have hc : (fun x => (totalChart hd (z x)).c) =
        fun x => if BasisReady (z x) then z x a else 0 := by
      funext x
      by_cases h : BasisReady (z x)
      · rw [totalChart,dite_eq_left h,ite_eq_left h]
        rfl
      · rw [totalChart,dite_eq_right h,ite_eq_right h]
        rfl
    have hM : (fun x => (totalChart hd (z x)).M) =
        fun x => if BasisReady (z x) then chooseBasis (fun i => z x i - z x a) a else 1 := by
      funext x
      by_cases h : BasisReady (z x)
      · rw [totalChart,dite_eq_left h,ite_eq_left h]
        rfl
      · rw [totalChart,dite_eq_right h,ite_eq_right h]
        rfl
    rw [hc,hM]
    exact ⟨Measurable.ite (ready_measurable hz) hz.eval measurable_const,
      Measurable.ite (ready_measurable hz) (chooseBasis_measurable hu a) measurable_const⟩
  · have he (x : X) : ¬ BasisReady (z x) := fun h => hn h.1
    simp only [totalChart,dite_eq_right (he _)]
    exact ⟨measurable_const,measurable_const⟩

/-- Measurability of the actual pilot chart, including ties, repeated
draws, an empty retained sample, and failure to span the ambient space.
Only the finitely many retention events are needed. -/
theorem chart_measurable (hd : 0 < d) {R : X → Set (V d)} {z : X → Fin N → V d}
    (hz : Measurable z) (hR : ∀ i, MeasurableSet {x | z x i ∈ R x}) :
    MeasurableSet {x | BasisReady (retained (R x) (z x))} ∧
    Measurable (fun x => (chart hd (R x) (z x)).c) ∧
    Measurable (fun x => (chart hd (R x) (z x)).M) := by
  let mask := fun x i => z x i ∈ R x
  have hm : Measurable mask := Measurable.of_eval fun i => measurableSet_setOfPred.mp (hR i)
  let sub := fun (p : Fin N → Prop) (x : X) (i : Fin (univ.filter p).card) =>
    z x ((univ.filter p).equivFin.symm i).val
  have hs (p : Fin N → Prop) : Measurable (sub p) := Measurable.of_eval fun _ => hz.eval
  have ht (p : Fin N → Prop) := total_measurable hd (hs p)
  refine ⟨measurableSet_setOfPred.mpr ?_,?_,?_⟩
  · exact select_measurable hm (fun p x => BasisReady (sub p x))
      fun p => measurableSet_setOfPred.mp (ready_measurable (hs p))
  · exact select_measurable hm (fun p x => (totalChart hd (sub p x)).c) fun p => (ht p).1
  · exact select_measurable hm (fun p x => (totalChart hd (sub p x)).M) fun p => (ht p).2

#print axioms chart_measurable

theorem chart_measurable_entries (hd : 0 < d) {R : X → Set (V d)} {z : X → Fin N → V d}
    (hz : Measurable z) (hR : ∀ i, MeasurableSet {x | z x i ∈ R x}) :
    Measurable (fun x i j => (chart hd (R x) (z x)).M i j) := by
  have h := (chart_measurable hd hz hR).2.2
  exact Measurable.of_eval fun i => Measurable.of_eval fun j => h.eval_matrix

end GMM.Concrete
end
end PartChartMeas

section PartTransferMeas
noncomputable section
namespace GMM.Concrete
open MeasureTheory GMM.Fit GMM.Gaussian Matrix
open scoped Classical

set_option maxHeartbeats 800000

variable {X : Type*} [MeasurableSpace X] {d : ℕ} {f g : X → Chart d}

/-- The chart depends on the sample through its anchor and its basis. -/
def MeasChart (f : X → Chart d) :=
  Measurable (fun x => (f x).c) ∧ Measurable (fun x => (f x).M)

private theorem mv_meas {A : X → Fit.Mat d} {v : X → V d}
    (hA : Measurable A) (hv : Measurable v) : Measurable (fun x => A x *ᵥ v x) := by
  apply Measurable.of_eval
  intro i
  change Measurable (fun x => ∑ j, A x i j * v x j)
  exact Finset.measurable_sum _ fun _ _ => hA.eval_matrix.mul hv.eval

private theorem mm_meas {A B : X → Fit.Mat d}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun x => A x * B x) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun _ _ => hA.eval_matrix.mul hB.eval_matrix

private theorem mt_meas {A : X → Fit.Mat d} (hA : Measurable A) :
    Measurable (fun x => (A x)ᵀ) := by
  apply Measurable.of_eval_matrix
  intro i j
  exact hA.eval_matrix

private theorem nm_meas {I : Type*} [Fintype I] {a : X → I → ℝ} (ha : Measurable a) :
    Measurable (fun x => Lift.nrm (a x)) := by
  unfold Lift.nrm
  exact (Finset.measurable_sum _ fun _ _ => ha.eval.pow_const 2).sqrt

theorem MeasChart.A (hf : MeasChart f) : Measurable (fun x => (f x).A) :=
  matrix_inv_measurable hf.2

theorem MeasChart.b (hf : MeasChart f) : Measurable (fun x => (f x).b) :=
  (mv_meas hf.A hf.1).neg

theorem MeasChart.coord (hf : MeasChart f) : Measurable (fun x => (f x).coord) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  cases j with
  | none => exact hf.b.eval
  | some l => exact hf.A.eval_matrix

theorem MeasChart.act (hf : MeasChart f) {y : X → V d} (hy : Measurable y) :
    Measurable (fun x => (f x).act (y x)) := by
  simp_rw [Chart.apply]
  exact hf.b.add (mv_meas hf.A hy)

theorem MeasChart.dist (hf : MeasChart f) (hg : MeasChart g) (u v : Param d) :
    Measurable (fun x => dist (reframe (f x).M (g x).M (f x).c (g x).c u) v) := by
  let A := fun x => (g x).A * (f x).M
  let b := fun x => (g x).A *ᵥ ((f x).c - (g x).c)
  have hA : Measurable A := mm_meas hg.A hf.2
  have hb : Measurable b := mv_meas hg.A (hf.1.sub hg.1)
  have hu : Measurable (fun x => b x + A x *ᵥ u.mean - v.mean) :=
    (hb.add (mv_meas hA measurable_const)).sub measurable_const
  have hv : Measurable (fun x => A x * u.cov * (A x)ᵀ) :=
    mm_meas (mm_meas hA measurable_const) (mt_meas hA)
  have hc : Measurable (fun x (ij : Fin d × Fin d) =>
      (A x * u.cov * (A x)ᵀ) ij.1 ij.2 - v.cov ij.1 ij.2) :=
    Measurable.of_eval (fun _ => hv.eval_matrix.sub measurable_const)
  exact (nm_meas hu).add (nm_meas hc)

/-- The terminal component is fixed on each path. Only the pullback
through the sample-dependent chart changes across that path's outcomes. -/
theorem MeasChart.emit (hf : MeasChart f) (u : Param d) :
    Measurable (fun x i j => (emitAt (f x) u).matrix i j) ∧
      Measurable (fun x => (emitAt (f x) u).bias) := by
  by_cases h : u.cov.PosDef
  · let q := Component.ofCovariance u.mean u.cov h
    have hq : Measurable (fun x => q.matrix * (f x).A) := mm_meas measurable_const hf.A
    have hc : Measurable (fun x => q.bias + q.matrix *ᵥ (f x).b) :=
      measurable_const.add (mv_meas measurable_const hf.b)
    simp only [emitAt,dite_eq_left h]
    exact ⟨Measurable.of_eval (fun _ => Measurable.of_eval fun _ => hq.eval_matrix), hc⟩
  simp only [emitAt,dite_eq_right h]
  exact ⟨measurable_const,measurable_const⟩

#print axioms GMM.Concrete.MeasChart.coord
#print axioms GMM.Concrete.MeasChart.act
#print axioms GMM.Concrete.MeasChart.dist
#print axioms GMM.Concrete.MeasChart.emit

end GMM.Concrete
end
end PartTransferMeas

section PartAdaptivePi
noncomputable section
namespace GMM.Concrete
open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
  {μ : Measure P} {ν : Measure Q} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b : ℝ}

/-- A Fubini bound for a measurable event. The exceptional set for the
first draw needs only an outer measure estimate. -/
theorem two_stage {E : Set (P × Q)} (he : MeasurableSet E) (hb : 0 ≤ b)
    (h : ∃ A : Set P, μ.real A ≤ a ∧ ∀ p ∉ A, ν.real {q | (p,q) ∈ E} ≤ b) :
    (μ.prod ν).real E ≤ a+b := by
  obtain ⟨A,ha,hA⟩ := h
  let S := toMeasurable μ A
  have hs : MeasurableSet S := measurableSet_toMeasurable _ _
  have hsec (p : P) : ν (Prod.mk p ⁻¹' E) ≤
      S.indicator (fun _ => (1:ℝ≥0∞)) p + ENNReal.ofReal b := by
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp]
      exact le_trans prob_le_one (le_add_of_nonneg_right bot_le)
    rw [Set.indicator_of_notMem hp, zero_add]
    have h' := ENNReal.ofReal_le_ofReal (hA p fun hx => hp (subset_toMeasurable μ A hx))
    rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h'
    exact h'
  have hm : μ.prod ν E ≤ μ S + ENNReal.ofReal b := by
    rw [Measure.prod_apply he]
    refine (lintegral_mono hsec).trans ?_
    rw [lintegral_add_left (measurable_const.indicator hs), lintegral_indicator hs,
      setLIntegral_const, lintegral_const, measure_univ, mul_one, one_mul]
  have hf : μ S + ENNReal.ofReal b ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩
  have hh := ENNReal.toReal_mono hf hm
  rw [ENNReal.toReal_add (measure_ne_top μ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hb, show μ S = μ A from measure_toMeasurable A] at hh
  exact hh.trans (add_le_add ha le_rfl)

private theorem pair_sections {Z : Type*} [MeasurableSpace Z] {τ : Measure Z}
    [IsProbabilityMeasure τ] {E : Set ((P × Q) × Z)} (he : MeasurableSet E)
    {c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∃ A : Set P, μ.real A ≤ a ∧ ∀ p ∉ A, ∃ B : Set Q, ν.real B ≤ b ∧
      ∀ q ∉ B, τ.real {z | ((p,q),z) ∈ E} ≤ c) :
    ((μ.prod ν).prod τ).real E ≤ a+b+c := by
  let U := {x : P × Q | c < τ.real (Prod.mk x ⁻¹' E)}
  have hu : MeasurableSet U :=
    measurableSet_lt measurable_const (measurable_measure_prodMk_left (ν := τ) he).ennreal_toReal
  refine two_stage he hc ⟨U, two_stage hu hb ?_, fun _ h => le_of_not_gt h⟩
  obtain ⟨A,ha,hA⟩ := h
  refine ⟨A,ha,?_⟩
  intro p hp
  obtain ⟨B,hb',hB⟩ := hA p hp
  refine le_trans (measureReal_mono ?_) hb'
  intro q hq
  by_contra h'
  exact not_lt.mpr (hB q h') hq

private def joinTape {X : Type*} [MeasurableSpace X] {n : ℕ} :
    X × (Fin n → X) ≃ᵐ (Fin (n+1) → X) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm

private theorem join_zero {X : Type*} [MeasurableSpace X] {n : ℕ} (x : X) (z : Fin n → X) :
    joinTape (x,z) 0 = x := by
  rw [joinTape, MeasurableEquiv.piFinSuccAbove_symm_apply]
  exact Fin.insertNth_apply_same (α := fun _ => X) 0 x z

private theorem join_succ {X : Type*} [MeasurableSpace X] {n : ℕ} (x : X)
    (z : Fin n → X) (i : Fin n) : joinTape (x,z) i.succ = z i := by
  rw [joinTape, MeasurableEquiv.piFinSuccAbove_symm_apply, ← Fin.zero_succAbove i]
  exact Fin.insertNth_apply_succAbove (α := fun _ => X) 0 x z i

private theorem join_agree {X : Type*} [MeasurableSpace X] {n : ℕ} (x : X)
    {z z' : Fin n → X} {i : Fin n} (h : ∀ j : Fin n, j < i → z' j = z j) :
    ∀ j : Fin (n+1), j < i.succ → joinTape (x,z') j = joinTape (x,z) j := by
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · intro _
    rw [join_zero,join_zero]
  · intro hk
    rw [join_succ,join_succ]
    exact h k (Fin.succ_lt_succ_iff.mp hk)

/-- At each level the pilot and the direction are independent of the prefix.
Only the final failure event needs to be measurable. All intermediate
predicates and exceptional sets may depend arbitrarily on the prefix. -/
theorem adaptive_pi {D : ℕ} {E : Set (Fin D → P × Q)} (he : MeasurableSet E)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (OK : ℕ → (Fin D → P × Q) → Prop)
    (h0 : ∀ z, OK 0 z) (hD : ∀ z, OK D z → z ∉ E)
    (h : ∀ i : Fin D, ∀ z, OK i.val z → ∃ A : Set P, μ.real A ≤ a ∧
      ∀ p ∉ A, ∃ B : Set Q, ν.real B ≤ b ∧ ∀ q ∉ B, ∀ z',
        (∀ j : Fin D, j < i → z' j = z j) → z' i = (p,q) → OK (i.val+1) z') :
    (Measure.pi (fun _ : Fin D => μ.prod ν)).real E ≤ (D:ℝ)*(a+b) := by
  induction D with
  | zero =>
    have hu : E = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun z => hD z (h0 z))
    simp [hu]
  | succ n ih =>
    let τ := Measure.pi (fun _ : Fin n => μ.prod ν)
    have mp : MeasurePreserving (joinTape (X := P × Q) (n := n))
        ((μ.prod ν).prod τ) (Measure.pi fun _ => μ.prod ν) :=
      MeasurePreserving.symm _ (measurePreserving_piFinSuccAbove (fun _ => μ.prod ν) 0)
    rw [Measure.real_def, ← mp.measure_preimage he.nullMeasurableSet,
      show ((n+1:ℕ):ℝ)*(a+b) = a+b+(n:ℝ)*(a+b) by push_cast; ring]
    refine pair_sections (μ := μ) (ν := ν) (τ := τ) (mp.measurable he)
      hb (by positivity : 0 ≤ (n:ℝ)*(a+b)) ?_
    obtain ⟨x,-⟩ := (show ∀ᵐ _ ∂(μ.prod ν), True from Filter.Eventually.of_forall
      (fun _ => trivial)).exists
    obtain ⟨A,hA,hap⟩ := h 0 (fun _ => x) (h0 _)
    refine ⟨A,hA,?_⟩
    intro p hp
    obtain ⟨B,hB,hbq⟩ := hap p hp
    refine ⟨B,hB,?_⟩
    intro q hq
    let F := fun z : Fin n → P × Q => joinTape ((p,q),z)
    have hm : Measurable F := mp.measurable.comp (measurable_const.prodMk measurable_id)
    refine ih (hm he) (fun i z => OK (i+1) (F z)) ?_ (fun z => hD (F z)) ?_
    · intro z
      exact hbq q hq _ (fun j hj => False.elim (not_lt_of_ge (Fin.zero_le j) hj))
        (join_zero _ _)
    intro i z hz
    obtain ⟨A',ha',hA'⟩ := h i.succ (F z) hz
    refine ⟨A',ha',?_⟩
    intro p' hp'
    obtain ⟨B',hb',hB'⟩ := hA' p' hp'
    refine ⟨B',hb',?_⟩
    intro q' hq' z' hag heq
    exact hB' q' hq' (F z') (join_agree _ hag) ((join_succ _ _ _).trans heq)

#print axioms GMM.Concrete.two_stage
#print axioms GMM.Concrete.adaptive_pi
end GMM.Concrete
end
end PartAdaptivePi

section PartGoodMeas
noncomputable section
namespace GMM.Concrete
open MeasureTheory GMM.Gaussian

/-- Both directions of the coverage test are measurable for a variable-length
list. The value used to pad missing entries does not enter either test. -/
theorem good_measurable {X : Type*} [MeasurableSpace X] {k d : ℕ}
    (g : Fin k → Component d) (w : Fin k → ℝ) (B τ : ℝ) (l : X → List (Component d))
    (hl : Measurable (fun x => (l x).length))
    (hv : ∀ i : ℕ, Measurable (fun x => ((l x)[i]?).getD (⟨1,0,by simp⟩ : Component d))) :
    MeasurableSet {x | TreeEvent.Good g w B τ (l x)} := by
  let v (j : ℕ) (x : X) := ((l x)[j]?).getD (⟨1,0,by simp⟩ : Component d)
  let valid (j : ℕ) := {x | j < (l x).length}
  let close (i : Fin k) (j : ℕ) := {x | dist (g i) (v j x) ≤ (B^5)⁻¹}
  have hvalid (j : ℕ) : MeasurableSet (valid j) := measurableSet_lt measurable_const hl
  have hclose (i : Fin k) (j : ℕ) : MeasurableSet (close i j) :=
    measurableSet_le (Learner.dist_measurable measurable_const (hv j)) measurable_const
  have hm {y : Component d} {x : X} :
      y ∈ l x ↔ ∃ j, x ∈ valid j ∧ v j x = y := by
    rw [List.mem_iff_getElem]
    refine exists_congr fun j => ?_
    by_cases hj : j < (l x).length
    · simp [v, valid, hj]
    · simp [valid, hj]
  have heq : {x | TreeEvent.Good g w B τ (l x)} =
      (⋂ j, (valid j)ᶜ ∪ ⋃ i, close i j) ∩
      (⋂ i, ⋂ (_ : τ ≤ w i), ⋃ j, valid j ∩ close i j) := by
    ext x
    simp only [Set.mem_ofPred_eq, TreeEvent.Good, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion, ← imp_iff_not_or]
    constructor
    · intro h
      refine ⟨fun j hj => h.1 _ (hm.mpr ⟨j,hj,rfl⟩), fun i hi => ?_⟩
      obtain ⟨y,hy,hd⟩ := h.2 i hi
      obtain ⟨j,hj,rfl⟩ := hm.mp hy
      exact ⟨j,hj,hd⟩
    · intro h
      refine ⟨fun y hy => ?_, fun i hi => ?_⟩
      · obtain ⟨j,hj,rfl⟩ := hm.mp hy
        exact h.1 j hj
      · obtain ⟨j,hj,hd⟩ := h.2 i hi
        exact ⟨_,hm.mpr ⟨j,hj,rfl⟩,hd⟩
  rw [heq]
  exact (MeasurableSet.iInter fun j =>
    (hvalid j).compl.union (MeasurableSet.iUnion fun i => hclose i j)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      MeasurableSet.iUnion fun j => (hvalid j).inter (hclose i j))

#print axioms good_measurable
end GMM.Concrete
end
end PartGoodMeas

