module
public import GMM
public import GMMSymbols

@[expose] public section

section PartFullGeometry
noncomputable section
namespace GMM.Full
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree MeasureTheory
open GMM.Concrete (Param Target Chart)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d k n : ℕ} {B w : ℝ}
local instance (priority := high) : DecidableEq (Label d) := Classical.typeDecidableEq _

open GMM.Concrete (chart basisChart chart_eq ready_of_good frame_lipschitz retained keep retained_range emitAt decideBox decode)
variable (hd : 0 < d) (Z : Data d n B w)

theorem region_nested (p : Path d) (a : Cluster d) :
    region hd Z (p ++ [a]) ⊆ region hd Z p := by
  rw [region_snoc]
  exact fun _ h => h.1

theorem region_prefix (q t : Path d) : region hd Z (q ++ t) ⊆ region hd Z q := by
  induction t generalizing q with
  | nil => simp
  | cons a t ih =>
    rw [show q ++ (a :: t) = (q ++ [a]) ++ t by simp]
    exact (ih _).trans (region_nested hd Z q a)

theorem inherited {p q : Path d} {a : Cluster d} (h : Edge q a p)
    {x : V d} (hx : x ∈ region hd Z p) : Lift.nrm ((current hd Z q).act x) ≤ B^5 := by
  obtain ⟨t,rfl⟩ := h
  have h' : x ∈ region hd Z ((q ++ [a]) ++ t) := by simpa using hx
  have hh := region_prefix hd Z (q ++ [a]) t h'
  rw [region_snoc] at hh
  exact hh.2.1

theorem transfer_bound (hB : 4 ≤ B) (hdb : (d:ℝ) ≤ B) {p q : Path d}
    {a : Cluster d} (hp : ready hd Z p) (he : Edge q a p) (x y : Param d) :
    dist (transfer hd Z p q x) (transfer hd Z p q y) ≤ B^12 * dist x y := by
  let z := retained (region hd Z p) (Z.pilots p)
  let i : Fin (keep (region hd Z p) (Z.pilots p)).card := ⟨0,hp.1⟩
  have hh (j) : Lift.nrm ((current hd Z q).act (z j)) ≤ B^5 := by
    apply inherited hd Z he
    exact (show z j ∈ region hd Z p ∩ Set.range (Z.pilots p) by
      rw [← retained_range]; exact ⟨j,rfl⟩).1
  have hf : current hd Z p = basisChart hd z hp := chart_eq hd hp
  unfold transfer
  rw [hf]
  exact frame_lipschitz z i _ _ hB hdb hd hp.2 hh x y

theorem region_closed_convex (p : Path d) :
    IsClosed (region hd Z p) ∧ Convex ℝ (region hd Z p) := by
  induction p using List.reverseRecOn with
  | nil => exact ⟨isClosed_univ,convex_univ⟩
  | append_singleton p a ih =>
    rw [region_snoc]
    exact Pilot.child_geometry ih.1 ih.2 (current hd Z p).apply rfl

theorem energy_from_pilot {p : Path d} {m : V d} {L : Fit.Mat d}
    (hg : Pilot.Good m L (retained (region hd Z p) (Z.pilots p))) :
    let t := (current hd Z p).target m L
    Lift.nrm t.mean ^ 2 + t.cov.trace ≤ 8*d := by
  have h := ready_of_good hg
  have hf : current hd Z p = basisChart hd _ h := chart_eq hd h
  rw [hf]
  exact hg.energy_bound ⟨0,h.1⟩

theorem keep_central {p : Path d} {a : Cluster d} {m : V d} {L : Fit.Mat d}
    (hB : 8 ≤ B) (hdb : (d:ℝ) ≤ B)
    (hR : Pilot.central m L B ⊆ region hd Z p)
    (hg : Pilot.Good m L (retained (region hd Z p) (Z.pilots p)))
    (hs : (selected Z a).cov.IsHermitian) (ht : ¬terminal Z (p ++ [a]))
    (hn : dist (selected Z a) ((current hd Z p).target m L) ≤ (B^115)⁻¹) :
    Pilot.central m L B ⊆ region hd Z (p ++ [a]) := by
  rw [region_snoc]
  have ha := axis_spec hs (mt (terminal_snoc Z p a).mpr ht)
  exact Pilot.central_child hB hdb hR (current hd Z p).apply
    (energy_from_pilot hd Z hg) hn ha.1 ha.2


variable (k : ℕ)

theorem decoded_runs {p : Path d} (r : Fin (VC.repetitions w)) (h : live hd Z k p) :
    (runs hd Z k p r).image (value B Z.G) =
      (Unwindow.recovered B (Direction.bisectList k B w (Z.directions p r)
        (VC.observed (current hd Z p).coord B Z.shared) (decideBox k d B w))).image decode := by
  rw [runs,ite_eq_left h]
  exact encoded_image _ _ _ _ _ _ _ _ rfl

theorem candidate_info {p : Path d} {x : Label d} (hB : 0 < B)
    (hx : x ∈ candidates hd Z k p) : live hd Z k p ∧ (value B Z.G x).cov.IsHermitian := by
  let _ := metric B Z.G
  have h := (Tree.prune_spec (6 * (B^300)⁻¹) (by positivity) _).1 x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_filter.mp (mem_toList.mp h)).1
  by_cases hl : live hd Z k p
  · have hh := mem_image_of_mem (value B Z.G) hi
    rw [decoded_runs hd Z k i hl] at hh
    obtain ⟨z,hz,he⟩ := mem_image.mp hh
    rw [←he]
    exact ⟨hl,Unwindow.recovered_symm (Unwindow.bisect_symm _ _ _ _ _ _) z hz⟩
  simp [runs,hl] at hi

theorem branch_info {p : Path d} {a : Cluster d} (hB : 0 < B)
    (ha : a ∈ branches hd Z k p) :
    pick a ∈ a ∧ live hd Z k p ∧ (selected Z a).cov.IsHermitian := by
  let _ := metric B Z.G
  obtain ⟨hne,hsub⟩ := (clustering (kept hd Z k p) (B^120)⁻¹ (by positivity) _ le_rfl).1 a ha
  exact ⟨pick_mem hne,candidate_info hd Z k hB (mem_filter.mp (hsub (pick_mem hne))).1⟩

variable {k : ℕ} (t : Target d k)

def truth (p : Path d) (i : Fin k) := (current hd Z p).target (t.m i) (t.L i)

def analyzed : Search (Fin k) (Cluster d) (Label d) :=
  { program hd Z k with
    truth := fun p i => .inr (truth hd Z t p i)
    central := fun p i => Pilot.central (t.m i) (t.L i) B ⊆ region hd Z p
    heavy := fun i => w ≤ t.weight i
    err := fun p i => dist (t.g i) (emit hd Z p)
    vol := fun p i => volume.real (Pilot.body (t.m i) (t.L i) (region hd Z p) B w) }

def call : TreeEvent.Call (Label d) (Component d) k :=
  ⟨analyzed hd Z t,VC.repetitions w,runs hd Z k,emit hd Z⟩

theorem valid_iff (p : Path d) :
    (analyzed hd Z t).Valid p ↔ reachable hd Z k p := by
  refine ⟨fun h q a he => ⟨(h q a he).1,(h q a he).2.2.2⟩,?_⟩
  intro h q a he
  refine ⟨(h q a he).1,?_,h q a he⟩
  obtain ⟨u,rfl⟩ := he
  exact fun r c hr => h r c (hr.extend _)


theorem frontier_eq (j : ℕ) :
    letI := metric B Z.G
    (analyzed hd Z t).frontier B j = (program hd Z k).frontier B j := by
  let _ := metric B Z.G
  induction j with
  | zero => rfl
  | succ j ih => rw [Search.frontier,Search.frontier,ih]; rfl

theorem output_eq :
    letI := metric B Z.G
    TreeEvent.output (call hd Z t) d B w = execute hd Z k := by
  let _ := metric B Z.G
  change (analyzed hd Z t).checked B _ _ _ = _
  unfold execute Search.checked Search.references Search.outputs
  simp only [frontier_eq hd Z t]
  rfl

end GMM.Full
end
#print axioms GMM.Full.decoded_runs
#print axioms GMM.Full.candidate_info
#print axioms GMM.Full.output_eq
end PartFullGeometry

section PartFullVerify
noncomputable section
namespace GMM.Full
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree MeasureTheory
open GMM.Concrete (Param Target Chart)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d k n : ℕ} {B w : ℝ}
local instance (priority := high) : DecidableEq (Label d) := Classical.typeDecidableEq _

open GMM.Concrete (ready_of_good chart_anchors stop_accurate)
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
  have hv' := axis_spec hs (mt (terminal_snoc Z p a).mpr ht)
  refine ⟨_,u,z,(current hd Z p).act,_,_,_,_,hu,(current hd Z p).apply,?_,?_,
    hv'.1,region_snoc hd Z p a⟩
  · rw [← he]; exact ha'.1
  · rw [← he]; exact ha'.2

theorem good_repetitions (hB : 100 ≤ B) (hdb : (d:ℝ) ≤ B)
    (p : Path d) (hl : p.length < TreeCost.depth B w d k) (h : Hits t hd Z p) :
    ∃ G : Finset (Fin (VC.repetitions w)), Fintype.card (Fin (VC.repetitions w)) < 2 * G.card ∧
    (∀ r ∈ G, ∀ x ∈ runs hd Z k p r, ∃ i, dist (value B Z.G x) (truth hd Z t p i) ≤ (B^300)⁻¹) ∧
    (∀ i, w ≤ t.weight i ∧ Pilot.central (t.m i) (t.L i) B ⊆ region hd Z p → ∀ r ∈ G,
      ∃ x ∈ runs hd Z k p r, dist (value B Z.G x) (truth hd Z t p i) ≤ (B^300)⁻¹) := by
  rw [Fintype.card_fin]
  by_cases he : ready hd Z p
  · have hv : live hd Z k p := ⟨hl,he⟩
    obtain ⟨G,hG,hg⟩ := h.2
    have hc (r) (hr : r ∈ G) := Unwindow.local_list hB hdb
      (fun i => (current hd Z p).pd (t.m i) (t.L i) (t.hL i)) t.hw (hg r hr)
    refine ⟨G,hG,?_,?_⟩
    · intro r hr x hx
      have hh := mem_image_of_mem (value B Z.G) hx
      rw [decoded_runs hd Z k r hv] at hh
      obtain ⟨y,hy,he⟩ := mem_image.mp hh
      rw [←he]
      obtain ⟨i,_,hi⟩ := (hc r hr).sound y hy
      exact ⟨i,hi⟩
    · rintro i ⟨hw,hi⟩ r hr
      have hp := h.1.1 i hw hi
      obtain ⟨y,hy,hy'⟩ := (hc r hr).covers i hw (energy_from_pilot hd Z hp)
      have hy'' := mem_image_of_mem Concrete.decode hy
      rw [← decoded_runs hd Z k r hv] at hy''
      obtain ⟨x,hx,he⟩ := mem_image.mp hy''
      exact ⟨x,hx,he.symm ▸ (show dist (Concrete.decode y) (truth hd Z t p i) ≤ _ from hy')⟩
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
    (hroot : ¬finish []) (hstop : ∀ p, terminal Z p → finish p)
    (hcost : ∀ p i, finish p → loss p i ≤ (B^5)⁻¹ ∨
      (terminal Z p ∧ loss p i = dist (t.g i) (emit hd Z p)))
    (h : ∀ p, reachable hd Z k p → ¬finish p → p.length < TreeCost.depth B w d k ∧
      Hits t hd Z p) :
    letI := metric B Z.G
    (stopped hd Z t finish loss).Runs (runs hd Z k) B := by
  let _ := metric B Z.G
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
    have hu := transfer_bound hd Z (by linarith) hdb hr he (value B Z.G x) (truth hd Z t p i)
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
    exact keep_central (a := a) hd Z (by linarith) hdb hi hg (branch_info hd Z k hb ha.2.2).2.2
      (mt (hstop _) ht) hn
  · intro p a _ _ ht i hn
    change loss _ _ ≤ _
    rcases hcost _ i ht with h' | ⟨hs,he⟩
    · exact h'
    rw [he,emit_snoc]
    exact stop_accurate (x := selected Z a) _ _ _ _ (by linarith) ((terminal_snoc Z p a).mp hs) hn

theorem valid_tree (hB : 100 ≤ B) (hdb : (d:ℝ) ≤ B) (hw : 0 < w)
    (h : Success t hd Z (TreeCost.depth B w d k)) :
    letI := metric B Z.G
    TreeEvent.Valid (call hd Z t) t.g t.weight d B w := by
  let _ := metric B Z.G
  have hc := volume_charges hd Z t hB hdb hw h
  refine ⟨?_,hc,fun _ => Iff.rfl,fun _ _ _ => rfl⟩
  refine certify hd Z t hB hdb (terminal Z) (analyzed hd Z t).err (by simp [terminal])
    (fun _ => id) (fun _ _ ht => Or.inr ⟨ht,rfl⟩) ?_
  intro p hp hn
  have hl := (Pilot.depth_of_charges hc (by linarith) hw p ((valid_iff hd Z t p).mpr hp)).1 hn
  exact ⟨hl,h _ hp hn hl⟩

theorem execute_spec (hB : 100 ≤ B) (hdb : (d:ℝ) ≤ B) (hkb : (k:ℝ) ≤ B) (hw : 0 < w)
    (h : Success t hd Z (TreeCost.depth B w d k)) :
    TreeEvent.Good t.g t.weight B w (execute hd Z k) := by
  let _ := metric B Z.G
  rw [← output_eq hd Z t]
  exact TreeEvent.valid_output (valid_tree hd Z t hB hdb hw h) (by linarith) hw hkb

theorem execute_length (k : ℕ) : (execute hd Z k).length ≤ k :=
  let _ := metric B Z.G
  TreeEvent.length_output ⟨program hd Z k,_,runs hd Z k,emit hd Z⟩ d B w


variable (hd : 0 < d) (Z : Data d n B w) (k : ℕ)

theorem level (j : ℕ) (p : Path d) :
    p ∈ front hd Z k j ↔ reachable hd Z k p ∧ p.length = j := by
  let _ := metric B Z.G
  unfold front
  induction j generalizing p with
  | zero =>
    rw [Search.frontier,mem_singleton]
    constructor
    · rintro rfl
      exact ⟨by simp [reachable,Edge],rfl⟩
    exact fun h => List.length_eq_zero_iff.mp h.2
  | succ j ih =>
    rw [Search.frontier,mem_biUnion]
    constructor
    · rintro ⟨q,hq,hp⟩
      obtain ⟨hv,hl⟩ := (ih q).mp hq
      split at hp
      · simp at hp
      next ht =>
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
        refine ⟨?_,by simp [hl]⟩
        intro r b he
        rcases edge_snoc he with he | ⟨rfl,rfl⟩
        · exact hv _ _ he
        · exact ⟨ht,ha⟩
    rintro ⟨hv,hl⟩
    have hr := List.reverse_reverse p
    cases he : p.reverse with
    | nil =>
      rw [he,List.reverse_nil] at hr
      rw [←hr] at hl
      simp at hl
    | cons a q =>
      rw [he,List.reverse_cons] at hr
      subst p
      obtain ⟨ht,ha⟩ := hv q.reverse a (edge_last _ _)
      have hv' : reachable hd Z k q.reverse := fun r b e => hv _ _ (e.extend _)
      refine ⟨q.reverse,(ih _).mpr ⟨hv',by simpa using hl⟩,?_⟩
      rw [ite_eq_right (show ¬(program hd Z k).terminal q.reverse from ht)]
      exact mem_image.mpr ⟨a,ha,rfl⟩

/-- Width of the next frontier needs success only at strictly earlier levels.
No estimate for the conditional distribution of a selected chart is assumed. -/
theorem prefix_width {k : ℕ} (t : Target d k) (hB : 100 ≤ B)
    (hdb : (d:ℝ) ≤ B) (hk : 1 ≤ k) (hkb : (k:ℝ) ≤ B) {j : ℕ}
    (hj : j ≤ TreeCost.depth B w d k) (h : Success t hd Z j) :
    (front hd Z k j).card ≤ k := by
  let _ := metric B Z.G
  cases j with
  | zero => simpa [front,Search.frontier] using hk
  | succ j =>
    let fin := fun p : Path d => terminal Z p ∨ j+1 ≤ p.length
    let loss := fun p i => if j+1 ≤ p.length then 0 else (analyzed hd Z t).err p i
    have hb : 0 < B := by linarith
    have hr : (stopped hd Z t fin loss).Runs (runs hd Z k) B := by
      refine certify hd Z t hB hdb fin loss (by simp [fin,terminal])
        (fun _ ht => Or.inl ht) ?_ ?_
      · intro p i hp
        by_cases hl : j+1 ≤ p.length
        · left; simp only [loss,ite_eq_left hl]; positivity
        exact Or.inr ⟨hp.resolve_right hl,ite_eq_right hl⟩
      intro p hp hn
      have hl : p.length < j+1 := lt_of_not_ge (fun he => hn (Or.inr he))
      exact ⟨hl.trans_le hj,h _ hp (fun he => hn (Or.inl he)) hl⟩
    have ho := hr.toLocal (by linarith) (by simpa using hkb)
    refine le_trans ?_ (Fintype.card_fin k).le
    apply ho.level_width _ j
    intro p hp
    obtain ⟨hv,hl⟩ := (level hd Z k _ _).mp hp
    have good (q a) (e : Edge q a p) : ¬fin q ∧ a ∈ branches hd Z k q := by
      obtain ⟨hn,ha⟩ := hv _ _ e
      obtain ⟨u,rfl⟩ := e
      simp only [List.length_append,List.length_cons] at hl
      exact ⟨fun hh => hh.elim hn (by omega),ha⟩
    refine ⟨?_,hl⟩
    intro q a e
    refine ⟨(good _ _ e).1,?_,good _ _ e⟩
    obtain ⟨u,rfl⟩ := e
    exact fun r b er => good _ _ (er.extend _)


end GMM.Full
end
#print axioms GMM.Full.valid_tree
#print axioms GMM.Full.execute_spec
#print axioms GMM.Full.level
#print axioms GMM.Full.prefix_width
end PartFullVerify

section PartSamePast
noncomputable section
namespace GMM.Full
open Finset GMM.Tree GMM.Fit
open GMM.Concrete (Target)
open scoped Classical

variable {d n k j : ℕ} {B w : ℝ} {Z W : Data d n B w}

local instance (priority := high) pastLabelEq : DecidableEq (Label d) := Classical.typeDecidableEq _

/-- Only the direction addresses and their values on the prefix are fixed.
The remaining base points of the two tapes may differ. -/
def Agrees (Z W : Data d n B w) (j : ℕ) :=
  Z.shared = W.shared ∧ ∀ p : Path d, p.length < j →
    Z.pilots p = W.pilots p ∧ Z.index p = W.index p ∧ Z.directions p = W.directions p

theorem Agrees.symm (h : Agrees Z W j) : Agrees W Z j := by
  refine ⟨h.1.symm,?_⟩
  intro p hp
  obtain ⟨ha,hb,hc⟩ := h.2 p hp
  exact ⟨ha.symm,hb.symm,hc.symm⟩

private theorem edge_shorter {p q : Path d} {a : Cluster d} (he : Edge q a p) :
    q.length < p.length := by
  obtain ⟨t,rfl⟩ := he
  simp

private theorem prefix_dist {x y : Label d}
    (hx : value B Z.G x = value B W.G x) (hy : value B Z.G y = value B W.G y) :
    (letI := metric B Z.G; dist x y) = (letI := metric B W.G; dist x y) := by
  change dist (value B Z.G x) (value B Z.G y) = dist (value B W.G x) (value B W.G y)
  rw [hx,hy]

private theorem Agrees.run_value (h : Agrees Z W j) (hd : 0 < d) (k : ℕ)
    {p : Path d} (hp : p.length < j) {x : Label d}
    (hx : x ∈ univ.biUnion (runs hd Z k p)) : value B Z.G x = value B W.G x := by
  obtain ⟨r,_,hr⟩ := mem_biUnion.mp hx
  have he : Z.G (Z.index p r) = W.G (Z.index p r) := by
    have ha := congrFun (h.2 p hp).2.2 r
    rw [Data.directions,Data.directions,← (h.2 p hp).2.1] at ha
    exact ha
  rw [runs] at hr
  split at hr
  · exact encoded_index _ _ _ _ _ _ _ _ _ he x hr
  · exact (notMem_empty _ hr).elim

private theorem Agrees.candidate_value (h : Agrees Z W j) (hd : 0 < d) (k : ℕ)
    {p : Path d} (hp : p.length < j) {x : Label d}
    (hx : x ∈ candidates hd Z k p) : value B Z.G x = value B W.G x := by
  let _ := metric B Z.G
  have hm := (Tree.prune_spec (6*(B^300)⁻¹) (by positivity)
    (Tree.pool (runs hd Z k p) (B^300)⁻¹).toList).1 x hx
  exact h.run_value hd k hp (mem_filter.mp (mem_toList.mp hm)).1

private theorem Agrees.previous (h : Agrees Z W j) (hd : 0 < d) (k : ℕ)
    {p q : Path d} {a : Cluster d} (hp : p.length ≤ j) (hr : reachable hd Z k p)
    (he : Edge q a p) {x : Label d} (hx : x ∈ a) :
    value B Z.G x = value B W.G x := by
  let _ := metric B Z.G
  have ha : a ∈ components (kept hd Z k q) (B^120)⁻¹ := (hr q a he).2
  obtain ⟨v,_,heq⟩ := mem_image.mp ha
  rw [← heq] at hx
  exact h.candidate_value hd k ((edge_shorter he).trans_le hp)
    (mem_filter.mp (mem_component.mp hx).1).1

private theorem Agrees.choice (h : Agrees Z W j) (hd : 0 < d) (k : ℕ)
    {p q : Path d} {a : Cluster d} (hp : p.length ≤ j) (hr : reachable hd Z k p)
    (he : Edge q a p) : selected Z a = selected W a := by
  by_cases ha : a.Nonempty
  · exact h.previous hd k hp hr he (pick_mem ha)
  simp only [selected,pick,dite_eq_right ha,value]

private theorem earlier_path (hd : 0 < d) (k : ℕ) {p q : Path d} {a : Cluster d}
    (hr : reachable hd Z k p) (he : Edge q a p) : reachable hd Z k q := by
  obtain ⟨t,rfl⟩ := he
  exact fun u b he' => hr u b (he'.extend _)

theorem Agrees.region (h : Agrees Z W j) (hd : 0 < d) (k : ℕ) {p : Path d}
    (hp : p.length ≤ j) (hr : reachable hd Z k p) :
    Full.region hd Z p = Full.region hd W p := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p a ih =>
    have hl : p.length < j := by simpa using hp
    have hR := ih hl.le (earlier_path hd k hr (edge_last _ _))
    rw [region_snoc,region_snoc,Full.current,Full.current,hR,(h.2 p hl).1,
      h.choice hd k hp hr (edge_last _ _)]

theorem Agrees.terminal (h : Agrees Z W j) (hd : 0 < d) (k : ℕ) {p : Path d}
    (hp : p.length ≤ j) (hr : reachable hd Z k p) :
    Full.terminal Z p ↔ Full.terminal W p := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p a _ =>
    rw [terminal_snoc,terminal_snoc,h.choice hd k hp hr (edge_last _ _)]

theorem Agrees.current (h : Agrees Z W j) (hd : 0 < d) (k : ℕ) {p : Path d}
    (hp : p.length < j) (hr : reachable hd Z k p) :
    Full.current hd Z p = Full.current hd W p := by
  rw [Full.current,Full.current,h.region hd k hp.le hr,(h.2 p hp).1]

private theorem Agrees.runs (h : Agrees Z W j) (hd : 0 < d) (k : ℕ)
    {p : Path d} (hp : p.length < j) (hr : reachable hd Z k p) :
    Full.runs hd Z k p = Full.runs hd W k p := by
  have hl : live hd Z k p = live hd W k p := by
    rw [live,live,ready,ready,h.region hd k hp.le hr,(h.2 p hp).1]
  funext r
  simp only [Full.runs,hl,(h.2 p hp).2.1,(h.2 p hp).2.2,h.current hd k hp hr,h.1]

private theorem Agrees.candidates (h : Agrees Z W j) (hd : 0 < d) (k : ℕ)
    {p : Path d} (hp : p.length < j) (hr : reachable hd Z k p) :
    Full.candidates hd Z k p = Full.candidates hd W k p := by
  unfold Full.candidates
  rw [← h.runs hd k hp hr]
  exact vote_eq (metric B Z.G) (metric B W.G) (Full.runs hd Z k p) B
    (fun _ hx _ hy => prefix_dist (h.run_value hd k hp hx) (h.run_value hd k hp hy))

private theorem Agrees.passes (h : Agrees Z W j) (hd : 0 < d) (k : ℕ)
    {p : Path d} (hp : p.length < j) (hr : reachable hd Z k p)
    {x : Label d} (hx : x ∈ Full.candidates hd Z k p) :
    Full.passes hd Z p x ↔ Full.passes hd W p x := by
  refine forall_congr' fun q => forall_congr' fun a => forall_congr' fun he => ?_
  have ht : transfer hd Z p q = transfer hd W p q := by
    unfold transfer
    rw [h.current hd k hp hr,
      h.current hd k ((edge_shorter he).trans hp) (earlier_path hd k hr he)]
  refine exists_congr fun y => and_congr_right fun hy => ?_
  rw [ht,h.candidate_value hd k hp hx,h.previous hd k hp.le hr he hy]

private theorem Agrees.kept (h : Agrees Z W j) (hd : 0 < d) (k : ℕ)
    {p : Path d} (hp : p.length < j) (hr : reachable hd Z k p) :
    Full.kept hd Z k p = Full.kept hd W k p := by
  ext x
  rw [Full.kept,Full.kept,mem_filter,mem_filter,← h.candidates hd k hp hr]
  exact and_congr_right fun hx => h.passes hd k hp hr hx

theorem Agrees.branches (h : Agrees Z W j) (hd : 0 < d) (k : ℕ)
    {p : Path d} (hp : p.length < j) (hr : reachable hd Z k p) :
    Full.branches hd Z k p = Full.branches hd W k p := by
  unfold Full.branches
  rw [← h.kept hd k hp hr]
  refine components_eq (metric B Z.G) (metric B W.G) (Full.kept hd Z k p) B ?_
  intro x hx y hy
  exact prefix_dist (h.candidate_value hd k hp (mem_filter.mp hx).1)
    (h.candidate_value hd k hp (mem_filter.mp hy).1)

private theorem Agrees.reaches (h : Agrees Z W j) (hd : 0 < d) (k : ℕ)
    {p : Path d} (hp : p.length ≤ j) (hr : reachable hd Z k p) :
    reachable hd W k p := by
  intro q a he
  have hq := earlier_path hd k hr he
  have hl := (edge_shorter he).trans_le hp
  rw [← h.terminal hd k hl.le hq,← h.branches hd k hl hq]
  exact hr q a he

theorem Agrees.reachable (h : Agrees Z W j) (hd : 0 < d) (k : ℕ) {p : Path d}
    (hp : p.length ≤ j) : Full.reachable hd Z k p ↔ Full.reachable hd W k p :=
  ⟨h.reaches hd k hp,h.symm.reaches hd k hp⟩

theorem Agrees.success (h : Agrees Z W j) (hd : 0 < d) (t : Target d k)
    (hs : Success t hd Z j) : Success t hd W j := by
  intro p hr ht hp
  have hr' := (h.reachable hd k hp.le).mpr hr
  have hx := hs p hr' (mt (h.terminal hd k hp.le hr').mp ht) hp
  rw [Hits,h.region hd k hp.le hr',h.current hd k hp hr',h.1,(h.2 p hp).1,(h.2 p hp).2.2] at hx
  exact hx

#print axioms GMM.Full.Agrees.region
#print axioms GMM.Full.Agrees.terminal
#print axioms GMM.Full.Agrees.success
end GMM.Full
end
end PartSamePast

section PartFullStage
noncomputable section
namespace GMM.Full
open GMM.Fit
open GMM.Concrete (Observations Tape)

variable {d k n : ℕ} {B w : ℝ}

abbrev Input (k d n : ℕ) (B w : ℝ) := Concrete.Input k d n B w

variable (hd : 0 < d) (hk : 0 < k)

/-- Allocate the current level's pilot samples and direction addresses
by the same slot assignment. Directions are read from the original tape. -/
def advance (Z : Data d n B w) (j : Fin (TreeCost.depth B w d k))
    (u : Fin k → Observations d B w) : Data d n B w :=
  let a := slot hk (front hd Z k j.val)
  ⟨Z.shared, fun p => if p.length = j.val then u (a p) else Z.pilots p,
    Z.G, fun p => if p.length = j.val then fun r => point j (a p) r else Z.index p⟩

def stage (s : Fin n → V d) (z : Tape k d B w) : ℕ → Data d n B w
  | 0 => ⟨s,fun _ => 0,bases z,fun _ _ => 0⟩
  | j+1 =>
    let Z := stage s z j
    if hj : j < TreeCost.depth B w d k then
      advance hd hk Z ⟨j,hj⟩ (z ⟨j,hj⟩).1
    else Z

theorem stage_shared (s : Fin n → V d) (z : Tape k d B w) (j : ℕ) :
    (stage hd hk s z j).shared = s := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [stage]
    split <;> exact ih

theorem stage_bases (s : Fin n → V d) (z : Tape k d B w) (j : ℕ) :
    (stage hd hk s z j).G = bases z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [stage]
    split <;> exact ih

def coarse (x : Input k d n B w) :=
  execute hd (stage hd hk x.1 x.2 (TreeCost.depth B w d k)) k

#print axioms GMM.Full.stage_shared
#print axioms GMM.Full.stage_bases
end GMM.Full
end
end PartFullStage

section PartFullMeas
noncomputable section
namespace GMM.Full
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree MeasureTheory
open GMM.Concrete (Param Chart MeasChart chart_measurable)
open GMM.Direction (Fibers)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d n : ℕ} {B w : ℝ} {X : Type*} [MeasurableSpace X] {Z : X → Data d n B w}

/-- Continuous base directions are measurable and the choice of which
direction to use at a given node has countable range. -/
structure RandomData (Z : X → Data d n B w) : Prop where
  common : Measurable (fun x => (Z x).shared)
  pilot : ∀ p, Measurable (fun x => (Z x).pilots p)
  bases : Measurable (fun x => (Z x).G)
  index : ∀ p r, Fibers (fun x => (Z x).index p r)

variable (h : RandomData Z) (hd : 0 < d)
include h

theorem RandomData.direction (p : Path d) (r : Fin (VC.repetitions w)) :
    Measurable (fun x => (Z x).directions p r) :=
  (h.index p r).elim (fun i x => (Z x).G i) (fun _ => h.bases.eval)

theorem RandomData.choice (a : Cluster d) : MP (fun x => selected (Z x) a) :=
  value_measurable h.bases B (pick a)

theorem RandomData.metric_meas (a b : Label d) :
    Measurable (fun x => letI := metric B (Z x).G; dist a b) :=
  (value_measurable h.bases B a).dist (value_measurable h.bases B b)

theorem RandomData.terminal_meas (p : Path d) : MeasurableSet {x | terminal (Z x) p} := by
  induction p using List.reverseRecOn with
  | nil => exact MeasurableSet.empty
  | append_singleton p a _ =>
    simp_rw [terminal_snoc]
    exact stop_measurable (f := fun x => selected (Z x) a) (h.choice a).2 B

/-- Region membership at a measurable query point. Both the slab
direction and the slab offset are recomputed from continuous data. -/
theorem RandomData.region_meas (p : Path d) : ∀ y : X → V d, Measurable y →
    MeasurableSet {x | y x ∈ region hd (Z x) p} := by
  induction p using List.reverseRecOn with
  | nil => exact fun _ _ => MeasurableSet.univ
  | append_singleton p a ih =>
    have hf : MeasChart (fun x => current hd (Z x) p) :=
      (chart_measurable hd (h.pilot p) (R := fun x => region hd (Z x) p)
        (fun i => ih _ (h.pilot p).eval)).2
    intro y hy
    simp_rw [region_snoc]
    let v := fun x => axis B (selected (Z x) a)
    have hv : Measurable v := axis_measurable (f := fun x => selected (Z x) a) (h.choice a).2 B
    have hm := hf.act hy
    have hn : Measurable (fun x => Lift.nrm ((current hd (Z x) p).act (y x))) :=
      (Finset.measurable_sum _ (fun i _ => hm.eval.pow_const (2:ℕ))).sqrt
    have hs : Measurable (fun x => v x ⬝ᵥ (current hd (Z x) p).act (y x)) :=
      Finset.measurable_sum _ (fun i _ => hv.eval.mul hm.eval)
    have ho : Measurable (fun x => v x ⬝ᵥ (selected (Z x) a).mean) :=
      Finset.measurable_sum _ (fun i _ => hv.eval.mul (h.choice a).1.eval)
    exact (ih y hy).inter ((measurableSet_le hn measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp (hs.sub ho)) measurable_const))

theorem RandomData.chart_meas (p : Path d) :
    MeasurableSet {x | ready hd (Z x) p} ∧ MeasChart (fun x => current hd (Z x) p) :=
  chart_measurable hd (R := fun x => region hd (Z x) p) (h.pilot p)
    (fun _i => h.region_meas hd p _ (h.pilot p).eval)

theorem RandomData.runs_fibers (k : ℕ) (p : Path d) :
    Fibers (fun x => runs hd (Z x) k p) := by
  have hr := h.chart_meas hd p
  have hl : MeasurableSet {x | live hd (Z x) k p} :=
    (MeasurableSet.const _).inter hr.1
  apply Fibers.all
  intro r
  have hf := encoded_fibers (h.index p r) (h.direction p r) hr.2.coord h.common k B w
  exact hf.bind (fun S x => if live hd (Z x) k p then S else ∅) (fun _ => Fibers.branch hl _ _)

#print axioms RandomData.runs_fibers

theorem RandomData.pass_meas (p : Path d) (u : Label d) :
    MeasurableSet {x | passes hd (Z x) p u} := by
  let P := fun (l : Path d) => {x | ∀ q a, Edge q a l →
    ∃ y ∈ a, dist (transfer hd (Z x) p q (value B (Z x).G u)) (value B (Z x).G y) ≤ (B^120)⁻¹/4}
  suffices hh : ∀ l, MeasurableSet (P l) from hh p
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    have he : P [] = Set.univ := by ext x; simp [P,Edge]
    rw [he]; exact MeasurableSet.univ
  | append_singleton l a ih =>
    have he : P (l ++ [a]) = P l ∩ ⋃ y ∈ a, {x |
        dist (transfer hd (Z x) p l (value B (Z x).G u)) (value B (Z x).G y) ≤ (B^120)⁻¹/4} := by
      ext x
      simp only [P,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_iUnion,exists_prop]
      constructor
      · intro ht
        exact ⟨fun q c e => ht q c (e.extend _),ht l a (edge_last _ _)⟩
      rintro ⟨ht,ha⟩ q c he
      rcases edge_snoc he with e | ⟨rfl,rfl⟩
      · exact ht q c e
      · exact ha
    rw [he]
    have ht := (value_measurable h.bases B u).reframe (h.chart_meas hd p).2 (h.chart_meas hd l).2
    exact ih.inter (MeasurableSet.biUnion a.countable_toSet fun y _ =>
      measurableSet_le (ht.dist (value_measurable h.bases B y)) measurable_const)

theorem RandomData.branches_fibers (k : ℕ) (p : Path d) :
    Fibers (fun x => branches hd (Z x) k p) := by
  let m := fun x => metric B (Z x).G
  have hc : Fibers (fun x => candidates hd (Z x) k p) :=
    vote_fibers m (h.metric_meas) B (h.runs_fibers hd k p)
  have ht : Fibers (fun x => kept hd (Z x) k p) :=
    hc.bind (fun S x => S.filter (passes hd (Z x) p))
      (fun S => Fibers.filter S (p := fun x => passes hd (Z x) p) (h.pass_meas hd p))
  exact components_fibers m (h.metric_meas) B ht

#print axioms RandomData.branches_fibers

theorem RandomData.emit_meas (p : Path d) : Measurable (fun x => emit hd (Z x) p) := by
  induction p using List.reverseRecOn with
  | nil => exact measurable_const
  | append_singleton p a _ =>
    simp_rw [emit_snoc]
    exact (h.choice a).emit (h.chart_meas hd p).2

theorem RandomData.front (k j : ℕ) :
    Fibers (fun x => GMM.Full.front hd (Z x) k j) :=
  frontier_fibers (fun x => metric B (Z x).G) (fun x => program hd (Z x) k)
    B h.terminal_meas (h.branches_fibers hd k) j

theorem RandomData.execute (k : ℕ) :
    Measurable (fun x => (GMM.Full.execute hd (Z x) k).length) ∧
    ∀ i : ℕ, Measurable (fun x => ((GMM.Full.execute hd (Z x) k)[i]?).getD
      (⟨1,0,by simp⟩ : Component d)) :=
  execute_measurable (fun x => metric B (Z x).G) (fun x => program hd (Z x) k)
    B (TreeEvent.initial d B w) (TreeEvent.minimum B w) h.terminal_meas
    (h.branches_fibers hd k) (fun x => emit hd (Z x)) (h.emit_meas hd)

#print axioms RandomData.front
#print axioms RandomData.execute
end GMM.Full
end
end PartFullMeas

section PartStageMeas
noncomputable section
namespace GMM.Full
open GMM.Fit GMM.Gaussian GMM.Direction MeasureTheory
variable {d k : ℕ} (hd : 0 < d) (hk : 0 < k)

/-- The discrete frontier selects each new pilot slot. The direction
addresses use the same slot, with all direction vectors left unchanged. -/
theorem stage_measurable (B w : ℝ) (n j : ℕ) :
    RandomData (fun x : Input k d n B w => stage hd hk x.1 x.2 j) := by
  induction j with
  | zero =>
    exact ⟨measurable_fst,fun _ => measurable_const,
      (bases_measurable k d B w).comp measurable_snd,fun _ _ => Fibers.const _⟩
  | succ j ih =>
    by_cases hj : j < TreeCost.depth B w d k
    · let i : Fin (TreeCost.depth B w d k) := ⟨j,hj⟩
      have hf := ih.front hd k j
      have hm : Measurable (fun x : Input k d n B w => x.2 i) :=
        (measurable_pi_apply i).comp measurable_snd
      simp only [stage,dite_eq_left hj]
      refine ⟨ih.common,?_,ih.bases,?_⟩
      · intro p
        by_cases hp : p.length = j
        · simp only [advance,ite_eq_left hp]
          exact hf.elim (fun F x => (x.2 i).1 (slot hk F p)) (fun F =>
            (measurable_pi_apply (slot hk F p)).comp hm.fst)
        simp only [advance,ite_eq_right hp]
        exact ih.pilot p
      intro p r
      by_cases hp : p.length = j
      · simp only [advance,ite_eq_left hp]
        exact hf.map (fun F => point i (slot hk F p) r)
      simp only [advance,ite_eq_right hp]
      exact ih.index p r
    simp only [stage,dite_eq_right hj]
    exact ih

theorem coarse_measurable (B w : ℝ) (n : ℕ) :
    Measurable (fun x : Input k d n B w => (coarse hd hk x).length) ∧
      ∀ i : ℕ, Measurable (fun x : Input k d n B w =>
        ((coarse hd hk x)[i]?).getD (⟨1,0,by simp⟩ : Component d)) := by
  have hr := stage_measurable hd hk B w n (TreeCost.depth B w d k)
  exact hr.execute hd k

#print axioms GMM.Full.stage_measurable
#print axioms GMM.Full.coarse_measurable
end GMM.Full
end
end PartStageMeas

