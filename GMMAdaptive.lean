module
public import GMM
public import GMMExtras
public import GMMHermite
public import GMMNode
public import GMMSearch
public import GMMWindow

@[expose] public section

section PartEarly
noncomputable section
namespace GMM.Concrete
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree MeasureTheory
open scoped Classical
variable {d k n : ℕ} {B w : ℝ}

variable (hd : 0 < d) (Z : Data d n B w) (k : ℕ)

theorem level (j : ℕ) (p : Path d) :
    p ∈ (program hd Z k).frontier B j ↔ reachable hd Z k p ∧ p.length = j := by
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
    ((program hd Z k).frontier B j).card ≤ k := by
  cases j with
  | zero => simpa [Search.frontier] using hk
  | succ j =>
    let fin := fun p : Path d => terminal B p ∨ j+1 ≤ p.length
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

end GMM.Concrete
end
#print axioms GMM.Concrete.level
#print axioms GMM.Concrete.prefix_width
end PartEarly

section PartExceptions
/-! At a fixed node, a pilot draw consists of independent labels and
Gaussian coordinates. The observations have the mixture law. The later
direction draw is independent of the chosen chart, and is rounded before
the finite reconstruction procedure. -/
noncomputable section
namespace GMM.Concrete
open MeasureTheory ProbabilityTheory GMM.Fit GMM.Gaussian GMM.Direction
open GMM.TreeCost GMM.Pilot Finset
variable {d k n : ℕ} {B w : ℝ}

abbrev PilotDraw (k d : ℕ) (B w : ℝ) :=
  (Fin (pilots B w) → Fin k) × (Fin (pilots B w) → Optimize.H d)

abbrev DirDraw (d : ℕ) (w : ℝ) := Fin (VC.repetitions w) → V d

def dirLaw (d : ℕ) (w : ℝ) : Measure (DirDraw d w) :=
  Measure.pi fun _ : Fin (VC.repetitions w) => uniformCube (volume : Measure (V d))

instance dirLaw_probability (d : ℕ) (w : ℝ) : IsProbabilityMeasure (dirLaw d w) := by
  have _ := probability_cube (volume : Measure (V d))
  unfold dirLaw
  infer_instance

namespace Target
variable (t : Target d k)

instance law_probability : IsProbabilityMeasure t.law :=
  Component.mixtureLaw_probability t.g t.weight t.hw t.total

def labelLaw : Measure (Fin k) :=
  ∑ i, ENNReal.ofReal (t.weight i) • Measure.dirac i

instance labelLaw_probability : IsProbabilityMeasure t.labelLaw := by
  refine ⟨?_⟩
  rw [labelLaw,Measure.finsetSum_apply]
  simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => t.hw i),t.total,ENNReal.ofReal_one]

theorem label_mass (i : Fin k) : t.labelLaw.real {i} = t.weight i := by
  rw [Measure.real_def,labelLaw,Measure.finsetSum_apply]
  simp [Measure.smul_apply,Set.indicator,ENNReal.toReal_ofReal (t.hw i)]

def pilotLaw (B w : ℝ) : Measure (PilotDraw k d B w) :=
  (batch (pilots B w) t.labelLaw).prod (batch (pilots B w) (stdGaussian (Optimize.H d)))

instance pilotLaw_probability (B w : ℝ) : IsProbabilityMeasure (t.pilotLaw B w) := by
  unfold pilotLaw
  infer_instance

theorem pilot_observations (B w : ℝ) :
    MeasurePreserving (fun x : PilotDraw k d B w => observation x.1 x.2 t.m t.L)
      (t.pilotLaw B w) (batch (pilots B w) t.law) :=
  Component.pilot_law_ofFactor t.labelLaw t.g t.weight t.label_mass t.m t.L t.hL
    (fun _ => rfl) (pilots B w)

theorem pilot_bound {R : Set (V d)} (hR : IsClosed R)
    (hB : 20001 ≤ B) (hw : 0 < w) (hu : w ≤ 1)
    (hd : 0 < d) (hdb : (d:ℝ) ≤ B) (hk : (k:ℝ) ≤ B) :
    ∃ E : Set (PilotDraw k d B w), MeasurableSet E ∧ (t.pilotLaw B w).real E ≤ 15*w^3/B^14 ∧
      ∀ x ∉ E, PilotHit t B w R (observation x.1 x.2 t.m t.L) := by
  obtain ⟨E,hE,he,ho⟩ := pilot_concentration t.labelLaw t.m t.L t.hL hR hB hw hu hd hdb hk
  refine ⟨E,hE,he,?_⟩
  intro x hx
  obtain ⟨hg,hi⟩ := ho x hx
  refine ⟨?_,x.1,x.2,rfl,hi⟩
  intro i hw' hcent
  exact hg i (by rw [t.label_mass]; exact hw') hcent _ _ (retained_range _ _)

theorem dir_bound (f : Chart d) (s : Fin n → V d) (hs : VC.Accurate k t.law B w s)
    (hB : 20001 ≤ B) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hdB : (d:ℝ) ≤ B/2) (hkB : 2000000*(k:ℝ) ≤ B) (hw : 0 < w) (hu : w ≤ 1) :
    ∃ E : Set (DirDraw d w), MeasurableSet E ∧ (dirLaw d w).real E ≤ w^3/B^15 ∧
      ∀ g ∉ E, DirHit t B w f s (fun i => snap B (g i)) := by
  have model := f.window t.m t.L t.hL t.weight t.hw t.total (by linarith : 0 < B)
  have hO : ∀ M, Bisection.Valid (problem k d B w M) (decideBox k d B w M) :=
    fun M => Classical.choose_spec (oracle_exists k d B w M)
  obtain ⟨E,hE,he,ho⟩ := VC.snapped_boosted_oracle_list (n := n) volume hO model
    hB hk hd hdB hkB hw hu
  refine ⟨E,hE,he,?_⟩
  intro g hg
  obtain ⟨G,hG,hg'⟩ := ho g hg
  exact ⟨G,hG,fun i hi => (hg' i hi s hs).2⟩

end Target
end GMM.Concrete
end
#print axioms GMM.Concrete.Target.pilot_observations
#print axioms GMM.Concrete.Target.pilot_bound
#print axioms GMM.Concrete.Target.dir_bound
end PartExceptions

section PartTapes
/-! The learner observes the pilot vectors at each level, along with the
independent cube draws. The component labels and latent coordinates are
only used in the probability analysis. -/
noncomputable section
namespace GMM.Concrete
open MeasureTheory GMM.Fit

abbrev Observations (d : ℕ) (B w : ℝ) := Fin (TreeCost.pilots B w) → V d

abbrev Tape (k d : ℕ) (B w : ℝ) :=
  Fin (TreeCost.depth B w d k) → (Fin k → Observations d B w) × (Fin k → DirDraw d w)

abbrev LatentTape (k d : ℕ) (B w : ℝ) :=
  Fin (TreeCost.depth B w d k) → (Fin k → PilotDraw k d B w) × (Fin k → DirDraw d w)

namespace Target
variable {d k : ℕ} (t : Target d k) (B w : ℝ)

def see (z : LatentTape k d B w) : Tape k d B w :=
  fun j => (fun i => Pilot.observation ((z j).1 i).1 ((z j).1 i).2 t.m t.L, (z j).2)

def latentLaw : Measure (LatentTape k d B w) :=
  Measure.pi fun _ : Fin (TreeCost.depth B w d k) =>
    (Measure.pi fun _ : Fin k => t.pilotLaw B w).prod (Measure.pi fun _ : Fin k => dirLaw d w)

def tapeLaw : Measure (Tape k d B w) :=
  Measure.pi fun _ : Fin (TreeCost.depth B w d k) =>
    (Measure.pi fun _ : Fin k => Pilot.batch (TreeCost.pilots B w) t.law).prod
      (Measure.pi fun _ : Fin k => dirLaw d w)

instance latentLaw_probability : IsProbabilityMeasure (t.latentLaw B w) := by
  unfold latentLaw
  infer_instance

instance tapeLaw_probability : IsProbabilityMeasure (t.tapeLaw B w) := by
  unfold tapeLaw
  infer_instance

/-- Observing all pilots, with their slots and levels retained, gives
the same joint law as drawing independent mixture samples directly. -/
theorem see_law : MeasurePreserving (t.see B w) (t.latentLaw B w) (t.tapeLaw B w) := by
  let obs := fun x : PilotDraw k d B w => Pilot.observation x.1 x.2 t.m t.L
  let allObs := fun (z : Fin k → PilotDraw k d B w) i => obs (z i)
  have hm : MeasurePreserving allObs
      (Measure.pi fun _ : Fin k => t.pilotLaw B w)
      (Measure.pi fun _ : Fin k => Pilot.batch (TreeCost.pilots B w) t.law) :=
    measurePreserving_pi _ _ (f := fun _ => obs) (fun _ => t.pilot_observations B w)
  have hp := hm.prod (MeasurePreserving.id (Measure.pi fun _ : Fin k => dirLaw d w))
  unfold latentLaw tapeLaw
  exact measurePreserving_pi _ _ (f := fun _ : Fin (TreeCost.depth B w d k) =>
    Prod.map allObs (id : (Fin k → DirDraw d w) → _)) (fun _ => hp)

end Target
end GMM.Concrete
end
#print axioms GMM.Concrete.Target.see_law
end PartTapes

section PartPrefix
noncomputable section
namespace GMM.Concrete
open GMM.Tree Finset
open scoped Classical
variable {d n k i j : ℕ} {B w : ℝ} {Z W : Data d n B w}

/-- Equal shared observations and equal fresh draws strictly before level j. -/
def Agrees (Z W : Data d n B w) (j : ℕ) :=
  Z.shared = W.shared ∧ ∀ p : Path d, p.length < j →
    Z.pilots p = W.pilots p ∧ Z.directions p = W.directions p

theorem Agrees.mono (h : Agrees Z W j) (hi : i ≤ j) : Agrees Z W i :=
  ⟨h.1,fun p hp => h.2 p (hp.trans_le hi)⟩

theorem Agrees.region (h : Agrees Z W j) (hd : 0 < d) {p : Path d} (hp : p.length ≤ j) :
    Concrete.region hd Z p = Concrete.region hd W p := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p a ih =>
    have hl : p.length < j := by simpa using hp
    have hR := ih hl.le
    rw [region_snoc,region_snoc,Concrete.current,Concrete.current,hR,(h.2 p hl).1]

theorem Agrees.current (h : Agrees Z W j) (hd : 0 < d) {p : Path d} (hp : p.length < j) :
    Concrete.current hd Z p = Concrete.current hd W p := by
  rw [Concrete.current,Concrete.current,h.region hd hp.le,(h.2 p hp).1]

private theorem shorter {p q : Path d} {a : Cluster d} (he : Edge q a p) :
    q.length < p.length := by
  obtain ⟨t,rfl⟩ := he
  simp

theorem Agrees.runs (h : Agrees Z W j) (hd : 0 < d) (k : ℕ) {p : Path d}
    (hp : p.length < j) : Concrete.runs hd Z k p = Concrete.runs hd W k p := by
  have hl : live hd Z k p = live hd W k p := by
    rw [live,live,ready,ready,h.region hd hp.le,(h.2 p hp).1]
  funext r
  simp only [Concrete.runs,hl,h.current hd hp,(h.2 p hp).2,raw,h.1]

theorem Agrees.branches (h : Agrees Z W j) (hd : 0 < d) (k : ℕ) {p : Path d}
    (hp : p.length < j) : Concrete.branches hd Z k p = Concrete.branches hd W k p := by
  have ht {q : Path d} {a : Cluster d} (he : Edge q a p) :
      transfer hd Z p q = transfer hd W p q := by
    unfold transfer
    rw [h.current hd hp,h.current hd ((shorter he).trans hp)]
  have hh : passes hd Z p = passes hd W p := by
    funext x
    apply propext
    constructor
    · intro hx q a he
      rw [← ht he]
      exact hx q a he
    · intro hx q a he
      rw [ht he]
      exact hx q a he
  simp only [Concrete.branches,kept,candidates,h.runs hd k hp,hh]

theorem Agrees.reachable (h : Agrees Z W j) (hd : 0 < d) (k : ℕ) {p : Path d}
    (hp : p.length ≤ j) : Concrete.reachable hd Z k p ↔ Concrete.reachable hd W k p := by
  constructor
  · intro hx q a he
    rw [← h.branches hd k ((shorter he).trans_le hp)]
    exact hx q a he
  · intro hx q a he
    rw [h.branches hd k ((shorter he).trans_le hp)]
    exact hx q a he

theorem Agrees.success (h : Agrees Z W j) (hd : 0 < d) (t : Target d k)
    (hs : Success t hd Z j) : Success t hd W j := by
  intro p hr ht hp
  have hx := hs p ((h.reachable hd k hp.le).mpr hr) ht hp
  rw [Hits,h.region hd hp.le,h.current hd hp,h.1,(h.2 p hp).1,(h.2 p hp).2] at hx
  exact hx

#print axioms GMM.Concrete.Agrees.success
end GMM.Concrete
end
end PartPrefix

section PartAllocation
noncomputable section
namespace GMM.Concrete
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree MeasureTheory
open scoped Classical
variable {d k n : ℕ} {B w : ℝ}

/-- Since the frontier has at most k members on a successful prefix, every
parent then gets its own disjoint batch. Overflows return the empty list
under the checked width test. Slot zero makes the definition total. -/
def slot (hk : 0 < k) (F : Finset (Path d)) (p : Path d) : Fin k :=
  if h : p ∈ F ∧ F.card ≤ k then Fin.castLE h.2 (F.equivFin ⟨p,h.1⟩) else ⟨0,hk⟩

theorem distinct_slots (hk : 0 < k) (F : Finset (Path d)) (hF : F.card ≤ k) :
    Set.InjOn (slot hk F) (↑F : Set (Path d)) := by
  intro p hp q hq he
  rw [slot,dite_eq_left ⟨hp,hF⟩,slot,dite_eq_left ⟨hq,hF⟩] at he
  have h : F.equivFin ⟨p,hp⟩ = F.equivFin ⟨q,hq⟩ :=
    Fin.ext (congrArg (fun (x : Fin k) => x.val) he)
  exact congrArg Subtype.val (F.equivFin.injective h)

variable (hd : 0 < d) (hk : 0 < k)

def advance (Z : Data d n B w) (j : ℕ)
    (u : (Fin k → Observations d B w) × (Fin k → DirDraw d w)) : Data d n B w :=
  let a := slot hk ((program hd Z k).frontier B j)
  ⟨Z.shared,fun p => if p.length = j then u.1 (a p) else Z.pilots p,
    fun p => if p.length = j then fun r => Direction.snap B (u.2 (a p) r)
      else Z.directions p⟩

theorem advance_agrees (Z : Data d n B w) (j : ℕ)
    (u : (Fin k → Observations d B w) × (Fin k → DirDraw d w)) :
    Agrees Z (advance hd hk Z j u) j := by
  refine ⟨rfl,fun p hp => ?_⟩
  simp [advance,hp.ne]

def stage (s : Fin n → V d) (z : Tape k d B w) : ℕ → Data d n B w
  | 0 => ⟨s,fun _ => 0,fun _ => 0⟩
  | j+1 => let Z := stage s z j
           if hj : j < TreeCost.depth B w d k then advance hd hk Z j (z ⟨j,hj⟩) else Z

theorem stage_shared (s : Fin n → V d) (z : Tape k d B w) (j : ℕ) :
    (stage hd hk s z j).shared = s := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [stage]
    split <;> exact ih

theorem stage_eq (s : Fin n → V d) {z z' : Tape k d B w} (j : ℕ)
    (he : ∀ i : Fin (TreeCost.depth B w d k), i.val < j → z' i = z i) :
    stage hd hk s z' j = stage hd hk s z j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [stage,stage,ih (fun i hi => he i (by omega))]
    split
    next h => rw [he ⟨j,h⟩ (Nat.lt_succ_self j)]
    · rfl

abbrev Input (k d n : ℕ) (B w : ℝ) := (Fin n → V d) × Tape k d B w

def coarse (x : Input k d n B w) :=
  execute hd (stage hd hk x.1 x.2 (TreeCost.depth B w d k)) k

end GMM.Concrete
end
#print axioms GMM.Concrete.distinct_slots
#print axioms GMM.Concrete.stage_eq
end PartAllocation

section PartFrontierBound
noncomputable section
namespace GMM.Concrete
open MeasureTheory GMM.Fit Finset

private theorem union_budget {I X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} {b : ℝ}
    (F : Finset I) (hF : F.card ≤ k) (hb : 0 ≤ b)
    (E : I → Set X) (he : ∀ i, μ.real (E i) ≤ b) :
    μ.real (⋃ i ∈ F, E i) ≤ (k:ℝ)*b := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (sum_le_sum (fun i _ => he i)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hF) hb

/-- One pilot and one direction batch suffice at an entire frontier of
at most k nodes. Each relation between the chart and the direction event
is imposed after fixing the common pilot. -/
theorem Target.frontier_bound {d k n : ℕ} {B w : ℝ} (t : Target d k)
    (F : Finset (Path d)) (hF : F.card ≤ k) (R : Path d → Set (V d)) (hR : ∀ p, IsClosed (R p))
    (s : Fin n → V d) (hs : VC.Accurate k t.law B w s)
    (hB : 20001 ≤ B) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hdB : (d:ℝ) ≤ B/2) (hkB : 2000000*(k:ℝ) ≤ B) (hw : 0 < w) (hu : w ≤ 1) :
    ∃ A : Set (PilotDraw k d B w), (t.pilotLaw B w).real A ≤ (k:ℝ)*(15*w^3/B^14) ∧
      ∀ x ∉ A, ∃ D : Set (DirDraw d w), (dirLaw d w).real D ≤ (k:ℝ)*(w^3/B^15) ∧
        ∀ g ∉ D, ∀ p ∈ F,
          let u := Pilot.observation x.1 x.2 t.m t.L
          PilotHit t B w (R p) u ∧
            DirHit t B w (chart hd (R p) u) s (fun i => Direction.snap B (g i)) := by
  have hb : 0 < B := by linarith
  have hk' : (k:ℝ) ≤ B := by linarith [Nat.cast_nonneg (α := ℝ) k]
  choose A _mA hm ha using fun p => t.pilot_bound (hR p) hB hw hu hd (by linarith) hk'
  refine ⟨_,union_budget F hF (by positivity) A hm,?_⟩
  intro x hx
  let u := Pilot.observation x.1 x.2 t.m t.L
  choose D _mD hn hd' using fun p => t.dir_bound (chart hd (R p) u) s hs hB hk hd hdB hkB hw hu
  refine ⟨_,union_budget F hF (by positivity) D hn,?_⟩
  intro g hg p hp
  exact ⟨ha p x (fun h => hx (Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨hp,h⟩⟩)),
    hd' p g (fun h => hg (Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨hp,h⟩⟩))⟩

private theorem slot_budget {I X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} {b : ℝ}
    (F : Finset I) (hF : F.card ≤ k) (slot : I → Fin k) (hb : 0 ≤ b)
    (P : I → X → Prop)
    (h : ∀ i, ∃ E : Set X, MeasurableSet E ∧ μ.real E ≤ b ∧ ∀ x ∉ E, P i x) :
    ∃ A : Set (Fin k → X), (Measure.pi fun _ : Fin k => μ).real A ≤ (k:ℝ)*b ∧
      ∀ x ∉ A, ∀ i ∈ F, P i (x (slot i)) := by
  choose E hE he hg using h
  let A := fun i => {x : Fin k → X | x (slot i) ∈ E i}
  have ha (i : I) : (Measure.pi fun _ : Fin k => μ).real (A i) ≤ b := by
    have hm := measurePreserving_eval (fun _ : Fin k => μ) (slot i)
    exact le_trans (le_of_eq (congrArg ENNReal.toReal
      (hm.measure_preimage (hE i).nullMeasurableSet))) (he i)
  refine ⟨_,union_budget F hF hb A ha,?_⟩
  intro x hx i hi
  exact hg i _ fun hy => hx (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hy⟩⟩)

/-- Independent slots can be assigned using any past history. Conditioning
on all pilot slots first fixes the chart for each direction event. -/
theorem Target.slots_bound {d k n : ℕ} {B w : ℝ} (t : Target d k)
    (F : Finset (Path d)) (hF : F.card ≤ k) (slot : Path d → Fin k)
    (R : Path d → Set (V d)) (hR : ∀ p, IsClosed (R p))
    (s : Fin n → V d) (hs : VC.Accurate k t.law B w s)
    (hB : 20001 ≤ B) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hdB : (d:ℝ) ≤ B/2) (hkB : 2000000*(k:ℝ) ≤ B) (hw : 0 < w) (hu : w ≤ 1) :
    ∃ A : Set (Fin k → PilotDraw k d B w),
      (Measure.pi fun _ : Fin k => t.pilotLaw B w).real A ≤ (k:ℝ)*(15*w^3/B^14) ∧
      ∀ x ∉ A, ∃ D : Set (Fin k → DirDraw d w),
        (Measure.pi fun _ : Fin k => dirLaw d w).real D ≤ (k:ℝ)*(w^3/B^15) ∧
        ∀ g ∉ D, ∀ p ∈ F,
          let u := Pilot.observation (x (slot p)).1 (x (slot p)).2 t.m t.L
          PilotHit t B w (R p) u ∧
            DirHit t B w (chart hd (R p) u) s (fun i => Direction.snap B (g (slot p) i)) := by
  have hb : 0 < B := by linarith
  have hk' : (k:ℝ) ≤ B := by linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨A,hm,ha⟩ := slot_budget (μ := t.pilotLaw B w) (b := 15*w^3/B^14)
    F hF slot (by positivity)
    (fun p x => PilotHit t B w (R p) (Pilot.observation x.1 x.2 t.m t.L))
    (fun p => t.pilot_bound (hR p) hB hw hu hd (by linarith) hk')
  refine ⟨A,hm,?_⟩
  intro x hx
  let u p := Pilot.observation (x (slot p)).1 (x (slot p)).2 t.m t.L
  obtain ⟨D,hn,hd'⟩ := slot_budget (μ := dirLaw d w) (b := w^3/B^15)
    F hF slot (by positivity)
    (fun p g => DirHit t B w (chart hd (R p) (u p)) s (fun i => Direction.snap B (g i)))
    (fun p => t.dir_bound (chart hd (R p) (u p)) s hs hB hk hd hdB hkB hw hu)
  exact ⟨D,hn,fun g hg p hp => ⟨ha x hx p hp,hd' g hg p hp⟩⟩

end GMM.Concrete
end
#print axioms GMM.Concrete.Target.frontier_bound
#print axioms GMM.Concrete.Target.slots_bound
end PartFrontierBound

section PartAdaptiveRun
noncomputable section
namespace GMM.Concrete
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree MeasureTheory
open scoped Classical
variable {d k n : ℕ} {B w : ℝ}

variable (t : Target d k) (hd : 0 < d) (hk : 0 < k)

def prefixOK (s : Fin n → V d) (j : ℕ) (z : LatentTape k d B w) :=
  Success t hd (stage hd hk s (t.see B w z) j) j

theorem next_level (s : Fin n → V d) (i : Fin (TreeCost.depth B w d k))
    (z : LatentTape k d B w) (h : prefixOK t hd hk s i.val z)
    (u : Fin k → PilotDraw k d B w) (g : Fin k → DirDraw d w)
    (hg : let Z := stage hd hk s (t.see B w z) i.val
          let F := (program hd Z k).frontier B i.val
          ∀ p ∈ F,
            let a := slot hk F p
            let y := Pilot.observation (u a).1 (u a).2 t.m t.L
            PilotHit t B w (region hd Z p) y ∧
            DirHit t B w (chart hd (region hd Z p) y) s (fun r => Direction.snap B (g a r)))
    (z' : LatentTape k d B w) (he : ∀ j, j < i → z' j = z j) (hi : z' i = (u,g)) :
    prefixOK t hd hk s (i.val+1) z' := by
  let Z := stage hd hk s (t.see B w z) i.val
  let v : (Fin k → Observations d B w) × (Fin k → DirDraw d w) :=
    (fun a => Pilot.observation (u a).1 (u a).2 t.m t.L,g)
  have hpre : stage hd hk s (t.see B w z') i.val = Z := by
    apply stage_eq
    intro j hj
    simp only [Target.see,he j hj]
  have hv : t.see B w z' i = v := by simp [Target.see,hi,v]
  unfold prefixOK
  rw [stage,dite_eq_left i.isLt,hpre,show (⟨i.val,i.isLt⟩ : Fin _) = i from rfl,hv]
  have ha := advance_agrees hd hk Z i.val v
  intro p hr hn hp
  by_cases ht : p.length < i.val
  · exact ha.success hd t h _ hr hn ht
  have hl : p.length = i.val := by omega
  have hm := (level hd Z k i.val p).mpr ⟨(ha.reachable hd k hl.le).mpr hr,hl⟩
  have hs : Z.shared = s := stage_shared _ _ _ _ _
  unfold Hits current
  rw [← ha.region hd hl.le,←ha.1,hs]
  simp only [advance,hl,ite_true,v]
  exact hg p hm

theorem conditional_bound (s : Fin n → V d) (hs : VC.Accurate k t.law B w s)
    (hB : 2000000*(d:ℝ)*k ≤ B) (hw : 0 < w) (hu : w ≤ 1)
    (E : Set (LatentTape k d B w)) (hE : MeasurableSet E)
    (hend : ∀ z, TreeEvent.Good t.g t.weight B w (coarse hd hk (s,t.see B w z)) → z ∉ E) :
    (t.latentLaw B w).real E ≤
      (TreeCost.depth B w d k : ℝ)*((k:ℝ)*(15*w^3/B^14) + (k:ℝ)*(w^3/B^15)) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hb : 2000000*(k:ℝ) ≤ B := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd') (Nat.cast_nonneg (α := ℝ) k)]
  have hdb : (d:ℝ) ≤ B/2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk') (Nat.cast_nonneg (α := ℝ) d)]
  have hB' : 20001 ≤ B := by linarith
  have hkb : (k:ℝ) ≤ B := by linarith
  have hp : 0 < B := by linarith
  refine adaptive_pi hE (by positivity) (by positivity) (prefixOK t hd hk s)
    (fun _ _ _ _ h => (Nat.not_lt_zero _ h).elim) ?_ ?_
  · intro z hz
    exact hend z (execute_spec hd _ t (by linarith) (by linarith) hkb hw hz)
  intro i z hz
  let Z := stage hd hk s (t.see B w z) i.val
  let F := (program hd Z k).frontier B i.val
  have hF : F.card ≤ k := prefix_width hd Z t (by linarith) (by linarith) hk hkb i.isLt.le hz
  obtain ⟨A,hA,hpilot⟩ := t.slots_bound F hF (slot hk F)
    (region hd Z) (fun p => (region_closed_convex hd Z p).1) s hs hB' hk hd hdb hb hw hu
  refine ⟨A,hA,fun u hu' => ?_⟩
  obtain ⟨D,hD,hdir⟩ := hpilot u hu'
  exact ⟨D,hD,fun g hg => next_level t hd hk s i z hz u g (hdir g hg)⟩

end GMM.Concrete
end
#print axioms GMM.Concrete.next_level
#print axioms GMM.Concrete.conditional_bound
end PartAdaptiveRun

section PartTreeMeas
noncomputable section
namespace GMM.Concrete
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree MeasureTheory
open scoped Classical
variable {d k n : ℕ} {B w : ℝ}

open GMM.Direction
variable {X : Type*} [MeasurableSpace X] {Z : X → Data d n B w}

structure RandomData (Z : X → Data d n B w) : Prop where
  common : Measurable (fun x => (Z x).shared)
  pilot : ∀ p, Measurable (fun x => (Z x).pilots p)
  direction : ∀ p r, Fibers (fun x => (Z x).directions p r)

variable (h : RandomData Z) (hd : 0 < d)
include h in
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
    let v := axis B (pick a)
    have hm := hf.act hy
    have hn : Measurable (fun x => Lift.nrm ((current hd (Z x) p).act (y x))) :=
      (Finset.measurable_sum _ (fun i _ => hm.eval.pow_const (2:ℕ))).sqrt
    have hs : Measurable (fun x => v ⬝ᵥ (current hd (Z x) p).act (y x)) :=
      Finset.measurable_sum _ (fun i _ => measurable_const.mul hm.eval)
    exact (ih y hy).inter ((measurableSet_le hn measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp (hs.sub_const (v ⬝ᵥ (pick a).mean))) measurable_const))

include h in
theorem RandomData.chart_meas (p : Path d) :
    MeasurableSet {x | ready hd (Z x) p} ∧ MeasChart (fun x => current hd (Z x) p) :=
  chart_measurable hd (R := fun x => region hd (Z x) p) (h.pilot p)
    (fun _i => h.region_meas hd p _ (h.pilot p).eval)

include h in
theorem RandomData.runs_fibers (k : ℕ) (p : Path d) :
    Fibers (fun x => runs hd (Z x) k p) := by
  have hr := h.chart_meas hd p
  have hl : MeasurableSet {x | live hd (Z x) k p} :=
    (MeasurableSet.const _).inter hr.1
  apply Fibers.all
  intro r
  have hf := observed_list_fibers (h.direction p r) hr.2.coord h.common k B w
  exact hf.bind (fun S x => if live hd (Z x) k p then
    (Unwindow.recovered B S).image decode else ∅) (fun _ => Fibers.branch hl _ _)

include h in
theorem RandomData.pass_meas (p : Path d) (u : Param d) :
    MeasurableSet {x | passes hd (Z x) p u} := by
  let P := fun (l : Path d) => {x | ∀ q a, Edge q a l →
    ∃ y ∈ a, dist (transfer hd (Z x) p q u) y ≤ (B^120)⁻¹/4}
  suffices hh : ∀ l, MeasurableSet (P l) from hh p
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    have he : P [] = Set.univ := by ext x; simp [P,Edge]
    rw [he]; exact MeasurableSet.univ
  | append_singleton l a ih =>
    have he : P (l ++ [a]) = P l ∩ ⋃ y ∈ a, {x |
        dist (transfer hd (Z x) p l u) y ≤ (B^120)⁻¹/4} := by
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
    exact ih.inter (MeasurableSet.biUnion a.countable_toSet fun y _ =>
      measurableSet_le ((h.chart_meas hd p).2.dist (h.chart_meas hd l).2 u y) measurable_const)

include h in
theorem RandomData.branches_fibers (k : ℕ) (p : Path d) :
    Fibers (fun x => branches hd (Z x) k p) := by
  have hc : Fibers (fun x => candidates hd (Z x) k p) :=
    (h.runs_fibers hd k p).map (fun L =>
      Tree.prune (6*(B^300)⁻¹) (Tree.pool L (B^300)⁻¹).toList)
  have ht : Fibers (fun x => kept hd (Z x) k p) :=
    hc.bind (fun S x => S.filter (passes hd (Z x) p))
      (fun S => Fibers.filter S (p := fun x => passes hd (Z x) p) (h.pass_meas hd p))
  exact ht.map (fun S => components S (B^120)⁻¹)

include h in
theorem RandomData.emit_meas (p : Path d) : Measurable (fun x => emit hd (Z x) p) := by
  induction p using List.reverseRecOn with
  | nil => exact measurable_const
  | append_singleton p a _ =>
    simp_rw [emit_snoc]
    have ht := (h.chart_meas hd p).2.emit (pick a)
    have hc : Measurable (fun x => Learner.coefficients
        (emitAt (current hd (Z x) p) (pick a))) := ht.1.prodMk ht.2
    rintro _ ⟨s,hs,rfl⟩
    exact hc hs

end GMM.Concrete
end
#print axioms GMM.Concrete.RandomData.branches_fibers
#print axioms GMM.Concrete.RandomData.emit_meas
end PartTreeMeas

section PartOutputMeas
noncomputable section
namespace GMM.Concrete
open Finset GMM.Fit GMM.Gaussian GMM.Tree MeasureTheory
open GMM.Direction (Fibers)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {X : Type*} [MeasurableSpace X] {d n : ℕ} {B w : ℝ} {Z : X → Data d n B w}

private theorem gather {ι A : Type*} [DecidableEq A] {f : X → ι → Finset A}
    (s : Finset ι) (hf : ∀ i, Fibers (fun x => f x i)) :
    Fibers (fun x => s.biUnion (f x)) := by
  have h := Fibers.all (f := fun x (i : s) => f x i.val) (fun i => hf i.val)
  have he : (fun x => s.biUnion (f x)) =
      (fun x => s.attach.biUnion (fun i => f x i.val)) := by
    funext x
    ext a
    simp
  rw [he]
  exact h.map (fun g => s.attach.biUnion g)

/-- The next level uses only the branches at the finitely many paths
that actually occur on the previous level. -/
theorem frontier_fibers (hd : 0 < d) (k : ℕ)
    (hb : ∀ p, Fibers (fun x => branches hd (Z x) k p)) (j : ℕ) :
    Fibers (fun x => (program hd (Z x) k).frontier B j) := by
  induction j with
  | zero =>
    simp only [Tree.Search.frontier]
    exact Fibers.const _
  | succ j ih =>
    let step := fun (x : X) (p : Path d) => if terminal B p then ∅
      else (branches hd (Z x) k p).image (fun a => p ++ [a])
    have hs (p : Path d) : Fibers (fun x => step x p) :=
      (hb p).map (fun C => if terminal B p then ∅ else C.image (fun a => p ++ [a]))
    simp only [Tree.Search.frontier]
    exact ih.bind (fun s x => s.biUnion (step x)) (fun s => gather s hs)

#print axioms GMM.Concrete.frontier_fibers

private theorem all_checks {ι : Type*} {P : X → ι → Prop} (s : Finset ι)
    (h : ∀ i, Fibers (fun x => P x i)) :
    Fibers (fun x => ∀ i ∈ s, P x i) := by
  have hf := Fibers.all (f := fun x (i : s) => P x i.val) (fun i => h i.val)
  have he : (fun x => ∀ i ∈ s, P x i) = (fun x => ∀ i : s, P x i.val) := by
    funext x
    simp
  rw [he]
  exact hf.map (fun Q => ∀ i, Q i)

/-- Abort checks depend only on the path lists, even when the emitted
Gaussian parameters vary continuously. -/
def checkedPaths (hd : 0 < d) (Z : Data d n B w) (k : ℕ) : List (Path d) :=
  Tree.Search.checked (program hd Z k) B (TreeEvent.initial d B w)
    (TreeEvent.minimum B w) id

private theorem same_if {α : Type*} {p : Prop} {s t : Decidable p} {a b : α} :
    @ite α p s a b = @ite α p t a b := by
  cases Subsingleton.elim s t
  rfl

theorem checkedPaths_fibers (hd : 0 < d) (k : ℕ)
    (hb : ∀ p, Fibers (fun x => branches hd (Z x) k p)) :
    Fibers (fun x => checkedPaths hd (Z x) k) := by
  let K := Fintype.card (Fin k)
  let D := Tree.Search.depthCap K (TreeEvent.initial d B w) (TreeEvent.minimum B w)
  let F := fun x j => (program hd (Z x) k).frontier B j
  have hF (j : ℕ) : Fibers (fun x => F x j) := frontier_fibers hd k hb j
  have hW := all_checks (P := fun x j => (F x (j+1)).card ≤ K) (range D)
    (fun j => (hF (j+1)).map fun s => s.card ≤ K)
  have hO := gather (f := fun x j => (F x j).filter (terminal B)) (range (D+1))
    (fun j => (hF j).map fun s => s.filter (terminal B))
  simp only [checkedPaths, Tree.Search.checked, Tree.Search.references, List.map_id]
  have h := hW.bind (fun ok x =>
    let l := ((program hd (Z x) k).outputs B D).toList
    if ok ∧ l.length ≤ K then l else [])
    (fun ok => hO.map fun s => if ok ∧ s.toList.length ≤ K then s.toList else [])
  convert h using 1
  funext x
  exact same_if

theorem execution_as_map (hd : 0 < d) (Z : Data d n B w) (k : ℕ) :
    execute hd Z k = (checkedPaths hd Z k).map (emit hd Z) := by
  simp only [execute, checkedPaths, Tree.Search.checked, Tree.Search.references,
    List.map_id, List.length_map]
  split <;> rfl

theorem execute_measurable (hd : 0 < d) (k : ℕ)
    (hb : ∀ p, Fibers (fun x => branches hd (Z x) k p))
    (he : ∀ p, Measurable (fun x => emit hd (Z x) p)) :
    Measurable (fun x => (execute hd (Z x) k).length) ∧
    ∀ i : ℕ, Measurable (fun x => ((execute hd (Z x) k)[i]?).getD
      (⟨1,0,by simp⟩ : Component d)) := by
  have hp := checkedPaths_fibers hd k hb
  simp only [execution_as_map, List.length_map, List.getElem?_map]
  refine ⟨(hp.map List.length).measurable, fun i => ?_⟩
  refine hp.elim (fun l x => (l[i]?.map (emit hd (Z x))).getD
    (⟨1,0,by simp⟩ : Component d)) ?_
  intro l
  cases l[i]? with
  | none => exact measurable_const
  | some p => exact he p

#print axioms GMM.Concrete.execute_measurable

end GMM.Concrete
end
end PartOutputMeas

section PartSharedAccuracy
noncomputable section
namespace GMM.Concrete
open MeasureTheory GMM.Fit

/-- Pay once for the shared observations, then use the given bound
for the remaining draws in each accurate section of the failure event. -/
theorem shared_bound {X : Type*} [MeasurableSpace X] {d : ℕ}
    (μ : Measure (V d)) [IsProbabilityMeasure μ] (ν : Measure X) [IsProbabilityMeasure ν]
    {B w ξ : ℝ} {k n : ℕ} (hd : 0 < d) (hk : 0 < k) (hw : 0 < w) (_hu : w ≤ 1)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hB : 2000000*(d:ℝ)*k ≤ B)
    (hn : 10^10*((d:ℝ)^2 + Real.log (1/ξ))*B^(6120*k)/w^2 ≤ (n:ℝ))
    (E : Set ((Fin n → V d) × X)) (he : MeasurableSet E)
    (h : ∀ s, VC.Accurate k μ B w s → ν.real {x | (s,x) ∈ E} ≤
      (TreeCost.depth B w d k : ℝ)*((k:ℝ)*(15*w^3/B^14) + (k:ℝ)*(w^3/B^15))) :
    ((Measure.pi fun _ : Fin n => μ).prod ν).real E ≤
      ξ + (TreeCost.nodes B w d k : ℝ)*(15*w^3/B^14 + w^3/B^15) := by
  have hB' : 16*(d:ℝ)*k ≤ B := by
    refine le_trans ?_ hB
    gcongr; norm_num
  have hpos : 0 < B := lt_of_lt_of_le (by positivity) hB'
  obtain ⟨A,_,hA,hgood⟩ := VC.bad_batch μ hd hk hξ hξ' hw hB'
    (C := 10^10) le_rfl hn (MeasurePreserving.id _)
  refine two_stage he (by positivity) ⟨A,hA,fun s hs => ?_⟩
  refine (h s (hgood s hs)).trans_eq ?_
  rw [TreeCost.nodes,Nat.cast_mul]
  ring

#print axioms GMM.Concrete.shared_bound
end GMM.Concrete
end
end PartSharedAccuracy

section PartFromGood
noncomputable section
namespace GMM.Learner
open MeasureTheory Finset GMM.Fit GMM.Pipeline GMM.Dimension
open GMM.Gaussian GMM.Gaussian.Component GMM.Adaptive GMM.Schedule
open GMM.Composition (mix)
open scoped unitInterval
variable {k d n B : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Lift a measurable sequence of single-scale lists to the actual fitted
density. The failure budget allows both the shared batch and every
visited node. The sample bound counts the scale budgets and fitting
batches. It makes no assertion about running time. -/
theorem from_good (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Fin k → Component d) (w : Fin k → ℝ)
    (lists : Ω → ℕ → List (Component d))
    {ε η τ : ℝ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hb : 20001*d*k ≤ B)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hη : η = ε/(12*coordinates d k)) (hτ : τ = η/(2*k))
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hb₀ : (10:ℝ)^12 ≤ B)
    (hn : n = FitCost.samples (10^11) (radius d k) η (coordinates d k))
    (hl : ∀ j < scales τ, Measurable (fun ω => (lists ω j).length))
    (hv : ∀ j < scales τ, ∀ i : ℕ, Measurable (fun ω =>
      ((lists ω j)[i]?).getD (⟨1,0,by simp⟩ : Component d)))
    (hsize : ∀ ω, ∀ j < scales τ, (lists ω j).length ≤ k)
    (hgood : ∀ j < scales τ,
      let t := precision B (10000*k) j
      let u := threshold τ j
      10^10 * ((d:ℝ)^2 + Real.log (400 * (2:ℝ)^j)) * t^(6120*k) / u^2 ≤ (batch B τ k j : ℝ) →
      μ.real {ω | ¬ TreeEvent.Good g w t u (lists ω j)} ≤
        rate j / 400 + (TreeCost.nodes t u d k : ℝ) * (15*u^3 / t^14 + u^3 / t^15)) :
    let q := fromLists (n := n) hk B τ η lists
    Measurable (Function.uncurry q) ∧
    (∀ p, Density volume (q p)) ∧
    (9/10 ≤ (μ.prod (fitLaw n g w)).real {p |
      tv volume (mix w (fun i => (g i).density)) (q p) ≤ ε}) ∧
    ∀ ω, (run k τ (precision B (10000*k)) (lists ω)).length ≤ k ∧
      (∑ j ∈ range (scales τ), ((batch B τ k j : ℝ) + pilotBudget d k B τ j)) + 2 * (n:ℝ) ≤
        (B:ℝ)^(k*487010) * (1/ε)^2 := by
  let l := fun ω => (chosen B τ (lists ω) : Fin k → Component d)
  let Ξ := unitInterval × (Fin n → V d)
  let a := fun ω (p : Ξ) => sampler d n hk (l ω) p.1
  let b := fun (_ : Ω) (p : Ξ) => p.2
  let T := fun ω => trial g B τ (lists ω) (a ω) (b ω)
  have hm : Measurable l := measurable_chosen k B τ lists hl hv
  have hq : Measurable (Function.uncurry (fromLists (n := n) hk B τ η lists)) :=
    evaluate_measurable hk η (hm.comp measurable_fst.fst) measurable_fst.snd measurable_snd
  have hμ := mixtureLaw_probability g w hw hsum
  have hν : IsProbabilityMeasure (fitLaw n g w) := by unfold fitLaw; infer_instance
  have ha (ω : Ω) : MeasurePreserving (a ω) (fitLaw n g w) (Measure.pi fun _ =>
      Taylor.under volume (env (l ω))) :=
    (sampler_law n hk (l ω)).comp measurePreserving_fst
  have hb' (ω : Ω) : MeasurePreserving (b ω) (fitLaw n g w)
      (Measure.pi fun _ => mixtureLaw g w) := measurePreserving_snd
  have hcp : (1:ℝ) ≤ coordinates d k := by exact_mod_cast coords_pos (d := d) hk
  have ht : 0 < τ := by rw [hτ,hη]; positivity
  have hL : 0 < 10000*(k:ℝ) := by positivity
  have hηp : 0 < η := by rw [hη]; positivity
  have hηu : η ≤ 1 := by rw [hη,div_le_iff₀ (by linarith)]; linarith
  obtain ⟨hR,hRr,hrR⟩ := radii d hk
  have hn₀ : 0 < n := by
    have h : 0 < (n:ℝ) := by
      rw [hn]
      exact lt_of_lt_of_le (by positivity) (FitCost.samples_sufficient _ _ _ _)
    exact_mod_cast h
  have hmeas : MeasurableSet (success T w (coords_pos hk)
      (fun _ => project d hk η) η (radius d k) ε) := by
    unfold T
    rw [event_eq g w hk B τ hηp hηu lists a b hn₀ ε]
    exact measurableSet_le (measurable_loss g w _ hq) measurable_const
  have hB : (1:ℝ) ≤ B := by linarith
  have hdk : (d:ℝ)*k ≤ B := by
    rw [Nat.mul_assoc] at hb
    exact_mod_cast (show d*k ≤ B by omega)
  have hlower (j) : (B:ℝ) ≤ precision B (10000*k) j :=
    (target_ge (by linarith : (0:ℝ) < B) hL j).trans (target_dyadic hB hL j).1
  have hone (j : ℕ) (hj : j < scales τ) (hbatch :
      10^10 * ((d:ℝ)^2 + Real.log (400 * (2:ℝ)^j)) * precision B (10000*k) j^(6120*k) /
        (threshold τ j)^2 ≤ (batch B τ k j : ℝ)) :
      μ.real {ω | ¬ SingleOK g w τ B (10000*k) j ((T ω).H j)} ≤
        rate j / 400 + 10^10 * (threshold τ j)^2 / (precision B (10000*k) j)^7 := by
    have hpos : 0 < threshold τ j := by unfold threshold; positivity
    have htop : threshold τ j ≤ 1 := (mem_scales ht).mp hj
    have hb₁ : (1:ℝ) ≤ precision B (10000*k) j := hB.trans (hlower j)
    refine (hgood j hj hbatch).trans (add_le_add le_rfl ?_)
    exact (TreeCost.failure hb₁ hpos htop hd hk (hdk.trans (hlower j))
      (by norm_num : (0:ℝ) ≤ 15)).trans (by gcongr; norm_num)
  have hp (_ : Ω) (j : ℕ) (hj : j < scales τ) :
      (pilotBudget d k B τ j : ℝ) ≤ 10^10 * precision B (10000*k) j^14 /
        threshold τ j * (1 + Real.log (precision B (10000*k) j / threshold τ j))^2 := by
    have hpos : 0 < threshold τ j := by unfold threshold; positivity
    have htop : threshold τ j ≤ 1 := (mem_scales ht).mp hj
    have hb₁ : (1:ℝ) ≤ precision B (10000*k) j := hB.trans (hlower j)
    simp only [pilotBudget,Nat.cast_mul]
    exact (TreeCost.total_pilots hb₁ hpos htop hd hk (hdk.trans (hlower j))).trans
      (by gcongr; norm_num)
  have hscale : 6 * (36:ℝ) ≤ (B:ℝ)^5 := by
    exact le_trans (by norm_num : 6 * (36:ℝ) ≤ 3^5)
      (pow_le_pow_left₀ (by norm_num) (by linarith : (3:ℝ) ≤ B) 5)
  -- The sample part of main_reduction is independent of the work variables.
  -- Instantiate them with the schedule's budgets and retain only the sample result.
  obtain ⟨hprob,hcost⟩ := main_reduction (s := 0) (D := 0) (C := 10^10)
    (C₀ := 36) (κ := 9) (A := 6144) (Cf := 10^11)
    μ (fitLaw n g w) T g w (fun _ => project d hk η) (fun _ => pilotBudget d k B τ)
    (fun _ => singleWork B τ (10000*k) k 400000 0)
    (fun ω => (B:ℝ)^(400000*k) * ((pool τ (precision B (10000*k)) (lists ω)).length : ℝ)^2)
    (fun _ => FitCost.work ((B:ℝ)^k) (10^11) (radius d k) η (coordinates d k) 0)
    hd hk hb (by exact_mod_cast hB) (coords_pos hk) le_rfl hR hRr hrR he he' hη hτ hw hsum
    (by positivity) (by linarith) (by norm_num) (by norm_num) hscale
    (by positivity) (by norm_num) (by norm_num) (by linarith)
    hn hone hsize hp (fun _ _ _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun ω _ => (trial_psd_inputs g w hk B τ η (lists ω) (ha ω) (hb' ω) hn₀ hw hsum).reduce
      (by linarith) le_rfl (by norm_num)) hmeas
  unfold T at hprob
  rw [event_eq g w hk B τ hηp hηu lists a b hn₀ ε] at hprob
  exact ⟨hq,fun p => fit_density _ hk hηp hηu _ _ hn₀,hprob,
    fun ω => ⟨(hcost ω).1,(hcost ω).2.1⟩⟩

#print axioms GMM.Learner.from_good
end GMM.Learner
end
end PartFromGood

section PartScheduleStep
noncomputable section
namespace GMM.Concrete
open GMM.Adaptive GMM.Schedule GMM.Dimension
variable {d k B : ℕ}

/-- Parameter bounds for a call at any retained scale. -/
theorem scheduled_parameters {τ : ℝ} (hd : 0 < d) (hk : 0 < k) (hB : 2000000*d*k ≤ B)
    (ht : 0 < τ) (ht' : τ ≤ 1) (j : ℕ) (hj : j < scales τ) :
    let t := precision B (10000*k) j
    let u := threshold τ j
    0 < u ∧ u ≤ 1 ∧ 2000000*(d:ℝ)*k ≤ t ∧ 0 < rate j / 400 ∧
    rate j / 400 ≤ 1 ∧ 1/(rate j / 400) = 400*(2:ℝ)^j := by
  have hb : 0 < B := (show 0 < 2000000*d*k by positivity).trans_le hB
  have hb' : 1 ≤ (B:ℝ) := by exact_mod_cast hb
  have hL : 0 < 10000*(k:ℝ) := by positivity
  have hlo : (B:ℝ) ≤ precision B (10000*k) j :=
    (target_ge (by positivity) hL j).trans (target_dyadic hb' hL j).1
  refine ⟨by unfold threshold; positivity,?_,?_,by unfold rate; positivity,?_,?_⟩
  · cases j with
    | zero => simpa [threshold] using ht'
    | succ j => exact (mem_scales ht).mp hj
  · exact (show 2000000*(d:ℝ)*k ≤ B by exact_mod_cast hB).trans hlo
  · have hu : rate j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · rw [rate_eq]
    field_simp

/-- The base threshold is positive and at most one throughout the
accuracy range, using only positivity of the PSD coordinate count. -/
theorem scheduled_threshold {η ε τ : ℝ} (_hd : 0 < d) (hk : 0 < k) (he : 0 < ε)
    (he' : ε ≤ 1) (hη : η = ε/(12*coordinates d k)) (hτ : τ = η/(2*k)) :
    0 < τ ∧ τ ≤ 1 := by
  have hr : 1 ≤ (coordinates d k:ℝ) := by exact_mod_cast coords_pos (d := d) hk
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hηp : 0 < η := by rw [hη]; positivity
  have hηu : η ≤ 1 := by rw [hη,div_le_iff₀ (by positivity)]; linarith
  rw [hτ]
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

#print axioms scheduled_parameters
#print axioms scheduled_threshold
end GMM.Concrete
end
end PartScheduleStep

