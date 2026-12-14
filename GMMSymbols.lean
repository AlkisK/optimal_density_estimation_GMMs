module
public import GMM
public import GMMLabels
public import GMMMain
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
public import Mathlib.Data.Nat.Pairing

@[expose] public section

section PartStencil
noncomputable section
namespace GMM.Full
open GMM.Fit (V)
open GMM.Direction GMM.Lift Finset MeasureTheory
open GMM.Transport (Node)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d k n : ℕ}

theorem add_shift (g v : V d) (i : Fin d) (s : ℝ) :
    g + shift v i s = shift (g + v) i s := by
  funext j
  simp only [shift,Pi.add_apply,add_assoc]

theorem query_translate (g v : V d) (s : ℝ) :
    Queried g s (g + v) ↔ Queried (0 : V d) s v := by
  have h (u : V d) : Queried (g + u) s (g + v) ↔ Queried u s v := by
    simp only [Queried,← add_shift,add_left_cancel_iff]
  simpa using h 0

theorem stencil_translate (g v : V d) (s : ℝ) :
    g + v ∈ directions g s ↔ v ∈ directions (0 : V d) s := by
  have h (u z : V d) : z ∈ directions u s ↔ Queried u s z := ⟨mem_queried,queried_mem⟩
  rw [h,h,query_translate]

end GMM.Full
end
end PartStencil

section PartFullPass
noncomputable section
namespace GMM.Full
open GMM.Fit GMM.Lift GMM.Unwindow MeasureTheory

variable {X : Type*} [MeasurableSpace X] {d n : ℕ} {g : X → V d}

/-- The affine transformation, direction and batch can depend on the
same outcome. Each summand is a product of an exponential and a power. -/
theorem observed_meas {T : X → VC.Coordinates d} {s : X → Fin n → V d}
    (hg : Measurable g) (hT : Measurable T) (hs : Measurable s) (B : ℝ) (j : ℕ) :
    Measurable (fun x => VC.observed (T x) B (s x) (g x) j) := by
  have ha (i : Fin n) (l : Fin d) :
      Measurable (fun x => VC.affine (T x) (s x i) l) := by
    simp_rw [VC.affine_eq]
    exact hT.eval.eval.add (Finset.measurable_sum _
      (fun _ _ => hT.eval.eval.mul hs.eval.eval))
  unfold VC.observed
  refine Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _
  have he : Measurable (fun x => VC.energy (T x) (B^10) (s x i)) :=
    (Finset.measurable_sum _ (fun l _ => (ha i l).pow_const 2)).div_const _
  have hv : Measurable (fun x => VC.score (T x) (g x) (s x i)) := by
    unfold VC.score dotProduct
    exact Finset.measurable_sum _ (fun l _ => hg.eval.mul (ha i l))
  exact he.neg.exp.mul (hv.pow_const j)

/-- The lower-bound check is an intersection of closed half-spaces in
the matrix entries. There is no countability restriction on test vectors. -/
theorem closed_lower (r : ℝ) :
    IsClosed {S : Lift.Mat (Fin d) | Lower 2 (left r (Matrix.of S))} := by
  unfold Lower
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro z
  refine isClosed_le continuous_const (continuous_const.mul ?_)
  simp only [dotProduct, Matrix.mulVec, left, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
  refine continuous_finsetSum _ fun j _ => ?_
  fun_prop

theorem raw_norm_meas {f : X → Raw d} (hf : Measurable f) (B : ℝ) :
    MeasurableSet {x | nrm (f x).1 ≤ B^40 ∧ frob (f x).2 ≤ B^40} := by
  have hm : Measurable (fun x => nrm (f x).1) :=
    (Finset.measurable_sum _ fun _ _ => hf.fst.eval.pow_const 2).sqrt
  have hc : Measurable (fun x => frob (f x).2) := by
    unfold frob nrm
    exact (Finset.measurable_sum _ fun _ _ => hf.snd.eval.eval.pow_const 2).sqrt
  exact (measurableSet_le hm measurable_const).inter (measurableSet_le hc measurable_const)

theorem raw_passes_meas {f : X → Raw d} (hf : Measurable f) (B : ℝ) :
    MeasurableSet {x | Unwindow.passes B (f x)} := by
  have h := (raw_norm_meas hf B).inter
    ((closed_lower (d := d) (B^20)).measurableSet.preimage hf.snd)
  simp only [Unwindow.passes, ← and_assoc]
  exact h

theorem entry_meas (hg : Measurable g) (a : V d) (K : Lift.Mat (Fin d)) :
    Measurable (fun x => entry (g x) a K) := by
  let m (x : X) (i : Fin d) := a i - row K (g x) i
  have hm : Measurable m := by
    apply Measurable.of_eval
    intro i
    exact measurable_const.sub (Finset.measurable_sum _ fun _ _ => measurable_const.mul hg.eval)
  have hS : Measurable (fun x => cov K (m x)) :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
      measurable_const.sub (hm.eval.mul hm.eval)
  exact hm.prodMk hS

theorem norm_check_meas (hg : Measurable g) (B : ℝ) (a : V d) (K : Lift.Mat (Fin d)) :
    MeasurableSet {x | nrm (entry (g x) a K).1 ≤ B^40 ∧ frob (entry (g x) a K).2 ≤ B^40} :=
  raw_norm_meas (entry_meas hg a K) B

theorem passes_meas (hg : Measurable g) (B : ℝ) (a : V d) (K : Lift.Mat (Fin d)) :
    MeasurableSet {x | Unwindow.passes B (entry (g x) a K)} :=
  raw_passes_meas (entry_meas hg a K) B

open GMM.Direction
open scoped Classical

/-- The scalar solver is queried only on translates of a fixed finite
stencil. The base direction itself need not have countable range. -/
theorem table_fibers {T : X → VC.Coordinates d} {s : X → Fin n → V d}
    (hg : Measurable g) (hT : Measurable T) (hs : Measurable s) (k : ℕ) (B w : ℝ) :
    Fibers (fun x => fun v => bisectFit k B w (g x) (VC.observed (T x) B (s x))
      (Concrete.decideBox k d B w) (g x + v)) := by
  let D := directions (0 : V d) (1/B^65)
  let O := Concrete.decideBox k d B w
  let M := fun x => VC.observed (T x) B (s x)
  let F := fun x v => bisectFit k B w (g x) (M x) O (g x + v)
  let R := fun x (v : ↑D) => F x v.val
  have hR : Fibers R := by
    apply Fibers.all
    intro v
    have hm (j : ℕ) :
        Measurable (fun x => readout k B (g x) (M x) (g x + v.val) j) := by
      have hv : v.val ∈ directions (0 : V d) (1/B^65) := v.property
      simp only [readout,stencil_translate,hv,true_and]
      by_cases hj : j ≤ 4*k-2
      · simp only [hj,ite_true]
        exact observed_meas (g := fun x => g x + v.val) (hg.add measurable_const) hT hs B j
      simp only [hj,ite_false]
      exact measurable_const
    unfold R F bisectFit
    rw [Fintype.card_fin]
    exact search_fibers (M := fun x => readout k B (g x) (M x) (g x + v.val)) hm k d B w
  let extend := fun (t : ↑D → ScalarFit k) (v : V d) =>
    if hv : v ∈ D then t ⟨v,hv⟩ else search k d B w (O 0)
  have hext : F = fun x => extend (R x) := by
    funext x v
    by_cases hv : v ∈ D
    · simp only [extend,dite_eq_left hv,R]
    have hz : readout k B (g x) (M x) (g x + v) = 0 := by
      funext j
      have hv' : v ∉ directions (0 : V d) (1/B^65) := hv
      simp only [readout,stencil_translate,hv',false_and,ite_false,Pi.zero_apply]
    simp only [extend,dite_eq_right hv,F,bisectFit,hz,Fintype.card_fin]
  change Fibers F
  rw [hext]
  exact hR.map extend

#print axioms GMM.Full.passes_meas
#print axioms GMM.Full.norm_check_meas
#print axioms GMM.Full.observed_meas
#print axioms GMM.Full.table_fibers
end GMM.Full
end
end PartFullPass

section PartSymbols
noncomputable section
namespace GMM.Full
open GMM.Fit (V)
open GMM.Direction GMM.Lift Finset MeasureTheory
open GMM.Transport (Node)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d k n : ℕ}

private theorem shifted_union {A : Type*} [DecidableEq A] (g : V d) (s : ℝ)
    (f : V d → Finset A) :
    (directions (0 : V d) s).biUnion (fun v => f (g + v)) =
      (directions g s).biUnion f := by
  ext a
  rw [mem_biUnion,mem_biUnion]
  constructor
  · rintro ⟨v,hv,h⟩
    exact ⟨_,(stencil_translate g v s).mpr hv,h⟩
  rintro ⟨v,hv,h⟩
  have he : g + (v - g) = v := by rw [add_comm,sub_add_cancel]
  refine ⟨v - g,(stencil_translate g _ _).mp ?_,?_⟩ <;> rwa [he]

private theorem partition_translate (g : V d) (B : ℝ)
    (z : V d → Fin k → Node) (u : V d → Fin k → ℝ) :
    partition (0 : V d) B (fun v => z (g + v)) (fun v => u (g + v)) =
      partition g B z u := by
  let f := fun v => (lawCuts B z v).image (lawCDF B z u v)
  let pickCuts := fun S : Finset ℝ => insert 1 (S.filter fun x => x ∈ Set.Ioc (0:ℝ) 1)
  exact congrArg pickCuts (shifted_union g (1/B^65) f)

private theorem estimate_translate (f : V d → ℝ) (g : V d) (s : ℝ) :
    estimateK (fun v => f (g + v)) (0 : V d) s = estimateK f g s := by
  funext i j
  simp only [estimateK,add_shift,add_zero]

/-- The first differences omit the correction by the base direction.
This separates the measured table of scalar fits from the continuous
coordinate used to evaluate the parameter. -/
def firstDiff (f : V d → ℝ) (s : ℝ) : V d :=
  fun j => (f (shift 0 j s) - f (shift 0 j (-s))) / (4*s)

private theorem entry_translate (g : V d) (B : ℝ) (f : V d → ℝ) :
    entry g (firstDiff (fun v => f (g + v)) (1/B^65))
      (estimateK (fun v => f (g + v)) (0 : V d) (1/B^65)) = tuple g B f := by
  simp only [entry,firstDiff,add_shift,add_zero,estimate_translate]
  rfl

def accepts (B ℓ : ℝ) (g : V d) (l : ℝ) (f : V d → ℝ) : Prop :=
  (ℓ ≤ l ∧ ∀ v, Queried (0 : V d) (1/B^65) v → f v ≤ B^90) ∧
    Unwindow.passes B (entry g (firstDiff f (1/B^65)) (estimateK f 0 (1/B^65)))

private theorem accepts_translate (B ℓ : ℝ) (g : V d) (l : ℝ) (f : V d → ℝ) :
    accepts B ℓ g l (fun v => f (g + v)) ↔
      kept B ℓ g l f ∧ Unwindow.passes B (tuple g B f) := by
  have hq : (∀ v, Queried (0 : V d) (1/B^65) v → f (g + v) ≤ B^90) ↔
      (∀ v, Queried g (1/B^65) v → f v ≤ B^90) := by
    constructor
    · intro h v hv
      have he : g + (v - g) = v := by rw [add_comm,sub_add_cancel]
      rw [← he]
      exact h _ ((query_translate g _ _).mp (by rwa [he]))
    · exact fun h v hv => h _ ((query_translate _ _ _).mpr hv)
  rw [accepts,entry_translate,hq]
  exact ⟨fun h => ⟨⟨h.1.1,h.1.2,h.2.1,h.2.2.1⟩,h.2⟩,fun h => ⟨⟨h.1.1,h.1.2.1⟩,h.2⟩⟩

def labelOf (B : ℝ) (i : ℕ) (f : V d → ℝ) : Label d :=
  .inl (i,firstDiff f (1/B^65),estimateK f 0 (1/B^65))

private theorem label_value (B : ℝ) (i : ℕ) (g : V d) (f : V d → ℝ)
    (G : Bases d) (h : G i = g) :
    value B G (labelOf B i (fun v => f (g + v))) =
      Concrete.decode (Unwindow.restore B (tuple g B f)) := by
  rw [labelOf,value,h,entry_translate]

def extract (B ℓ : ℝ) (i : ℕ) (g : V d) (P : Finset ℝ)
    (f : ℝ → V d → ℝ) : Finset (Label d) :=
  ((univ : Finset ↑P).filter (fun p => accepts B ℓ g (volume.real (cell P p)) (f p.val))).image
    (fun p => labelOf B i (f p.val))

def coded (B ℓ : ℝ) (i : ℕ) (g : V d) (z : V d → Fin k → Node)
    (u : V d → Fin k → ℝ) : Finset (Label d) :=
  extract B ℓ i g (partition 0 B z u) (sample B z u)

def codedTable (B w : ℝ) (i : ℕ) (g : V d)
    (F : V d → ScalarFit k) : Finset (Label d) :=
  coded B (w / (20 * budget k (Fintype.card (Fin d)))) i g
    (fun v => (F v).node) (fun v => (F v).weight)

/-- A list of exact labels obtained from the fitted scalar laws at a
translated stencil. No rounding of the base direction is required. -/
def encoded (k : ℕ) (B w : ℝ) (i : ℕ) (g : V d) (T : VC.Coordinates d)
    (s : Fin n → V d) : Finset (Label d) :=
  codedTable B w i g (fun v => bisectFit k B w g (VC.observed T B s)
    (Concrete.decideBox k d B w) (g + v))

theorem encoded_index (k : ℕ) (B w : ℝ) (i : ℕ) (g : V d) (T : VC.Coordinates d)
    (s : Fin n → V d) (G G' : Bases d) (h : G i = G' i) (a : Label d)
    (ha : a ∈ encoded k B w i g T s) : value B G a = value B G' a := by
  unfold encoded codedTable coded extract at ha
  obtain ⟨p,_,rfl⟩ := mem_image.mp ha
  rw [labelOf,value,value,h]

private theorem coded_image (B ℓ : ℝ) (i : ℕ) (g : V d)
    (z : V d → Fin k → Node) (u : V d → Fin k → ℝ) (G : Bases d) (h : G i = g) :
    (coded B ℓ i g (fun v => z (g + v)) (fun v => u (g + v))).image (value B G) =
      (Unwindow.recovered B (listing g B ℓ z u)).image Concrete.decode := by
  rw [coded,partition_translate]
  let P := partition g B z u
  let F := fun p : ↑P => sample B z u p.val
  let L := fun p : ↑P => volume.real (cell P p)
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨hk,hp'⟩ := (accepts_translate B ℓ g (L p) (F p)).mp (mem_filter.mp hp).2
    refine mem_image.mpr ⟨_,mem_image.mpr ⟨tuple g B (F p),mem_filter.mpr
      ⟨mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩,hp'⟩,rfl⟩,?_⟩
    exact (label_value B i g (F p) G h).symm
  intro hx
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
  obtain ⟨hL,hp⟩ := mem_filter.mp hy
  obtain ⟨p,ht,rfl⟩ := mem_image.mp hL
  have ha := (accepts_translate B ℓ g (L p) (F p)).mpr ⟨(mem_filter.mp ht).2,hp⟩
  exact mem_image.mpr ⟨_,mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩,
    label_value B i g (F p) G h⟩

theorem encoded_image (k : ℕ) (B w : ℝ) (i : ℕ) (g : V d) (T : VC.Coordinates d)
    (s : Fin n → V d) (G : Bases d) (h : G i = g) :
    (encoded k B w i g T s).image (value B G) =
      (Unwindow.recovered B (bisectList k B w g (VC.observed T B s)
        (Concrete.decideBox k d B w))).image Concrete.decode := by
  let F := bisectFit k B w g (VC.observed T B s) (Concrete.decideBox k d B w)
  exact coded_image B (w / (20 * budget k (Fintype.card (Fin d)))) i g
    (fun v => (F v).node) (fun v => (F v).weight) G h

#print axioms GMM.Full.encoded_index
#print axioms GMM.Full.encoded_image

variable {X : Type*} [MeasurableSpace X] {i : X → ℕ} {g : X → V d}
  {T : X → VC.Coordinates d} {s : X → Fin n → V d}

private theorem extract_fibers (hg : Measurable g) (B ℓ : ℝ) (i : ℕ)
    (P : Finset ℝ) (f : ℝ → V d → ℝ) :
    Fibers (fun x => extract B ℓ i (g x) P f) := by
  let keep := fun x (p : ↑P) => accepts B ℓ (g x) (volume.real (cell P p)) (f p.val)
  have hm (p : ↑P) : MeasurableSet {x | keep x p} :=
    (MeasurableSet.const _).inter (passes_meas hg B
      (firstDiff (f p.val) (1/B^65)) (estimateK (f p.val) 0 (1/B^65)))
  exact (Fibers.filter univ (p := keep) hm).map (fun S =>
    S.image fun p => labelOf B i (f p.val))

/-- A continuously variable direction can generate only countably many
labels. Conditional on the table of bisection outputs, the remaining
dependence on the base direction is a finite measurable filter. -/
theorem encoded_fibers (hi : Fibers i) (hg : Measurable g) (hT : Measurable T)
    (hs : Measurable s) (k : ℕ) (B w : ℝ) :
    Fibers (fun x => encoded k B w (i x) (g x) (T x) (s x)) := by
  refine hi.bind (fun j x => encoded k B w j (g x) (T x) (s x)) ?_
  intro j
  refine (table_fibers hg hT hs k B w).bind (fun F x => codedTable B w j (g x) F) ?_
  intro F
  unfold codedTable coded
  exact extract_fibers hg _ _ _ _ _

#print axioms GMM.Full.encoded_fibers

end GMM.Full
end
end PartSymbols

section PartAxisSelect
/-! A Borel choice of a low-variance axis. Minimize each coordinate in
turn on the compact set of feasible unit vectors with the already fixed
prefix. Every sublevel test for one of these minima is a projection of
a closed set along a compact space. -/
noncomputable section
namespace GMM.Full
open Matrix GMM.Fit Finset MeasureTheory
open scoped Classical
variable {d : ℕ} {B : ℝ}

namespace AxisSelection
abbrev Input (d : ℕ) := Fit.Mat d × V d
abbrev Box (d : ℕ) := ↥(Direction.cube (Fin d))

def feasible (B : ℝ) (n : ℕ) (y : Input d) (v : Box d) : Prop :=
  Concrete.Small B ⟨0,y.1⟩ v.val ∧ ∀ i : Fin d, i.val < n → v.val i = y.2 i

theorem graph_closed (B : ℝ) (n : ℕ) :
    IsClosed {z : Input d × Box d | feasible B n z.1 z.2} := by
  have hv : Continuous (fun z : Input d × Box d => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hM : Continuous (fun z : Input d × Box d => z.1.1) := continuous_fst.fst
  have hs : Continuous (fun z : Input d × Box d => ∑ i, z.2.val i ^ 2) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hv).pow 2
  refine IsClosed.inter (IsClosed.inter (isClosed_eq hs continuous_const)
    (isClosed_le (hv.dotProduct (hM.matrix_mulVec hv)) continuous_const)) ?_
  change IsClosed {z : Input d × Box d | ∀ i : Fin d, i.val < n → z.2.val i = z.1.2 i}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply i).comp hv) ((continuous_apply i).comp continuous_fst.snd)

theorem closed_exists (B : ℝ) (n : ℕ) {P : Box d → Prop} (hp : IsClosed {v | P v}) :
    IsClosed {y : Input d | ∃ v, feasible B n y v ∧ P v} := by
  let _ : CompactSpace (Box d) := isCompact_iff_compactSpace.mp isCompact_Icc
  let E := {z : Input d × Box d | feasible B n z.1 z.2 ∧ P z.2}
  have hc : IsClosed E := (graph_closed B n).inter (hp.preimage continuous_snd)
  have he : {y : Input d | ∃ v, feasible B n y v ∧ P v} = Prod.fst '' E := by
    ext y
    constructor
    · rintro ⟨v,hv,hp⟩
      exact ⟨(y,v),⟨hv,hp⟩,rfl⟩
    · rintro ⟨⟨y,v⟩,h,rfl⟩
      exact ⟨v,h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hc

theorem has_closed (B : ℝ) (n : ℕ) :
    IsClosed {y : Input d | ∃ v, feasible B n y v} := by
  simpa using closed_exists (d := d) B n (P := fun _ => True) (by simp)

theorem attained (B : ℝ) (n : ℕ) (i : Fin d) (y : Input d)
    (h : ∃ v, feasible B n y v) :
    ∃ v, feasible B n y v ∧ ∀ u, feasible B n y u → v.val i ≤ u.val i := by
  let _ : CompactSpace (Box d) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hc : IsClosed {v | feasible B n y v} :=
    (graph_closed B n).preimage (continuous_const.prodMk continuous_id)
  exact hc.isCompact.exists_isMinOn h
    (((continuous_apply i).comp continuous_subtype_val).continuousOn)

def lowest (B : ℝ) (n : ℕ) (i : Fin d) (y : Input d) : ℝ :=
  if h : ∃ v, feasible B n y v then (Classical.choose (attained B n i y h)).val i else 0

theorem lowest_spec (B : ℝ) (n : ℕ) (i : Fin d) (y : Input d)
    (h : ∃ v, feasible B n y v) :
    ∃ v, feasible B n y v ∧ v.val i = lowest B n i y ∧
      ∀ u, feasible B n y u → lowest B n i y ≤ u.val i := by
  rw [lowest,dite_eq_left h]
  obtain ⟨hv,hm⟩ := Classical.choose_spec (attained B n i y h)
  exact ⟨_,hv,rfl,hm⟩

theorem lowest_measurable (B : ℝ) (n : ℕ) (i : Fin d) : Measurable (lowest B n i) := by
  apply measurable_of_Iic
  intro r
  have hp : IsClosed {v : Box d | v.val i ≤ r} :=
    isClosed_le ((continuous_apply i).comp continuous_subtype_val) continuous_const
  have he : lowest B n i ⁻¹' Set.Iic r =
      {y | ∃ v, feasible B n y v ∧ v.val i ≤ r} ∪
      ({y | ∃ v, feasible B n y v}ᶜ ∩ { _y : Input d | 0 ≤ r}) := by
    ext y
    change lowest B n i y ≤ r ↔ (∃ v, feasible B n y v ∧ v.val i ≤ r) ∨
      (¬∃ v, feasible B n y v) ∧ 0 ≤ r
    by_cases h : ∃ v, feasible B n y v
    · obtain ⟨v,hv,he,hm⟩ := lowest_spec B n i y h
      exact ⟨fun hr => Or.inl ⟨v,hv,he.trans_le hr⟩,by
        rintro (⟨u,hu,hr⟩|⟨hf,_⟩)
        · exact (hm u hu).trans hr
        · exact (hf h).elim⟩
    · rw [lowest,dite_eq_right h]
      exact ⟨fun hr => Or.inr ⟨h,hr⟩,by
        rintro (⟨u,hu,_⟩|⟨_,hr⟩)
        · exact (h ⟨u,hu⟩).elim
        · exact hr⟩
  rw [he]
  exact (closed_exists B n hp).measurableSet.union
    ((has_closed B n).measurableSet.compl.inter (measurableSet_le measurable_const measurable_const))

theorem in_cube {x : Concrete.Param d} {v : V d} (h : Concrete.Small B x v) :
    v ∈ Direction.cube (Fin d) := by
  apply Direction.mem_cube.mpr
  intro i
  have hv : (v i)^2 ≤ 1 :=
    (single_le_sum (f := fun j => v j ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)).trans_eq h.1
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem start {x : Concrete.Param d} (hs : x.cov.IsHermitian) (ht : ¬Concrete.Stop B x) :
    ∃ v, feasible B 0 (x.cov,0) v := by
  have h := Concrete.axis_spec hs ht
  exact ⟨⟨_,in_cube h⟩,h,fun i hi => (Nat.not_lt_zero i.val hi).elim⟩

theorem stop_iff (B : ℝ) (x : Concrete.Param d) :
    Concrete.Stop B x ↔ x.cov.IsHermitian ∧ ¬∃ v, feasible B 0 (x.cov,0) v := by
  constructor
  · intro h
    have hp : (x.cov - (B^100)⁻¹ • (1 : Fit.Mat d)).PosDef := h
    constructor
    · have hh := hp.isHermitian.add
        (isHermitian_one.smul (k := (B^100)⁻¹) (by simp [IsSelfAdjoint]))
      rwa [sub_add_cancel] at hh
    · rintro ⟨v,⟨hv,he⟩,_⟩
      have heq : v.val ⬝ᵥ v.val = 1 := by simpa [dotProduct,sq] using hv
      have hn : v.val ≠ 0 := by intro h; simp [h] at heq
      have hpos := hp.dotProduct_mulVec_pos hn
      rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
        heq,smul_eq_mul,mul_one,sub_pos] at hpos
      exact (not_le.mpr hpos) he
  · rintro ⟨hs,hn⟩
    by_contra ht
    exact hn (start hs ht)

def build (B : ℝ) (M : Fit.Mat d) : ℕ → V d
  | 0 => 0
  | n+1 =>
    let v := build B M n
    if h : n < d then Function.update v ⟨n,h⟩ (lowest B n ⟨n,h⟩ (M,v)) else v

theorem build_measurable (B : ℝ) (n : ℕ) :
    Measurable (fun M : Fit.Mat d => build B M n) := by
  induction n with
  | zero => simp only [build]; exact measurable_const
  | succ n ih =>
    by_cases h : n < d
    · simp only [build,dite_eq_left h]
      apply Measurable.of_eval
      intro i
      by_cases hi : i = ⟨n,h⟩
      · subst i
        simp only [Function.update_self]
        exact (lowest_measurable B n ⟨n,h⟩).comp (measurable_id.prodMk ih)
      · simp only [Function.update_of_ne hi]
        exact ih.eval
    · simp only [build,dite_eq_right h]
      exact ih

theorem build_spec {M : Fit.Mat d} (h : ∃ v, feasible B 0 (M,0) v) (n : ℕ)
    (hn : n ≤ d) : ∃ v, feasible B n (M,build B M n) v := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have hl : n < d := hn
    obtain ⟨v,⟨hv,hpre⟩,he,_⟩ := lowest_spec B n ⟨n,hl⟩ (M,build B M n)
      (ih (Nat.le_of_lt hl))
    refine ⟨v,hv,?_⟩
    intro j hj
    simp only [build,dite_eq_left hl]
    by_cases h' : j = ⟨n,hl⟩
    · subst j
      rw [Function.update_self]
      exact he
    · rw [Function.update_of_ne h']
      exact hpre j (lt_of_le_of_ne (Nat.le_of_lt_succ hj) fun h => h' (Fin.ext h))

end AxisSelection

open AxisSelection

variable {X : Type*} [MeasurableSpace X] {f : X → Concrete.Param d}

/-- The lexicographically least feasible axis, or zero if none exists. -/
def axis (B : ℝ) (x : Concrete.Param d) : V d := build B x.cov d

theorem axis_spec {x : Concrete.Param d} (hs : x.cov.IsHermitian) (ht : ¬Concrete.Stop B x) :
    Concrete.Small B x (axis B x) := by
  obtain ⟨v,hv,he⟩ := build_spec (start hs ht) d le_rfl
  have hv' : v.val = axis B x := funext fun i => he i i.isLt
  rw [← hv']
  exact hv

theorem axis_measurable (hf : Measurable (fun x => (f x).cov)) (B : ℝ) :
    Measurable fun x => axis B (f x) :=
  (build_measurable (d := d) B d).comp hf

theorem stop_measurable (hf : Measurable (fun x => (f x).cov)) (B : ℝ) :
    MeasurableSet {x | Concrete.Stop B (f x)} := by
  have hh : IsClosed {A : Fit.Mat d | A.IsHermitian} :=
    isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  simp_rw [stop_iff]
  exact (hh.measurableSet.preimage hf).inter
    (((has_closed B 0).measurableSet.preimage
      (hf.prodMk (show Measurable (fun _ : X => (0 : V d)) from measurable_const))).compl)

theorem posDef_measurable (hf : Measurable (fun x => (f x).cov)) :
    MeasurableSet {x | (f x).cov.PosDef} := by
  simpa [Concrete.Stop] using stop_measurable hf 0

end GMM.Full
end
#print axioms GMM.Full.AxisSelection.lowest_measurable
#print axioms GMM.Full.stop_measurable
#print axioms GMM.Full.posDef_measurable
#print axioms GMM.Full.axis_spec
#print axioms GMM.Full.axis_measurable
end PartAxisSelect

section PartFullTree
noncomputable section
namespace GMM.Full
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree MeasureTheory
open GMM.Concrete (Param Target Chart)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d k n : ℕ} {B w : ℝ}

open GMM.Concrete (chart BasisReady retained emitAt PilotHit DirHit reframe)
def restrictRegion (B : ℝ) (R : Set (V d)) (f : Chart d) (x : Param d) :=
  Pilot.child R f.act (axis B x) (axis B x ⬝ᵥ x.mean) B

variable (hd : 0 < d) (Z : Data d n B w)

def backRegion : Path d → Set (V d)
  | [] => Set.univ
  | a :: q =>
    let R := backRegion q
    restrictRegion B R (chart hd R (Z.pilots q.reverse)) (selected Z a)

def region (p : Path d) := backRegion hd Z p.reverse
def current (p : Path d) := chart hd (region hd Z p) (Z.pilots p)
def ready (p : Path d) := BasisReady (retained (region hd Z p) (Z.pilots p))

theorem region_snoc (p : Path d) (a : Cluster d) :
    region hd Z (p ++ [a]) = restrictRegion B (region hd Z p) (current hd Z p) (selected Z a) := by
  unfold region
  rw [List.reverse_append,List.reverse_singleton,List.singleton_append,backRegion]
  simp only [List.reverse_reverse]
  rfl


def transfer (p q : Path d) := reframe (current hd Z p).M (current hd Z q).M
    (current hd Z p).c (current hd Z q).c

def emit (p : Path d) : Component d :=
  match p.reverse with
  | [] => ⟨1,0,by simp⟩
  | a :: q => emitAt (current hd Z q.reverse) (selected Z a)

theorem emit_snoc (p : Path d) (a : Cluster d) :
    emit hd Z (p ++ [a]) = emitAt (current hd Z p) (selected Z a) := by simp [emit]

variable (k : ℕ)

def live (p : Path d) := p.length < TreeCost.depth B w d k ∧ ready hd Z p

def runs (p : Path d) (r : Fin (VC.repetitions w)) : Cluster d :=
  if live hd Z k p then
    encoded k B w (Z.index p r) (Z.directions p r) (current hd Z p).coord Z.shared
  else ∅

def candidates (p : Path d) :=
  letI := metric B Z.G
  Tree.prune (6 * (B^300)⁻¹) (Tree.pool (runs hd Z k p) (B^300)⁻¹).toList

def passes (p : Path d) (x : Label d) :=
  ∀ q a, Edge q a p → ∃ y ∈ a, dist (transfer hd Z p q (value B Z.G x)) (value B Z.G y) ≤ (B^120)⁻¹/4

def kept (p : Path d) := (candidates hd Z k p).filter (passes hd Z p)

def branches (p : Path d) :=
  letI := metric B Z.G
  components (kept hd Z k p) (B^120)⁻¹

def reachable (p : Path d) :=
  ∀ q a, Edge q a p → ¬terminal Z q ∧ a ∈ branches hd Z k q

def active (p : Path d) (a : Cluster d) :=
  reachable hd Z k p ∧ ¬terminal Z p ∧ a ∈ branches hd Z k p


def bridge (p q : Path d) (x : Label d) : Label d :=
  .inr (transfer hd Z p q (value B Z.G x))

def program : Search (Fin k) (Cluster d) (Label d) where
  truth := fun _ _ => .inr ⟨0,0⟩
  localList := candidates hd Z k
  transfer := bridge hd Z
  active := active hd Z k
  cluster := fun _ a => a
  rep := fun _ => pick
  terminal := terminal Z
  central := fun _ _ => False
  heavy := fun _ => False
  err := fun _ _ => 0
  vol := fun _ _ => 0

def front (j : ℕ) := letI := metric B Z.G; (program hd Z k).frontier B j

def execute :=
  letI := metric B Z.G
  Tree.Search.checked (program hd Z k) B (TreeEvent.initial d B w)
                 (TreeEvent.minimum B w) (emit hd Z)

variable {k : ℕ} (t : Target d k)

def Hits (t : Target d k) (hd : 0 < d) (Z : Data d n B w) (p : Path d) :=
  PilotHit t B w (region hd Z p) (Z.pilots p) ∧
  DirHit t B w (current hd Z p) Z.shared (Z.directions p)

def Success (t : Target d k) (hd : 0 < d) (Z : Data d n B w) (j : ℕ) :=
  ∀ p, reachable hd Z k p → ¬terminal Z p → p.length < j → Hits t hd Z p


end GMM.Full
end
end PartFullTree

section PartVaryMetric
noncomputable section
namespace GMM.Full
open Finset GMM.Direction GMM.Tree MeasureTheory
open scoped Classical
variable {X Y R : Type*} [MeasurableSpace X] [Fintype R]

private theorem all_meas {A : Type*} (s : Finset A) {p : X → A → Prop}
    (hp : ∀ a, MeasurableSet {x | p x a}) :
    MeasurableSet {x | ∀ a ∈ s, p x a} := by
  have he : {x | ∀ a ∈ s, p x a} = ⋂ a ∈ s, {x | p x a} := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.biInter s.countable_toSet fun a _ => hp a

private theorem ex_meas {A : Type*} (s : Finset A) {p : X → A → Prop}
    (hp : ∀ a, MeasurableSet {x | p x a}) :
    MeasurableSet {x | ∃ a ∈ s, p x a} := by
  have he : {x | ∃ a ∈ s, p x a} = ⋃ a ∈ s, {x | p x a} := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.biUnion s.countable_toSet fun a _ => hp a

private theorem implies_meas {p : X → Prop} (hp : MeasurableSet {x | p x}) (q : Prop) :
    MeasurableSet {x | p x → q} := by
  by_cases hq : q
  · simp [hq]
  · have he : {x | p x → q} = {x | p x}ᶜ := by
      ext x
      simp [hq]
    rw [he]
    exact hp.compl

private theorem check_meas {A : Type*} {f : X → A} (hf : Fibers f) (p : A → Prop) :
    MeasurableSet {x | p (f x)} := by
  simpa using (hf.map p).2 True

variable (m : X → PseudoMetricSpace Y)
  (hm : ∀ a b : Y, Measurable (fun x => letI := m x; dist a b))

include hm in
private theorem votes_fibers (ν : ℝ) (L : R → Finset Y) (a : Y) :
    Fibers (fun x => letI := m x; Tree.votes L ν a) := by
  refine Fibers.filter univ (p := fun x r => ∃ b ∈ L r, (letI := m x; dist a b) ≤ 2*ν) ?_
  intro r
  exact ex_meas (L r) (p := fun x b => (letI := m x; dist a b) ≤ 2*ν)
    (fun b => measurableSet_le (hm a b) measurable_const)

include hm in
theorem pool_fibers (ν : ℝ) {L : X → R → Finset Y} (hL : Fibers L) :
    Fibers (fun x => letI := m x; Tree.pool (L x) ν) := by
  refine hL.bind (fun A x => letI := m x; Tree.pool A ν) ?_
  intro A
  refine Fibers.filter (univ.biUnion A) (p := fun x a =>
    Fintype.card R < 2*(letI := m x; Tree.votes A ν a).card) ?_
  intro a
  exact check_meas (votes_fibers m hm ν A a) (fun s => Fintype.card R < 2*s.card)

include hm in
private theorem fixed_prune_fibers (r : ℝ) (l : List Y) :
    Fibers (fun x => letI := m x; Tree.prune r l) := by
  induction l with
  | nil => exact Fibers.const ∅
  | cons a l ih =>
    refine ih.bind (fun S x => if ∀ b ∈ S, r < (letI := m x; dist a b)
      then insert a S else S) ?_
    intro S
    exact Fibers.branch (all_meas S (p := fun x b => r < (letI := m x; dist a b))
      (fun b => measurableSet_lt measurable_const (hm a b))) _ _

include hm in
theorem prune_fibers (r : ℝ) {l : X → List Y} (hl : Fibers l) :
    Fibers (fun x => letI := m x; Tree.prune r (l x)) :=
  hl.bind (fun A x => letI := m x; Tree.prune r A) (fixed_prune_fibers m hm r)

include hm in
/-- Majority voting and greedy pruning on labels use only finitely many
measurable distance tests after the candidate lists have been fixed. -/
theorem vote_fibers (B : ℝ) {L : X → R → Finset Y} (hL : Fibers L) :
    Fibers (fun x => letI := m x; Tree.prune (6*(B^300)⁻¹) (Tree.pool (L x) (B^300)⁻¹).toList) :=
  prune_fibers m hm _ ((pool_fibers m hm _ hL).map Finset.toList)

/-- In the cut characterization of connectivity, each cut can be
restricted to a subset of the current finite vertex set. -/
theorem together_on_vertices [PseudoMetricSpace Y] (S : Finset Y) (r : ℝ)
    {a b : Y} (ha : a ∈ S) (hb : b ∈ S) :
    Tree.Together S r a b ↔
      ∀ U ∈ S.powerset, Tree.ClosedUnder S r U → (a ∈ U ↔ b ∈ U) := by
  constructor
  · exact fun h U _ => h U
  intro h U hU
  have hclosed : Tree.ClosedUnder S r (U ∩ S) :=
    fun u hu v hv hd => mem_inter.mpr ⟨hU u (mem_inter.mp hu).1 v hv hd,hv⟩
  simpa only [mem_inter,ha,hb,and_true] using
    h (U ∩ S) (mem_powerset.mpr inter_subset_right) hclosed

include hm in
private theorem closed_meas (S U : Finset Y) (r : ℝ) :
    MeasurableSet {x | letI := m x; Tree.ClosedUnder S r U} := by
  refine all_meas U (p := fun x a => ∀ b ∈ S, (letI := m x; dist a b) ≤ r → b ∈ U) ?_
  intro a
  exact all_meas S (p := fun x b => (letI := m x; dist a b) ≤ r → b ∈ U)
    fun b => implies_meas (measurableSet_le (hm a b) measurable_const) _

include hm in
private theorem component_fibers (S : Finset Y) (r : ℝ) (a : S) :
    Fibers (fun x => letI := m x; Tree.component S r a.val) := by
  let p := fun (x : X) (b : Y) => ∀ U ∈ S.powerset,
    (letI := m x; Tree.ClosedUnder S r U) → (a.val ∈ U ↔ b ∈ U)
  have he : (fun x => letI := m x; Tree.component S r a.val) =
      (fun x => S.filter (p x)) := by
    funext x
    let _ := m x
    ext b
    rw [Tree.mem_component,mem_filter]
    by_cases hb : b ∈ S
    · exact and_congr_right (fun _ => together_on_vertices S r a.property hb)
    · simp [hb]
  rw [he]
  refine Fibers.filter S ?_
  intro b
  exact all_meas S.powerset
    (p := fun x U => (letI := m x; Tree.ClosedUnder S r U) → (a.val ∈ U ↔ b ∈ U))
    fun U => implies_meas (closed_meas m hm S U r) _

include hm in
theorem components_at_fibers (r : ℝ) {S : X → Finset Y} (hS : Fibers S) :
    Fibers (fun x => letI := m x; Tree.components (S x) r) := by
  refine hS.bind (fun A x => letI := m x; Tree.components A r) ?_
  intro A
  let f := fun (x : X) (a : A) => letI := m x; Tree.component A r a.val
  have hf : Fibers f := Fibers.all (component_fibers m hm A r)
  have he : (fun x => letI := m x; Tree.components A r) =
      (fun x => A.attach.image (f x)) := by
    funext x
    let _ := m x
    ext C
    simp [f,Tree.components]
  rw [he]
  exact hf.map (fun g => A.attach.image g)

include hm in
/-- Connected components at a search node are measurable with countable
range even when the pseudometric is recomputed for each observation. -/
theorem components_fibers (B : ℝ) {S : X → Finset Y} (hS : Fibers S) :
    Fibers (fun x => letI := m x; Tree.components (S x) (B^120)⁻¹) :=
  components_at_fibers m hm _ hS

#print axioms GMM.Full.vote_fibers
#print axioms GMM.Full.components_fibers
end GMM.Full
end
end PartVaryMetric

section PartVaryEq
noncomputable section
namespace GMM.Full
open Finset GMM.Tree
open scoped Classical
variable {Y R : Type*} [Fintype R]

/-- Agreement of all distances inside the proposed lists determines
the majority pool. -/
theorem pool_eq (m m' : PseudoMetricSpace Y) (L : R → Finset Y) (ν : ℝ)
    (h : ∀ u ∈ Finset.univ.biUnion L, ∀ v ∈ Finset.univ.biUnion L,
      (letI := m; dist u v) = (letI := m'; dist u v)) :
    (letI := m; Tree.pool L ν) = (letI := m'; Tree.pool L ν) := by
  ext a
  simp only [Tree.pool,mem_filter]
  refine and_congr_right fun ha => ?_
  have he : (letI := m; Tree.votes L ν a) = (letI := m'; Tree.votes L ν a) := by
    ext r
    simp only [Tree.votes,mem_filter,mem_univ,true_and]
    exact exists_congr fun b => and_congr_right fun hb => by
      rw [h a ha b (mem_biUnion.mpr ⟨r,mem_univ _,hb⟩)]
  rw [he]

/-- The greedy rule only probes distances among elements of the given list. -/
theorem prune_eq (m m' : PseudoMetricSpace Y) (l : List Y) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ u ∈ l, ∀ v ∈ l, (letI := m; dist u v) = (letI := m'; dist u v)) :
    (letI := m; Tree.prune r l) = (letI := m'; Tree.prune r l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ht := ih (fun u hu v hv =>
      h u (List.mem_cons.mpr (Or.inr hu)) v (List.mem_cons.mpr (Or.inr hv)))
    let A := letI := m; Tree.prune r l
    let C := letI := m'; Tree.prune r l
    change A = C at ht
    have he : (∀ b ∈ C, r < (letI := m; dist a b)) ↔
        (∀ b ∈ C, r < (letI := m'; dist a b)) := by
      refine forall_congr' fun b => forall_congr' fun hb => ?_
      have hbl : b ∈ l := by
        let _ := m'
        exact (Tree.prune_spec r hr l).1 b hb
      rw [h a (by simp) b (List.mem_cons.mpr (Or.inr hbl))]
    change (if ∀ b ∈ A, r < (letI := m; dist a b) then insert a A else A) =
      (if ∀ b ∈ C, r < (letI := m'; dist a b) then insert a C else C)
    rw [ht,if_congr he rfl rfl]

theorem vote_eq (m m' : PseudoMetricSpace Y) (L : R → Finset Y) (B : ℝ)
    (h : ∀ u ∈ Finset.univ.biUnion L, ∀ v ∈ Finset.univ.biUnion L,
      (letI := m; dist u v) = (letI := m'; dist u v)) :
    (letI := m; Tree.prune (6*(B^300)⁻¹) (Tree.pool L (B^300)⁻¹).toList) =
    (letI := m'; Tree.prune (6*(B^300)⁻¹) (Tree.pool L (B^300)⁻¹).toList) := by
  rw [pool_eq m m' L _ h]
  refine prune_eq m m' _ _ (by positivity) ?_
  intro u hu v hv
  exact h u (mem_filter.mp (mem_toList.mp hu)).1 v (mem_filter.mp (mem_toList.mp hv)).1

/-- A cut defining connectivity can be taken entirely inside the
vertex set, so distances to all outside labels are irrelevant. -/
theorem components_at_eq (m m' : PseudoMetricSpace Y) (S : Finset Y) (r : ℝ)
    (h : ∀ u ∈ S, ∀ v ∈ S, (letI := m; dist u v) = (letI := m'; dist u v)) :
    (letI := m; Tree.components S r) = (letI := m'; Tree.components S r) := by
  unfold Tree.components
  refine Finset.image_congr fun a ha => ?_
  ext b
  simp only [Tree.mem_component]
  refine and_congr_right fun hb => ?_
  rw [@together_on_vertices Y m S r a b ha hb, @together_on_vertices Y m' S r a b ha hb]
  refine forall_congr' fun U => forall_congr' fun hU => ?_
  have hsub := mem_powerset.mp hU
  have he : (letI := m; Tree.ClosedUnder S r U) ↔ (letI := m'; Tree.ClosedUnder S r U) := by
    refine forall_congr' fun u => forall_congr' fun hu =>
      forall_congr' fun v => forall_congr' fun hv => ?_
    rw [h u (hsub hu) v hv]
  exact imp_congr he Iff.rfl

theorem components_eq (m m' : PseudoMetricSpace Y) (S : Finset Y) (B : ℝ)
    (h : ∀ u ∈ S, ∀ v ∈ S, (letI := m; dist u v) = (letI := m'; dist u v)) :
    (letI := m; Tree.components S (B^120)⁻¹) =
    (letI := m'; Tree.components S (B^120)⁻¹) :=
  components_at_eq m m' S _ h

#print axioms GMM.Full.vote_eq
#print axioms GMM.Full.components_eq
end GMM.Full
end
end PartVaryEq

section PartUnrounded
noncomputable section
namespace GMM.Full
open MeasureTheory ProbabilityTheory GMM.Fit GMM.Gaussian GMM.Direction Finset
open GMM.Concrete (Target Chart PilotDraw DirDraw PilotHit DirHit dirLaw decideBox chart)
variable {d k n : ℕ} {B w : ℝ}

/-- Majority reconstruction using the original cube draws. -/
theorem exact_dir_bound (t : Target d k) (f : Chart d) (s : Fin n → V d) (hs : VC.Accurate k t.law B w s)
    (hB : 20001 ≤ B) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hdB : (d:ℝ) ≤ B/2) (hkB : 2000000*(k:ℝ) ≤ B) (hw : 0 < w) (hu : w ≤ 1) :
    ∃ E : Set (DirDraw d w), MeasurableSet E ∧ (dirLaw d w).real E ≤ w^3/B^15 ∧
      ∀ g ∉ E, DirHit t B w f s g := by
  have model := f.window t.m t.L t.hL t.weight t.hw t.total (by linarith : 0 < B)
  have hO : ∀ M, Bisection.Valid (problem k d B w M) (decideBox k d B w M) :=
    fun M => Classical.choose_spec (oracle_exists k d B w M)
  obtain ⟨E,hE,he,ho⟩ := VC.boosted_oracle_list (n := n) volume hO model
    (by linarith) hk hd (by linarith) hkB hw hu
  refine ⟨E,hE,he,?_⟩
  intro g hg
  obtain ⟨G,hG,hg'⟩ := ho g hg
  exact ⟨G,hG,fun i hi => (hg' i hi s hs).2⟩

private theorem union_budget {I X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} {b : ℝ}
    (F : Finset I) (hF : F.card ≤ k) (hb : 0 ≤ b)
    (E : I → Set X) (he : ∀ i, μ.real (E i) ≤ b) :
    μ.real (⋃ i ∈ F, E i) ≤ (k:ℝ)*b := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (sum_le_sum (fun i _ => he i)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hF) hb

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
theorem slots_bound (t : Target d k)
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
            DirHit t B w (chart hd (R p) u) s (g (slot p)) := by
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
    (fun p g => DirHit t B w (chart hd (R p) (u p)) s g)
    (fun p => exact_dir_bound t (chart hd (R p) (u p)) s hs hB hk hd hdB hkB hw hu)
  exact ⟨D,hn,fun g hg p hp => ⟨ha x hx p hp,hd' g hg p hp⟩⟩

#print axioms GMM.Full.exact_dir_bound
#print axioms GMM.Full.slots_bound
end GMM.Full
end
end PartUnrounded

section PartBaseTape
noncomputable section
namespace GMM.Full
open MeasureTheory GMM.Fit
variable {d k : ℕ} {B w : ℝ}

/-- Address a direction by its level, slot, and repetition. -/
def point (j : Fin (TreeCost.depth B w d k)) (a : Fin k)
    (r : Fin (VC.repetitions w)) : ℕ := Nat.pair j.val (Nat.pair a.val r.val)

/-- The complete direction family of the tape, extended by zero outside
its valid addresses. No coordinate of any draw is rounded. -/
def bases (z : Concrete.Tape k d B w) : Bases d := fun i =>
  let j := (Nat.unpair i).1
  let ar := Nat.unpair (Nat.unpair i).2
  if h : j < TreeCost.depth B w d k ∧ ar.1 < k ∧ ar.2 < VC.repetitions w then
    (z ⟨j,h.1⟩).2 ⟨ar.1,h.2.1⟩ ⟨ar.2,h.2.2⟩
  else 0

theorem bases_point (z : Concrete.Tape k d B w) (j : Fin (TreeCost.depth B w d k))
    (a : Fin k) (r : Fin (VC.repetitions w)) : bases z (point j a r) = (z j).2 a r := by
  simp [bases,point,Nat.unpair_pair]

theorem bases_measurable (k d : ℕ) (B w : ℝ) :
    Measurable (bases (k:=k) (d:=d) (B:=B) (w:=w)) := by
  apply Measurable.of_eval
  intro i
  simp only [bases]
  fun_prop

#print axioms GMM.Full.bases_point
#print axioms GMM.Full.bases_measurable
end GMM.Full
end
end PartBaseTape

section PartOutputVary
noncomputable section
namespace GMM.Full
open Finset GMM.Gaussian GMM.Tree MeasureTheory
open GMM.Direction (Fibers)
open scoped Classical

variable {X W : Type*} [MeasurableSpace X] {d k : ℕ}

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

private theorem all_checks {ι : Type*} {P : X → ι → Prop} (s : Finset ι)
    (h : ∀ i, Fibers (fun x => P x i)) :
    Fibers (fun x => ∀ i ∈ s, P x i) := by
  have hf := Fibers.all (f := fun x (i : s) => P x i.val) (fun i => h i.val)
  have he : (fun x => ∀ i ∈ s, P x i) = (fun x => ∀ i : s, P x i.val) := by
    funext x
    simp
  rw [he]
  exact hf.map (fun Q => ∀ i, Q i)

private theorem same_if {α : Type*} {p : Prop} {s t : Decidable p} {a b : α} :
    @ite α p s a b = @ite α p t a b := by
  cases Subsingleton.elim s t
  rfl

variable (m : X → PseudoMetricSpace W) (s : X → Search (Fin k) (Finset W) W)

/-- A varying pseudometric and a varying stopping decision are allowed.
Only the branches at a fixed path need to have countable range. -/
theorem frontier_fibers (B : ℝ)
    (hterm : ∀ p, MeasurableSet {x | (s x).terminal p})
    (hb : ∀ p, Fibers (fun x => letI := m x; components ((s x).retained p (B^120)⁻¹) (B^120)⁻¹)) (j : ℕ) :
    Fibers (fun x => letI := m x; (s x).frontier B j) := by
  induction j with
  | zero =>
    simp only [Search.frontier]
    exact Fibers.const _
  | succ j ih =>
    let step (x : X) (p : List (Finset W)) :=
      letI := m x
      if (s x).terminal p then ∅ else
        (components ((s x).retained p (B^120)⁻¹) (B^120)⁻¹).image (fun a => p ++ [a])
    have hs (p : List (Finset W)) : Fibers (fun x => step x p) :=
      (hb p).bind (fun C x =>
        if (s x).terminal p then ∅ else C.image (fun a => p ++ [a]))
        (fun C => Fibers.branch (hterm p) _ _)
    simp only [Search.frontier]
    exact ih.bind (fun u x => u.biUnion (step x)) (fun u => gather u hs)

/-- The width and output caps can be decided on countable-range data,
before mapping the surviving paths to the output parameters. -/
theorem checked_paths_fibers (B M v : ℝ)
    (hterm : ∀ p, MeasurableSet {x | (s x).terminal p})
    (hb : ∀ p, Fibers (fun x => letI := m x; components ((s x).retained p (B^120)⁻¹) (B^120)⁻¹)) :
    Fibers (fun x => letI := m x; (s x).checked B M v id) := by
  let K := Fintype.card (Fin k)
  let D := Search.depthCap K M v
  let F := fun x j => letI := m x; (s x).frontier B j
  have hF (j : ℕ) : Fibers (fun x => F x j) := frontier_fibers m s B hterm hb j
  have hW := all_checks (P := fun x j => (F x (j+1)).card ≤ K) (range D)
    (fun j => (hF (j+1)).map fun t => t.card ≤ K)
  have hO := gather (f := fun x j => (F x j).filter (s x).terminal) (range (D+1))
    (fun j => (hF j).bind (fun t x => t.filter (s x).terminal)
      (fun t => Fibers.filter t (p := fun x => (s x).terminal) hterm))
  simp only [Search.checked, Search.references, List.map_id]
  have h := hW.bind (fun ok x =>
    letI := m x
    let l := ((s x).outputs B D).toList
    if ok ∧ l.length ≤ K then l else [])
    (fun ok => hO.map fun u => if ok ∧ u.toList.length ≤ K then u.toList else [])
  convert h using 1
  funext x
  exact same_if

omit [MeasurableSpace X] in
private theorem execution_as_map (B M v : ℝ) (emit : X → List (Finset W) → Component d)
    (x : X) : letI := m x; (s x).checked B M v (emit x) = ((s x).checked B M v id).map (emit x) := by
  simp only [Search.checked, Search.references, List.map_id, List.length_map]
  split <;> rfl

theorem execute_measurable (B M v : ℝ)
    (hterm : ∀ p, MeasurableSet {x | (s x).terminal p})
    (hb : ∀ p, Fibers (fun x => letI := m x; components ((s x).retained p (B^120)⁻¹) (B^120)⁻¹))
    (emit : X → List (Finset W) → Component d)
    (he : ∀ p, Measurable (fun x => emit x p)) :
    Measurable (fun x => letI := m x; ((s x).checked B M v (emit x)).length) ∧
    ∀ i : ℕ, Measurable (fun x => letI := m x; (((s x).checked B M v (emit x))[i]?).getD (⟨1,0,by simp⟩ : Component d)) := by
  have hp := checked_paths_fibers m s B M v hterm hb
  simp only [execution_as_map m s B M v emit, List.length_map, List.getElem?_map]
  refine ⟨(hp.map List.length).measurable, fun i => ?_⟩
  refine hp.elim (fun l x => (l[i]?.map (emit x)).getD
    (⟨1,0,by simp⟩ : Component d)) ?_
  intro l
  cases l[i]? with
  | none => exact measurable_const
  | some p => exact he p

#print axioms GMM.Full.frontier_fibers
#print axioms GMM.Full.execute_measurable
end GMM.Full
end
end PartOutputVary

section PartLabelMeas
noncomputable section
namespace GMM.Full
open Matrix GMM.Fit GMM.Gaussian MeasureTheory GMM.Concrete
open scoped Classical
set_option maxHeartbeats 800000
variable {X : Type*} [MeasurableSpace X] {d : ℕ}

def MP (u : X → Param d) : Prop :=
  Measurable (fun x => (u x).mean) ∧ Measurable (fun x => (u x).cov)

variable {u v : X → Param d} {f g : X → Chart d}

private theorem matvec {A : X → Fit.Mat d} {v : X → V d}
    (hA : Measurable A) (hv : Measurable v) : Measurable (fun x => A x *ᵥ v x) := by
  apply Measurable.of_eval
  intro i
  change Measurable (fun x => ∑ j, A x i j * v x j)
  exact Finset.measurable_sum _ fun _ _ => hA.eval_matrix.mul hv.eval

private theorem matmul {A B : X → Fit.Mat d}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun x => A x * B x) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun _ _ => hA.eval_matrix.mul hB.eval_matrix

private theorem trn {A : X → Fit.Mat d} (hA : Measurable A) :
    Measurable (fun x => (A x)ᵀ) := by
  apply Measurable.of_eval_matrix
  intro i j
  exact hA.eval_matrix

private theorem euclidean {I : Type*} [Fintype I] {a : X → I → ℝ} (ha : Measurable a) :
    Measurable (fun x => Lift.nrm (a x)) := by
  unfold Lift.nrm
  exact (Finset.measurable_sum _ fun _ _ => ha.eval.pow_const 2).sqrt

theorem restore_measurable {z : X → Unwindow.Raw d} (hz : Measurable z) (B : ℝ) :
    MP (fun x => Concrete.decode (Unwindow.restore B (z x))) := by
  let M := fun x => Matrix.of (z x).2
  have hm : Measurable M := by
    apply Measurable.of_eval_matrix
    intro i j
    exact hz.snd.eval.eval
  have hl : Measurable (fun x => Unwindow.left (B^20) (M x)) := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Unwindow.left,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    exact measurable_const.sub (measurable_const.mul hm.eval_matrix)
  have hi := matrix_inv_measurable hl
  exact ⟨matvec hi hz.fst,matmul hm hi⟩

/-- The shared direction may vary continuously with the observed data. -/
theorem value_measurable {G : X → Bases d} (hG : Measurable G) (B : ℝ) (a : Label d) :
    MP (fun x => value B (G x) a) := by
  rcases a with ⟨i,a,K⟩|p
  · simp only [value]
    exact restore_measurable (entry_meas (hG.eval (a := i)) a K) B
  · simp only [value]
    exact ⟨measurable_const,measurable_const⟩

#print axioms value_measurable

theorem MP.dist (hu : MP u) (hv : MP v) : Measurable (fun x => dist (u x) (v x)) := by
  have hc : Measurable (fun x (ij : Fin d × Fin d) =>
      (u x).cov ij.1 ij.2 - (v x).cov ij.1 ij.2) :=
    Measurable.of_eval fun _ => hu.2.eval_matrix.sub hv.2.eval_matrix
  exact (euclidean (hu.1.sub hv.1)).add (euclidean hc)

theorem MP.reframe (hu : MP u) (hf : MeasChart f) (hg : MeasChart g) :
    MP (fun x => Concrete.reframe (f x).M (g x).M (f x).c (g x).c (u x)) := by
  have hA := matmul hg.A hf.2
  have hb := matvec hg.A (hf.1.sub hg.1)
  exact ⟨hb.add (matvec hA hu.1),matmul (matmul hA hu.2) (trn hA)⟩

#print axioms MP.dist
#print axioms MP.reframe

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem factor_measurable : Measurable (Pilot.factorOf (d := d)) := by
  exact CFC.measurable_sqrt

#print axioms factor_measurable

/-- The output component is represented by the inverse square root of
the fitted covariance, composed with the measured pilot chart. Outside
the positive definite branch the value is the fixed default. -/
theorem MP.emit (hu : MP u) (hf : MeasChart f) :
    Measurable (fun x => Concrete.emitAt (f x) (u x)) := by
  let A := fun x => (Pilot.factorOf (u x).cov)⁻¹
  have hA : Measurable A := matrix_inv_measurable (factor_measurable.comp hu.2)
  have hmat := matmul hA hf.A
  have hbias := (matvec hA hu.1).neg.add (matvec hA hf.b)
  have htest := posDef_measurable (f := u) hu.2
  have hM : Measurable (fun x => (Concrete.emitAt (f x) (u x)).matrix) := by
    have he : (fun x => (Concrete.emitAt (f x) (u x)).matrix) =
        fun x => if (u x).cov.PosDef then A x * (f x).A else 1 := by
      funext x
      by_cases h : (u x).cov.PosDef
      · rw [Concrete.emitAt,dite_eq_left h,ite_eq_left h]
        rfl
      · rw [Concrete.emitAt,dite_eq_right h,ite_eq_right h]
    rw [he]
    exact Measurable.ite htest hmat measurable_const
  have hb : Measurable (fun x => (Concrete.emitAt (f x) (u x)).bias) := by
    have he : (fun x => (Concrete.emitAt (f x) (u x)).bias) =
        fun x => if (u x).cov.PosDef then -(A x *ᵥ (u x).mean) + A x *ᵥ (f x).b else 0 := by
      funext x
      by_cases h : (u x).cov.PosDef
      · rw [Concrete.emitAt,dite_eq_left h,ite_eq_left h]
        rfl
      · rw [Concrete.emitAt,dite_eq_right h,ite_eq_right h]
    rw [he]
    exact Measurable.ite htest hbias measurable_const
  have hc : Measurable (fun x => Learner.coefficients (Concrete.emitAt (f x) (u x))) :=
    (Measurable.of_eval fun i => Measurable.of_eval fun j => hM.eval_matrix).prodMk hb
  rintro _ ⟨s,hs,rfl⟩
  exact hc hs

#print axioms MP.emit

end GMM.Full
end
end PartLabelMeas

