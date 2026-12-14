module
public import GMM
public import GMMExtras
public import GMMGeometry
public import GMMNode
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

section PartLocalRuns
noncomputable section
namespace GMM.Concrete
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree MeasureTheory
open scoped Classical
variable {d k n : ℕ} {B w : ℝ}

structure Target (d k : ℕ) where
  m : Fin k → V d
  L : Fin k → Fit.Mat d
  hL : ∀ i, (L i).det ≠ 0
  weight : Fin k → ℝ
  hw : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

def Target.g (t : Target d k) (i : Fin k) := Component.ofFactor (t.m i) (t.L i) (t.hL i)
def Target.law (t : Target d k) := Component.mixtureLaw t.g t.weight

def decideBox (k d : ℕ) (B w : ℝ) (M : ℕ → ℝ) :=
  Classical.choose (Direction.oracle_exists k d B w M)

def raw (k : ℕ) (Z : Data d n B w) (f : Chart d) (v : V d) :=
  Direction.bisectList k B w v (VC.observed f.coord B Z.shared) (decideBox k d B w)

def decode (z : Unwindow.Raw d) : Param d := ⟨z.1, Matrix.of z.2⟩

variable (hd : 0 < d) (Z : Data d n B w) (k : ℕ)

def live (p : Path d) := p.length < TreeCost.depth B w d k ∧ ready hd Z p

def runs (p : Path d) (r : Fin (VC.repetitions w)) : Cluster d :=
  if live hd Z k p then
    (Unwindow.recovered B (raw k Z (current hd Z p) (Z.directions p r))).image decode
  else ∅

def candidates (p : Path d) :=
  Tree.prune (6 * (B^300)⁻¹) (Tree.pool (runs hd Z k p) (B^300)⁻¹).toList

def passes (p : Path d) (x : Param d) :=
  ∀ q a, Edge q a p → ∃ y ∈ a, dist (transfer hd Z p q x) y ≤ (B^120)⁻¹/4

def kept (p : Path d) := (candidates hd Z k p).filter (passes hd Z p)

def branches (p : Path d) := components (kept hd Z k p) (B^120)⁻¹

def reachable (p : Path d) :=
  ∀ q a, Edge q a p → ¬terminal B q ∧ a ∈ branches hd Z k q

def active (p : Path d) (a : Cluster d) :=
  reachable hd Z k p ∧ ¬terminal B p ∧ a ∈ branches hd Z k p

theorem candidate_info {p : Path d} {x : Param d} (hB : 0 < B)
    (hx : x ∈ candidates hd Z k p) : live hd Z k p ∧ x.cov.IsHermitian := by
  have h := (Tree.prune_spec (6 * (B^300)⁻¹) (by positivity) _).1 x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_filter.mp (mem_toList.mp h)).1
  unfold runs at hi
  split at hi
  · rename_i hl
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact ⟨hl,Unwindow.recovered_symm (Unwindow.bisect_symm _ _ _ _ _ _) z hz⟩
  · simp at hi

theorem branch_info {p : Path d} {a : Cluster d} (hB : 0 < B)
    (ha : a ∈ branches hd Z k p) :
    pick a ∈ a ∧ live hd Z k p ∧ (pick a).cov.IsHermitian := by
  obtain ⟨hne,hsub⟩ := (clustering (kept hd Z k p) (B^120)⁻¹ (by positivity) _ le_rfl).1 a ha
  exact ⟨pick_mem hne,candidate_info hd Z k hB (mem_filter.mp (hsub (pick_mem hne))).1⟩

/-- Executable search specification in the real oracle model. The analysis
fields are unused by frontier, references, checked, and output. -/
def program : Search (Fin k) (Cluster d) (Param d) where
  truth := fun _ _ => ⟨0,0⟩
  localList := candidates hd Z k
  transfer := transfer hd Z
  active := active hd Z k
  cluster := fun _ a => a
  rep := fun _ => pick
  terminal := terminal B
  central := fun _ _ => False
  heavy := fun _ => False
  err := fun _ _ => 0
  vol := fun _ _ => 0

def execute := Tree.Search.checked (program hd Z k) B (TreeEvent.initial d B w)
  (TreeEvent.minimum B w) (emit hd Z)

variable {k : ℕ} (t : Target d k)

def truth (p : Path d) (i : Fin k) := (current hd Z p).target (t.m i) (t.L i)

def analyzed : Search (Fin k) (Cluster d) (Param d) :=
  { program hd Z k with
    truth := truth hd Z t
    central := fun p i => Pilot.central (t.m i) (t.L i) B ⊆ region hd Z p
    heavy := fun i => w ≤ t.weight i
    err := fun p i => dist (t.g i) (emit hd Z p)
    vol := fun p i => volume.real (Pilot.body (t.m i) (t.L i) (region hd Z p) B w) }

def call : TreeEvent.Call (Param d) (Component d) k :=
  ⟨analyzed hd Z t,VC.repetitions w,runs hd Z k,emit hd Z⟩

theorem valid_iff (p : Path d) :
    (analyzed hd Z t).Valid p ↔ reachable hd Z k p := by
  refine ⟨fun h q a he => ⟨(h q a he).1,(h q a he).2.2.2⟩,?_⟩
  intro h q a he
  refine ⟨(h q a he).1,?_,h q a he⟩
  obtain ⟨u,rfl⟩ := he
  exact fun r c hr => h r c (hr.extend _)

theorem frontier_eq (j : ℕ) :
    (analyzed hd Z t).frontier B j = (program hd Z k).frontier B j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Search.frontier,Search.frontier,ih]; rfl

theorem output_eq : TreeEvent.output (call hd Z t) d B w = execute hd Z k := by
  change (analyzed hd Z t).checked B _ _ _ = _
  unfold execute Search.checked Search.references Search.outputs
  simp only [frontier_eq hd Z t]
  rfl

end GMM.Concrete
end
#print axioms GMM.Concrete.branch_info
#print axioms GMM.Concrete.output_eq
end PartLocalRuns

section PartHits
noncomputable section
namespace GMM.Concrete
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree MeasureTheory
open scoped Classical
variable {d k n : ℕ} {B w : ℝ}

variable (t : Target d k)

def PilotHit (B w : ℝ) (R : Set (V d)) (u : Fin (TreeCost.pilots B w) → V d) :=
  (∀ i, w ≤ t.weight i → Pilot.central (t.m i) (t.L i) B ⊆ R →
    Pilot.Good (t.m i) (t.L i) (retained R u)) ∧
    ∃ (a : Fin (TreeCost.pilots B w) → Fin k)
      (z : Fin (TreeCost.pilots B w) → Optimize.H d),
      u = Pilot.observation a z t.m t.L ∧ Pilot.InBodies a z t.m t.L R B w

def DirHit (B w : ℝ) (f : Chart d) (s : Fin n → V d) (g : Fin (VC.repetitions w) → V d) :=
  let m := fun i => (f.target (t.m i) (t.L i)).mean
  let S := fun i => (f.target (t.m i) (t.L i)).cov
  ∃ G : Finset (Fin (VC.repetitions w)), VC.repetitions w < 2 * G.card ∧
    ∀ r ∈ G, Direction.Represents (fun i => VC.newMean B (m i) (S i))
      (fun i => VC.newCov B (S i)) (fun i => VC.newMass B (t.weight i) (m i) (S i))
      B w (Direction.bisectList k B w (g r) (VC.observed f.coord B s) (decideBox k d B w))

def Hits (hd : 0 < d) (Z : Data d n B w) (p : Path d) :=
  PilotHit t B w (region hd Z p) (Z.pilots p) ∧
  DirHit t B w (current hd Z p) Z.shared (Z.directions p)

def Success (hd : 0 < d) (Z : Data d n B w) (j : ℕ) :=
  ∀ p, reachable hd Z k p → ¬terminal B p → p.length < j → Hits t hd Z p

end GMM.Concrete
end
end PartHits

section PartCovLaw
noncomputable section
namespace GMM.Concrete
open GMM.Fit GMM.Optimize GMM.Gaussian GMM.Gaussian.Component GMM.Pilot Matrix
open MeasureTheory ProbabilityTheory Finset GMM.Direction
open scoped NNReal
variable {d k : ℕ}

/-- Substituting the inverse whitening map in the standard density gives
the usual determinant and precision form, for any nonsingular factor. -/
theorem density_factor (m : V d) (F : Fit.Mat d) (hF : F.det ≠ 0) :
    (ofFactor m F hF).density = Window.matrixDensity m (F * Fᵀ) := by
  have hp : (F * Fᵀ)⁻¹ = (F⁻¹)ᵀ * F⁻¹ := by
    rw [Matrix.mul_inv_rev,transpose_nonsing_inv]
  have hs : Real.sqrt ((2*Real.pi)^d) = (Real.sqrt (2*Real.pi))^d := by
    rw [show (2*Real.pi)^d = ((Real.sqrt (2*Real.pi))^d)^2 by
      rw [← pow_mul,mul_comm d,pow_mul,Real.sq_sqrt (by positivity)],Real.sqrt_sq (by positivity)]
  funext x
  have he : (x-m) ⬝ᵥ ((F * Fᵀ)⁻¹ *ᵥ (x-m)) =
      (F⁻¹ *ᵥ (x-m)) ⬝ᵥ (F⁻¹ *ᵥ (x-m)) := by
    rw [hp,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  change |F⁻¹.det| * Gaussian.standard (-(F⁻¹ *ᵥ m) + F⁻¹ *ᵥ x) = _
  rw [add_comm,← sub_eq_add_neg,← mulVec_sub,standard_formula,Window.matrixDensity,
    det_nonsing_inv,Ring.inverse_eq_inv,abs_inv,he,det_mul,det_transpose,← sq,
    Fintype.card_fin,Real.sqrt_mul (by positivity : 0 ≤ (2*Real.pi)^d),Real.sqrt_sq_eq_abs,hs]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_pow]
  ring

theorem law_factor (m : V d) (F : Fit.Mat d) (hF : F.det ≠ 0) :
    VC.matrixLaw m (F * Fᵀ) = law (ofFactor m F hF).density := by
  rw [density_factor]
  rfl

open scoped MatrixOrder

private theorem cov_sqrt {S : Fit.Mat d} (hs : S.PosDef) :
    factorOf S * (factorOf S)ᵀ = S := by
  have hp : (factorOf S).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have ht : (factorOf S)ᵀ = factorOf S := by simpa using hp.isHermitian.eq
  rw [ht]
  exact CFC.sqrt_mul_sqrt_self S hs.posSemidef.nonneg

theorem law_covariance (m : V d) {S : Fit.Mat d} (hs : S.PosDef) :
    VC.matrixLaw m S = law (ofCovariance m S hs).density := by
  have h := law_factor m (factorOf S) (factorOf_det hs)
  rw [cov_sqrt hs] at h
  exact h

theorem matrix_gaussian (m : V d) {S : Fit.Mat d} (hs : S.PosDef) :
    IsGaussian (VC.matrixLaw m S) := by
  let ν := VC.matrixLaw m S
  let A : V d → H d := WithLp.toLp 2
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have hA : Measurable A := (PiLp.volume_preserving_toLp (Fin d)).measurable
  have h₁ : IsGaussian (Measure.map A ν) := by
    unfold A ν
    rw [law_covariance m hs,ofCovariance_law]
    infer_instance
  have h₂ := isGaussian_map_equiv (μ := Measure.map A ν) L
  rw [Measure.map_map L.continuous.measurable hA,show (⇑L ∘ A) = id from rfl,Measure.map_id] at h₂
  exact h₂

private def projectionRow (m : V d) (F : Fit.Mat d) (v : V d) : V (d+1) :=
  Fin.cons (v ⬝ᵥ m) (Fᵀ *ᵥ v)

private theorem row_eval (m v : V d) (F : Fit.Mat d) (z : H d) :
    Direction.projection v (location m F z.ofLp) = Pilot.score (projectionRow m F v) z := by
  rw [Direction.projection_apply]
  change v ⬝ᵥ (m + F *ᵥ z.ofLp) = _
  rw [dotProduct_add,dotProduct_mulVec,← mulVec_transpose,Pilot.score]
  conv_rhs => rw [dotProduct,Fin.sum_univ_succ (n := d)]
  simp only [projectionRow,augmented,Fin.cons_zero,Fin.cons_succ,mul_one,dotProduct]

private theorem projection_factor (m v : V d) (F : Fit.Mat d) (hF : F.det ≠ 0) :
    Measure.map (Direction.projection v) (VC.matrixLaw m (F * Fᵀ)) =
      gaussianReal (v ⬝ᵥ m) (‖direction (projectionRow m F v)‖₊^2) := by
  have hm : Measurable (fun z : H d => location m F z.ofLp) :=
    (coords_measurable F m).comp (PiLp.volume_preserving_ofLp (Fin d)).measurable
  rw [law_factor m F hF,← location_law,Measure.map_map (Direction.projection v).measurable hm,
    show (⇑(Direction.projection v) ∘ (fun z : H d => location m F z.ofLp)) =
      Pilot.score (projectionRow m F v) from funext (row_eval m v F),score_law]
  simp [projectionRow]

private theorem factor_mean (m v : V d) (F : Fit.Mat d) (hF : F.det ≠ 0) :
    (∫ x, Direction.projection v x ∂VC.matrixLaw m (F*Fᵀ)) = v ⬝ᵥ m := by
  have h := integral_map (μ := VC.matrixLaw m (F*Fᵀ))
    (Direction.projection v).measurable.aemeasurable (measurable_id (α := ℝ)).aestronglyMeasurable
  rw [projection_factor m v F hF] at h
  exact h.symm.trans integral_id_gaussianReal

private theorem factor_variance (m v : V d) (F : Fit.Mat d) (hF : F.det ≠ 0) :
    variance (Direction.projection v) (VC.matrixLaw m (F*Fᵀ)) = v ⬝ᵥ ((F*Fᵀ) *ᵥ v) := by
  have h := variance_map (μ := VC.matrixLaw m (F*Fᵀ)) (X := id) measurable_id.aemeasurable
    (Direction.projection v).measurable.aemeasurable
  rw [projection_factor m v F hF,variance_id_gaussianReal] at h
  rw [← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
  refine h.symm.trans ?_
  rw [NNReal.coe_pow,coe_nnnorm,EuclideanSpace.norm_sq_eq]
  simp [Pilot.direction,projectionRow,Real.norm_eq_abs,dotProduct,← sq]

/-- The exact first and projected second centered moments of each positive
definite matrix density, without requiring any additional moment assumptions. -/
theorem matrix_parameters (m : Fin k → V d) (S : Fin k → Fit.Mat d)
    (hs : ∀ i, (S i).PosDef) :
    Direction.Parameters (fun i => VC.matrixLaw (m i) (S i)) m (fun i a b => S i a b) := by
  constructor
  · intro i j
    have h := factor_mean (m i) (Pi.single j 1) (factorOf (S i)) (factorOf_det (hs i))
    rw [cov_sqrt (hs i)] at h
    simpa [Direction.projection_apply,dotProduct,Pi.single_apply] using h
  · intro i v
    have h := factor_variance (m i) v (factorOf (S i)) (factorOf_det (hs i))
    rw [cov_sqrt (hs i)] at h
    exact h

#print axioms GMM.Concrete.matrix_parameters
#print axioms GMM.Concrete.law_factor
#print axioms GMM.Concrete.matrix_gaussian
end GMM.Concrete
end
end PartCovLaw

section PartChartLaw
noncomputable section
namespace GMM.Concrete
open GMM.Fit GMM.Gaussian GMM.Gaussian.Component GMM.Pilot Matrix
open MeasureTheory ProbabilityTheory Finset GMM.Direction
variable {d k : ℕ}

theorem Chart.factor_map (f : Chart d) (m : V d) (L : Fit.Mat d) (hL : L.det ≠ 0) :
    Measure.map (VC.affine f.coord) (law (ofFactor m L hL).density) =
      VC.matrixLaw (f.target m L).mean (f.target m L).cov := by
  have hF : (f.A * L).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero f.invertible hL
  have hx : Measurable (Pilot.location m L) := coords_measurable L m
  have he : VC.affine f.coord ∘ Pilot.location m L = Pilot.location (f.act m) (f.A * L) := by
    rw [f.affine]
    exact funext (Pilot.transform_location f.apply m L)
  change _ = VC.matrixLaw (f.act m) ((f.A*L)*(f.A*L)ᵀ)
  rw [law_factor _ _ hF, law_ofFactor, law_ofFactor,
    Measure.map_map (VC.affine_measurable _) hx, he]

theorem map_mixture (g : Fin k → Component d) (w : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (T : V d → V d) (hT : Measurable T) :
    Measure.map T (mixtureLaw g w) =
      Direction.components (fun i => Measure.map T (law (g i).density)) w := by
  ext S hs
  rw [Measure.map_apply hT hs, mixtureLaw, Taylor.under, withDensity_apply _ (hT hs),
    Direction.components, Measure.finsetSum_apply]
  unfold Composition.mix
  have hsum (x : V d) := ENNReal.ofReal_sum_of_nonneg (s := univ)
    (fun i _ => mul_nonneg (hw i) ((g i).isDensity.nonnegative x))
  simp_rw [hsum]
  rw [lintegral_finsetSum _ (fun i _ =>
    (show Measurable (fun x => w i * (g i).density x) from measurable_const.mul
      (g i).measurable).ennreal_ofReal)]
  refine sum_congr rfl ?_
  intro i _
  simp_rw [ENNReal.ofReal_mul (hw i)]
  rw [lintegral_const_mul _ (g i).measurable.ennreal_ofReal, Measure.smul_apply,
    smul_eq_mul, Measure.map_apply hT hs, Gaussian.law, withDensity_apply _ (hT hs)]

/-- The actual law of the mixture in any nonsingular chart satisfies the
window model, including its post-window moments and component masses. -/
theorem Chart.window (f : Chart d) (m : Fin k → V d) (L : Fin k → Fit.Mat d)
    (hL : ∀ i, (L i).det ≠ 0) (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) {B : ℝ} (hB : 0 < B) :
    let t := fun i => f.target (m i) (L i)
    VC.WindowModel (mixtureLaw (fun i => ofFactor (m i) (L i) (hL i)) w) f.coord B
      (fun i => VC.newMean B (t i).mean (t i).cov)
      (fun i => VC.newCov B (t i).cov)
      (fun i => VC.newMass B (w i) (t i).mean (t i).cov) := by
  let g := fun i => ofFactor (m i) (L i) (hL i)
  let t := fun i => f.target (m i) (L i)
  let μ := mixtureLaw g w
  let S := fun i => (t i).cov
  let M := fun i => (t i).mean
  let Q := fun i => S i * Window.contraction (B^20) (S i)
  let m' := fun i => VC.newMean B (M i) (S i)
  let ν := fun i => VC.matrixLaw (m' i) (Q i)
  have hm : IsProbabilityMeasure μ := mixtureLaw_probability g w hw hsum
  have hs (i) : (S i).PosDef := f.pd _ _ (hL i)
  have hq (i) : (Q i).PosDef :=
    (Window.contraction_spec (hs i) (by positivity : 0 < B^20)).2.1
  have hn : ∀ i, IsGaussian (ν i) := fun i => matrix_gaussian (m' i) (hq i)
  have hw' (i) : 0 ≤ w i ∧ w i ≤ 1 :=
    ⟨hw i, (single_le_sum (f:=w) (fun i _ => hw i) (mem_univ i)).trans_eq hsum⟩
  have hl : Measure.map (VC.affine f.coord) μ =
      Direction.components (fun i => VC.matrixLaw (M i) (S i)) w := by
    unfold μ
    rw [map_mixture g w hw _ (VC.affine_measurable _)]
    exact congrArg (fun U => Direction.components U w) (funext fun i => f.factor_map _ _ (hL i))
  exact VC.model_from_affine_density (μ := μ) (T := f.coord) (m := M) (S := S)
    (w := w) (ν := ν) hB hs hw' hl (fun _ => rfl) (matrix_parameters m' Q hq)

#print axioms GMM.Concrete.Chart.window
end GMM.Concrete
end
end PartChartLaw

section PartOracleMeas
noncomputable section
namespace GMM.Direction
open GMM.Bisection MeasureTheory

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

private theorem closed_all {A : Sort*} {T : Type*} [TopologicalSpace T]
    {P : T → A → Prop} (h : ∀ i, IsClosed {x | P x i}) :
    IsClosed {x | ∀ i, P x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

/-- Fixing the box leaves a closed feasibility relation on the moment vector
and the witness. The entire witness coordinate lies in a compact set. -/
theorem feasibility_closed (k d : ℕ) (B w : ℝ) (b : Box (Axes k)) :
    IsClosed {M : ℕ → ℝ | Feasible (problem k d B w M) b} := by
  let K := Set.Icc b.lo b.hi
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let A : Set ((ℕ → ℝ) × K) := {z | problem k d B w z.1 z.2.val}
  have hcoord (a : Axes k) : Continuous (fun z : (ℕ → ℝ) × K => z.2.val a) :=
    (continuous_apply a).comp (continuous_subtype_val.comp continuous_snd)
  have hheat (j : ℕ) : Continuous (fun z : ℝ × ℝ => GMM.Transport.heat z j) := by
    unfold GMM.Transport.heat
    fun_prop
  have hsum (j : ℕ) : Continuous (fun z : (ℕ → ℝ) × K =>
      ∑ i : Fin k, z.2.val (i,0) * GMM.Transport.heat (z.2.val (i,1),z.2.val (i,2)) j) :=
    continuous_finsetSum _ fun i _ =>
      (hcoord (i,0)).mul ((hheat j).comp ((hcoord (i,1)).prodMk (hcoord (i,2))))
  have hA : IsClosed A := by
    unfold A problem Constraints
    refine IsClosed.inter (closed_all fun i => ?_) (IsClosed.inter ?_
      (IsClosed.inter (closed_all fun i => ?_) (IsClosed.inter
        (closed_all fun i => IsClosed.inter ?_ ?_)
        (closed_all fun j => closed_all fun _ => ?_))))
    · exact isClosed_le continuous_const (hcoord (i,0))
    · exact isClosed_le (continuous_finsetSum Finset.univ
        (fun i _ => hcoord (i,0))) (continuous_const (y := (1:ℝ)))
    · exact isClosed_le (hcoord (i,1)).abs continuous_const
    · exact isClosed_le (continuous_const (y := (0:ℝ))) (hcoord (i,2))
    · exact isClosed_le (hcoord (i,2)) (continuous_const (y := 9*(d:ℝ)*B^20))
    · exact isClosed_le ((hsum j).sub ((continuous_apply j).comp continuous_fst)).abs
        continuous_const
  have he : {M : ℕ → ℝ | Feasible (problem k d B w M) b} = Prod.fst '' A := by
    ext M
    constructor
    · rintro ⟨x,hx,hb⟩
      exact ⟨(M,⟨x,⟨fun i => (hb i).1,fun i => (hb i).2⟩⟩),hx,rfl⟩
    rintro ⟨⟨M,x⟩,h,rfl⟩
    exact ⟨x.val,h,fun i => ⟨x.property.1 i,x.property.2 i⟩⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace A hA

variable {X : Type*} [MeasurableSpace X] {M : X → ℕ → ℝ}

theorem oracle_yes (hM : ∀ j, Measurable (fun x => M x j))
    (k d : ℕ) (B w : ℝ) (b : Box (Axes k)) :
    MeasurableSet {x | Classical.choose (oracle_exists k d B w (M x)) b = true} := by
  have he : {x | Classical.choose (oracle_exists k d B w (M x)) b = true} =
      M ⁻¹' {t | Feasible (problem k d B w t) b} := by
    ext x
    exact Classical.choose_spec (oracle_exists k d B w (M x)) b
  rw [he]
  exact (feasibility_closed k d B w b).measurableSet.preimage (Measurable.of_eval hM)

/-- Countable-range maps with measurable fibers. The codomain needs
no measurable-space structure. -/
def Fibers {Y : Type*} (f : X → Y) : Prop :=
  (Set.range f).Countable ∧ ∀ y, MeasurableSet {x | f x = y}

namespace Fibers

variable {Y Z : Type*} {f : X → Y}

theorem const (y : Y) : Fibers (fun _ : X => y) := by
  refine ⟨(Set.countable_singleton y).mono ?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact rfl
  intro z
  by_cases h : y = z <;> simp [h]

theorem branch {p : X → Prop} [DecidablePred p] (h : MeasurableSet {x | p x})
    (a b : Y) : Fibers (fun x => if p x then a else b) := by
  refine ⟨((Set.countable_singleton b).insert a).mono ?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    by_cases hx : p x <;> simp [hx]
  intro y
  have he : {x | (if p x then a else b) = y} =
      ({x | p x} ∩ {x : X | a = y}) ∪ ({x | p x}ᶜ ∩ {x : X | b = y}) := by
    ext x
    by_cases hx : p x <;> simp [hx]
  rw [he]
  exact (h.inter ((const a).2 y)).union (h.compl.inter ((const b).2 y))

theorem bind (hf : Fibers f) (g : Y → X → Z) (hg : ∀ y, Fibers (g y)) :
    Fibers (fun x => g (f x) x) := by
  let _ : Countable (Set.range f) := hf.1.to_subtype
  constructor
  · have hs : Set.range (fun x => g (f x) x) ⊆
        ⋃ y : Set.range f, Set.range (g y.val) := by
      rintro _ ⟨x,rfl⟩
      exact Set.mem_iUnion.mpr ⟨⟨f x,x,rfl⟩,x,rfl⟩
    exact (Set.countable_iUnion (fun y : Set.range f => (hg y.val).1)).mono hs
  intro z
  have he : {x | g (f x) x = z} =
      ⋃ y : Set.range f, {x | f x = y.val} ∩ {x | g y.val x = z} := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iUnion.mpr ⟨⟨f x,x,rfl⟩,rfl,hx⟩
    intro hx
    obtain ⟨y,hy,hz⟩ := Set.mem_iUnion.mp hx
    change f x = y.val at hy
    change g (f x) x = z
    rw [hy]
    exact hz
  rw [he]
  exact MeasurableSet.iUnion fun y => (hf.2 _).inter ((hg y.val).2 _)

theorem map (hf : Fibers f) (g : Y → Z) : Fibers (fun x => g (f x)) :=
  hf.bind (fun y _ => g y) (fun _ => const _)


theorem all {ι : Type*} [Fintype ι] {f : X → ι → Y}
    (hf : ∀ i, Fibers (fun x => f x i)) : Fibers f := by
  let R := fun i => Set.range (fun x => f x i)
  let _ : ∀ i, Countable (R i) := fun i => (hf i).1.to_subtype
  constructor
  · refine (Set.countable_range (fun y : ∀ i, R i => fun i => (y i).val)).mono ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨fun i => ⟨f x i,x,rfl⟩,rfl⟩
  intro y
  have he : {x | f x = y} = ⋂ i, {x | f x i = y i} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,funext_iff]
  rw [he]
  exact MeasurableSet.iInter fun i => (hf i).2 (y i)


theorem elim (hf : Fibers f) (g : Y → X → Z) [MeasurableSpace Z]
    (hg : ∀ y, Measurable (g y)) : Measurable (fun x => g (f x) x) := by
  let _ : Countable (Set.range f) := hf.1.to_subtype
  intro A hA
  have he : (fun x => g (f x) x) ⁻¹' A =
      ⋃ y : Set.range f, {x | f x = y.val} ∩ (g y.val ⁻¹' A) := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iUnion.mpr ⟨⟨f x,x,rfl⟩,rfl,hx⟩
    intro hx
    obtain ⟨y,hy,hz⟩ := Set.mem_iUnion.mp hx
    change f x = y.val at hy
    change g (f x) x ∈ A
    rw [hy]
    exact hz
  rw [he]
  exact MeasurableSet.iUnion fun y => (hf.2 _).inter ((hg y.val) hA)

theorem measurable [MeasurableSpace Y] (hf : Fibers f) : Measurable f :=
  hf.elim (fun y _ => y) (fun _ => measurable_const)

theorem filter {ι : Type*} (s : Finset ι) {p : X → ι → Prop}
    [∀ x, DecidablePred (p x)] (h : ∀ i, MeasurableSet {x | p x i}) :
    Fibers (fun x => s.filter (p x)) := by
  classical
  let t := fun (x : X) (i : ↑s) => if p x i.val then true else false
  have ht : Fibers t := Fibers.all fun i => Fibers.branch (h i.val) true false
  let out := fun a : ↑s → Bool => s.filter fun i => ∃ hi : i ∈ s, a ⟨i,hi⟩ = true
  have he : (fun x => out (t x)) = fun x => s.filter (p x) := by
    funext x
    ext i
    by_cases hi : i ∈ s <;> simp [out,t,hi]
  rw [← he]
  exact ht.map out

end Fibers

private theorem sweep_fibers {ι : Type*} [DecidableEq ι] {O : X → Box ι → Bool}
    (hO : ∀ b, MeasurableSet {x | O x b = true}) (L : List ι)
    {b : X → Box ι} (hb : Fibers b) :
    Fibers (fun x => sweep (O x) L (b x)) := by
  induction L generalizing b with
  | nil => simpa only [sweep] using hb
  | cons i L ih =>
    simp only [sweep]
    apply ih
    exact hb.bind (fun c x => step (O x) c i)
      (fun c => Fibers.branch (hO (low c i)) (low c i) (high c i))

theorem refine_fibers {ι : Type*} [DecidableEq ι] [Fintype ι]
    {O : X → Box ι → Bool} (hO : ∀ b, MeasurableSet {x | O x b = true})
    (b : Box ι) (n : ℕ) : Fibers (fun x => refineBox (O x) b n) := by
  induction n with
  | zero => simpa only [refineBox] using (Fibers.const (X := X) b)
  | succ n ih =>
    simp only [refineBox]
    exact sweep_fibers hO _ ih

/-- The implemented Boolean decisions may use classical existence. For each
box their truth set is the preimage of a closed set of moment vectors. -/
theorem search_fibers (hM : ∀ j, Measurable (fun x => M x j))
    (k d : ℕ) (B w : ℝ) :
    let f := fun x => search k d B w (Classical.choose (oracle_exists k d B w (M x)))
    (Set.range f).Countable ∧ ∀ y, MeasurableSet {x | f x = y} := by
  exact (refine_fibers (O := fun x => Classical.choose (oracle_exists k d B w (M x)))
    (oracle_yes hM k d B w) (domain k d B w) (MomentMesh.rounds k (B/w))).map
    (fun b => decode b.lo)

#print axioms GMM.Direction.search_fibers

end GMM.Direction
end
end PartOracleMeas

section PartListFibers
noncomputable section
namespace GMM.Direction
open GMM.Bisection GMM.Lift MeasureTheory

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {X : Type*} [MeasurableSpace X] {d : ℕ}
  {M : X → VC.Point d → ℕ → ℝ}

theorem fixed_list_fibers (g : VC.Point d) (hM : ∀ v j, Measurable (fun x => M x v j))
    (k : ℕ) (B w : ℝ) :
    Fibers (fun x => bisectList k B w g (M x)
      (fun m => Classical.choose (oracle_exists k d B w m))) := by
  classical
  let O := fun m => Classical.choose (oracle_exists k d B w m)
  let D := directions g (1/B^65)
  let F := fun x => bisectFit k B w g (M x) O
  let T := fun x (v : ↑D) => F x v.val
  have hT : Fibers T := by
    apply Fibers.all
    intro v
    have h (j : ℕ) : Measurable (fun x => readout k B g (M x) v.val j) := by
      by_cases hj : v.val ∈ directions g (1/B^65) ∧ j ≤ 4*k-2
      · simpa only [readout,ite_eq_left hj] using hM v.val j
      simp only [readout,ite_eq_right hj]
      exact measurable_const
    have he : Fintype.card (Fin d) = d := Fintype.card_fin d
    unfold T F bisectFit
    rw [he]
    exact search_fibers (M := fun x => readout k B g (M x) v.val) h k d B w
  let extend := fun (t : ↑D → ScalarFit k) (v : VC.Point d) =>
    if hv : v ∈ D then t ⟨v,hv⟩ else search k d B w (O 0)
  have hext (x : X) : extend (T x) = F x := by
    funext v
    by_cases hv : v ∈ D
    · simp [extend,hv,T]
    have hz : readout k B g (M x) v = 0 := by
      funext j
      have h : v ∉ directions g (1/B^65) := hv
      simp only [readout,h,false_and,ite_false,Pi.zero_apply]
    simp only [extend,dite_eq_right hv,F,bisectFit,hz,Fintype.card_fin]
  let out := fun t : ↑D → ScalarFit k =>
    listing g B (w / (20 * budget k (Fintype.card (Fin d))))
      (fun v => (extend t v).node) (fun v => (extend t v).weight)
  have heq : (fun x => out (T x)) = (fun x => bisectList k B w g (M x) O) := by
    funext x
    unfold out
    rw [hext]
    rfl
  rw [← heq]
  exact hT.map out

/-- A random base direction of countable range gives countable-range
output lists. At any fixed base, the observations themselves can have
arbitrary range. Only finitely many projected fits enter the list. -/
theorem list_fibers {g : X → VC.Point d} (hG : Fibers g)
    (hM : ∀ v j, Measurable (fun x => M x v j)) (k : ℕ) (B w : ℝ) :
    Fibers (fun x => bisectList k B w (g x) (M x)
      (fun m => Classical.choose (oracle_exists k d B w m))) :=
  hG.bind (fun v x => bisectList k B w v (M x)
    (fun m => Classical.choose (oracle_exists k d B w m)))
    (fun v => fixed_list_fibers v hM k B w)

#print axioms GMM.Direction.list_fibers

theorem observed_measurable {n : ℕ} {T : X → VC.Coordinates d} {z : X → Fin n → VC.Point d}
    (hT : Measurable T) (hz : Measurable z) (B : ℝ) (v : VC.Point d) (j : ℕ) :
    Measurable (fun x => VC.observed (T x) B (z x) v j) := by
  have ha (i : Fin n) (l : Fin d) :
      Measurable (fun x => VC.affine (T x) (z x i) l) := by
    simp_rw [VC.affine_eq]
    exact hT.eval.eval.add (Finset.measurable_sum _
      (fun _ _ => hT.eval.eval.mul hz.eval.eval))
  unfold VC.observed
  refine Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _
  have he : Measurable (fun x => VC.energy (T x) (B^10) (z x i)) :=
    (Finset.measurable_sum _ (fun l _ => (ha i l).pow_const 2)).div_const _
  have hs : Measurable (fun x => VC.score (T x) v (z x i)) := by
    unfold VC.score dotProduct
    exact Finset.measurable_sum _ (fun l _ => measurable_const.mul (ha i l))
  exact he.neg.exp.mul (hs.pow_const j)

/-- A randomly selected affine map and the shared batch may be dependent. -/
theorem observed_list_fibers {n : ℕ} {T : X → VC.Coordinates d} {z : X → Fin n → VC.Point d}
    {g : X → VC.Point d} (hG : Fibers g) (hT : Measurable T) (hz : Measurable z)
    (k : ℕ) (B w : ℝ) :
    Fibers (fun x => bisectList k B w (g x) (VC.observed (T x) B (z x))
      (fun m => Classical.choose (oracle_exists k d B w m))) :=
  list_fibers (M := fun x => VC.observed (T x) B (z x)) hG
    (observed_measurable hT hz B) k B w

#print axioms GMM.Direction.observed_list_fibers

end GMM.Direction
end
end PartListFibers

section PartSnap
/-! Countable choices for the random direction. Rounding a draw to a
grid of mesh B⁻⁷⁰ preserves the simultaneous ordering on the complement
of a slightly enlarged collection of small-gap events. -/
noncomputable section
namespace GMM.Direction
open MeasureTheory Finset GMM.Lift

variable {d : ℕ} {B : ℝ}

def decodeSnap (B : ℝ) (a : Fin d → ℤ) : Vec (Fin d) :=
  fun i => max (-1) (min 1 ((a i : ℝ) / B^70))

def snap (B : ℝ) (g : Vec (Fin d)) : Vec (Fin d) :=
  decodeSnap B (fun i => ⌊g i * B^70⌋)

theorem snap_countable (B : ℝ) : (Set.range (snap (d := d) B)).Countable := by
  apply (Set.countable_range (decodeSnap (d := d) B)).mono
  rintro _ ⟨g,rfl⟩
  exact ⟨fun i => ⌊g i * B^70⌋, rfl⟩

theorem snap_measurable (B : ℝ) : Measurable (snap (d := d) B) := by
  apply Measurable.of_eval
  intro i
  have h : Measurable (fun g : Vec (Fin d) => ⌊g i * B^70⌋) :=
    ((measurable_pi_apply i).mul_const _).floor
  have hc : Measurable (fun g : Vec (Fin d) => (⌊g i * B^70⌋ : ℝ)) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp h
  exact measurable_const.max (measurable_const.min (hc.div_const _))

theorem snap_cube (B : ℝ) (g : Vec (Fin d)) (i : Fin d) :
    |snap B g i| ≤ 1 := by
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem snap_close (hB : 0 < B) {g : Vec (Fin d)} (hg : g ∈ cube (Fin d)) (i : Fin d) :
    |g i - snap B g i| ≤ 1/B^70 := by
  have h1 : (⌊g i * B^70⌋ : ℝ) / B^70 ≤ g i :=
    (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)
  have h2 : g i ≤ (⌊g i * B^70⌋ : ℝ) / B^70 + 1/B^70 := by
    rw [← add_div,le_div_iff₀ (by positivity)]
    exact (Int.lt_floor_add_one _).le
  obtain ⟨hlo,hhi⟩ := abs_le.mp (mem_cube.mp hg i)
  have hu : snap B g i ≤ g i := max_le hlo ((min_le_right _ _).trans h1)
  have hl : (⌊g i * B^70⌋ : ℝ) / B^70 ≤ snap B g i :=
    (le_min (h1.trans hhi) le_rfl).trans (le_max_right _ _)
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  linarith

private theorem gap_diff (m m' g y : Vec (Fin d)) (K K' : Mat (Fin d)) :
    gap m m' K K' g - gap m m' K K' y =
      2 * (∑ i, (g i - y i)*(m i - m' i)) +
        ∑ i, ∑ j, (K i j - K' i j)*(g i*g j - y i*y j) := by
  have hl (i : Fin d) : (g i - y i)*(m i - m' i) =
      (g i*m i - g i*m' i) - (y i*m i - y i*m' i) := by ring
  have hq (i j : Fin d) : (K i j - K' i j)*(g i*g j - y i*y j) =
      (g i*(K i j*g j) - g i*(K' i j*g j)) -
      (y i*(K i j*y j) - y i*(K' i j*y j)) := by ring
  have hb (L : Mat (Fin d)) (x : Vec (Fin d)) :
      bil L x x = ∑ i, ∑ j, x i*(L i j*x j) := by simp only [bil,row,mul_sum]
  simp only [gap,u,hb,hl,hq,sum_sub_distrib]
  ring

private theorem bounded_sum {C : ℝ} (hd : (Fintype.card (Fin d) : ℝ) ≤ B)
    (hC : 0 ≤ C) {f : Fin d → ℝ} (hf : ∀ i, |f i| ≤ C) :
    |∑ i, f i| ≤ B*C := by
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum (fun i _ => hf i)).trans (by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hd hC)

private theorem gap_snap {m m' g : Vec (Fin d)} {K K' : Mat (Fin d)} {C : ℝ}
    (hB : 16 ≤ B) (hd : (Fintype.card (Fin d) : ℝ) ≤ B) (hc : 0 ≤ C)
    (hm : ∀ i, |m i - m' i| ≤ C) (hk : ∀ i j, |K i j - K' i j| ≤ C)
    (hg : g ∈ cube (Fin d)) :
    |gap m m' K K' g - gap m m' K K' (snap B g)| ≤ C/B^60 := by
  have hb : 0 < B := by linarith
  let y := snap B g
  let δ := 1/B^70
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have he (i : Fin d) : |g i - y i| ≤ δ := snap_close hb hg i
  have hp (i j : Fin d) : |g i*g j - y i*y j| ≤ 2*δ := by
    rw [show g i*g j - y i*y j = g i*(g j-y j)+(g i-y i)*y j by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul (mem_cube.mp hg i) (he j) (abs_nonneg _) zero_le_one)
      (mul_le_mul (he i) (snap_cube B g j) (abs_nonneg _) hδ)).trans_eq (by ring)
  rw [gap_diff]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  calc
    _ ≤ 2*(B*(δ*C)) + B*(B*(C*(2*δ))) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply bounded_sum hd (by positivity)
        intro i
        rw [abs_mul]
        exact mul_le_mul (he i) (hm i) (abs_nonneg _) hδ
      · apply bounded_sum hd (by positivity)
        intro i
        apply bounded_sum hd (by positivity)
        intro j
        rw [abs_mul]
        exact mul_le_mul (hk i j) (hp i j) (abs_nonneg _) hc
    _ = (2*B+2*B^2)*C/B^70 := by unfold δ; ring
    _ ≤ B^10*C/B^70 := by
      have h3 : 2*B+2*B^2 ≤ B^3 := by
        nlinarith [mul_nonneg (show 0 ≤ B-16 by linarith) (sq_nonneg B)]
      have hh : 2*B+2*B^2 ≤ B^10 :=
        h3.trans (pow_le_pow_right₀ (by linarith) (by decide))
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh hc) (by positivity)
    _ = _ := by field_simp

variable {A : Type*} [Fintype A] (μ : Measure (Vec (Fin d))) [μ.IsAddHaarMeasure]
  [Nonempty (Fin d)]

private theorem snap_pair (m m' : Vec (Fin d)) (K K' : Mat (Fin d))
    (hK : Sym K) (hK' : Sym K') (hB : 20001 ≤ B)
    (hd : (Fintype.card (Fin d) : ℝ) ≤ B/2) :
    ∃ S : Set (Vec (Fin d)), IsCompact S ∧ S ⊆ cube (Fin d) ∧
      μ.real S ≤ 4/(B/2)^16 * μ.real (cube (Fin d)) ∧
      ∀ g ∈ cube (Fin d), g ∉ S → ∀ v, Queried (snap B g) (1/B^65) v →
        (u m K v < u m' K' v ↔ u m K (snap B g) < u m' K' (snap B g)) := by
  have hb : 0 < B := by linarith
  by_cases he : m = m' ∧ K = K'
  · refine ⟨∅,isCompact_empty,Set.empty_subset _,?_,?_⟩
    · rw [measureReal_empty]
      exact mul_nonneg (by positivity) measureReal_nonneg
    · simp [he.1,he.2]
  obtain ⟨C,hc,hm,hk,hμ⟩ := small_ball μ (by linarith : 16 ≤ B/2) hd hK hK' he
  have hcomp : IsCompact (small m m' K K' (B/2) C) := by
    have h : IsCompact (cube (Fin d)) := isCompact_Icc
    refine h.inter_right (isClosed_le ?_ continuous_const)
    unfold gap u bil row
    fun_prop
  refine ⟨_,hcomp,Set.inter_subset_left,hμ,?_⟩
  intro g hg hbad v hv
  have h0 : 16 ≤ B := by linarith
  have hd' : (Fintype.card (Fin d) : ℝ) ≤ B := by linarith
  have hgap : C/B^60 < |gap m m' K K' (snap B g)| := by
    have hbig : C/(B/2)^60 < |gap m m' K K' g| :=
      lt_of_not_ge (fun h => hbad ⟨hg,h⟩)
    have hsmall : 2*(C/B^60) ≤ C/(B/2)^60 := by
      calc
        _ ≤ 2^60 * (C/B^60) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = _ := by field_simp
    have htri := abs_sub_le (gap m m' K K' g) (gap m m' K K' (snap B g)) 0
    simp only [sub_zero] at htri
    linarith [gap_snap h0 hd' hc.le hm hk hg]
  exact (common_order hK hK' h0 hd' hc.le hm hk (snap_cube B g) hgap hv).1

private theorem snap_bad (m : A → Vec (Fin d)) (K : A → Mat (Fin d)) (hK : ∀ a, Sym (K a))
    (hB : 20001 ≤ B) (hd : (Fintype.card (Fin d) : ℝ) ≤ B/2)
    (hk : (Fintype.card A : ℝ) ≤ B) :
    ∃ S : Set (Vec (Fin d)), IsCompact S ∧ S ⊆ cube (Fin d) ∧
      μ.real S ≤ (B^12)⁻¹ * μ.real (cube (Fin d)) ∧
      ∀ g ∈ cube (Fin d), g ∉ S → SameOrder m K (snap B g) B := by
  have hb : 0 < B := by linarith
  choose E hc hsub hμ hok using fun p : A × A =>
    snap_pair μ (m p.1) (m p.2) (K p.1) (K p.2) (hK p.1) (hK p.2) hB hd
  let S := ⋃ p ∈ (univ : Finset (A × A)), E p
  refine ⟨S,?_,?_,?_,?_⟩
  · exact isCompact_biUnion (univ : Finset (A × A)) (fun p _ => hc p)
  · exact Set.iUnion_subset fun p => Set.iUnion_subset fun _ => hsub p
  · calc
      μ.real S ≤ ∑ p, μ.real (E p) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _p : A × A, 4/(B/2)^16 * μ.real (cube (Fin d)) :=
        sum_le_sum (fun p _ => hμ p)
      _ = (Fintype.card A:ℝ)^2 * (4/(B/2)^16) * μ.real (cube (Fin d)) := by
        simp only [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,sq,mul_assoc]
      _ ≤ (B^12)⁻¹ * μ.real (cube (Fin d)) := by
        refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
        calc
          _ = (Fintype.card A:ℝ)^2 * (262144 / B^16) := by field_simp; ring
          _ ≤ B^2 * (B^2/B^16) := by
            have h2 : 262144 ≤ B^2 := by nlinarith
            gcongr
          _ = _ := by field_simp
  · intro g hg h v hv a b
    have hp : g ∉ E (a,b) := fun hx => h (Set.mem_iUnion.mpr ⟨(a,b),
      Set.mem_iUnion.mpr ⟨mem_univ _,hx⟩⟩)
    exact hok (a,b) g hg hp v hv

/-- Uniform random directions rounded to a countable grid still give a
common order for all the nearby queries with probability at least 1−B⁻¹². -/
theorem snap_order (m : A → Vec (Fin d)) (K : A → Mat (Fin d)) (hK : ∀ a, Sym (K a))
    (hB : 20001 ≤ B) (hd : (Fintype.card (Fin d) : ℝ) ≤ B/2)
    (hk : (Fintype.card A : ℝ) ≤ B) :
    ∃ S : Set (Vec (Fin d)), MeasurableSet S ∧ 1 - (B^12)⁻¹ ≤ (uniformCube μ).real S ∧
      ∀ g ∈ S, (∀ i, |snap B g i| ≤ 1) ∧ SameOrder m K (snap B g) B := by
  have := probability_cube μ
  obtain ⟨S,hc,hsub,hv,hok⟩ := snap_bad μ m K hK hB hd hk
  have hco : IsCompact (cube (Fin d)) := isCompact_Icc
  have hn : 0 < μ.real (cube (Fin d)) :=
    ENNReal.toReal_pos (cube_pos μ).ne' hco.measure_lt_top.ne
  have hbad : (uniformCube μ).real S ≤ (B^12)⁻¹ := by
    change ((μ (cube (Fin d)))⁻¹ • μ.restrict (cube (Fin d)) : Measure (Vec (Fin d))).real S ≤ _
    unfold Measure.real
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hc.measurableSet,
      Set.inter_eq_self_of_subset_left hsub, ENNReal.toReal_mul, ENNReal.toReal_inv]
    exact (inv_mul_le_iff₀ hn).mpr (hv.trans_eq (mul_comm _ _))
  refine ⟨(cube (Fin d)) ∩ Sᶜ,hco.measurableSet.inter hc.measurableSet.compl,?_,
    fun g hg => ⟨snap_cube B g,hok g hg.1 hg.2⟩⟩
  have heq : (uniformCube μ).real (cube (Fin d) ∩ Sᶜ) = (uniformCube μ).real Sᶜ := by
    unfold uniformCube Measure.real
    rw [Measure.smul_apply, Measure.smul_apply,
      Measure.restrict_apply (hco.measurableSet.inter hc.measurableSet.compl),
      Measure.restrict_apply hc.measurableSet.compl]
    rw [Set.inter_comm (cube (Fin d)) Sᶜ, Set.inter_assoc, Set.inter_self]
  rw [heq, probReal_compl_eq_one_sub hc.measurableSet]
  linarith

end GMM.Direction
end
#print axioms GMM.Direction.snap_measurable
#print axioms GMM.Direction.snap_countable
#print axioms GMM.Direction.snap_order
end PartSnap

section PartSnapBoost
noncomputable section
namespace GMM.VC
open Finset MeasureTheory GMM.Lift GMM.Direction GMM.Bisection

/-- The majority guarantee for the algorithm which rounds its independent
directions before constructing the finite lists. The same exceptional
set works for every accurate shared batch. -/
theorem snapped_boosted_oracle_list {d k n : ℕ} (ρ : Measure (Point d)) [ρ.IsAddHaarMeasure]
    {μ : Measure (Point d)} {T : Coordinates d} {B w : ℝ}
    {m : Fin k → Point d} {V : Fin k → Mat (Fin d)} {u : Fin k → ℝ}
    {O : (ℕ → ℝ) → Box (Axes k) → Bool}
    (hO : ∀ M, Valid (problem k d B w M) (O M))
    (h : WindowModel μ T B m V u) (hB : 20001 ≤ B) (hk : 1 ≤ k)
    (hd : 1 ≤ d) (hdB : (d:ℝ) ≤ B/2) (hkB : 2000000*(k:ℝ) ≤ B)
    (hw : 0 < w) (hw' : w ≤ 1) :
    ∃ bad : Set (Fin (repetitions w) → Point d), MeasurableSet bad ∧
      (Measure.pi fun _ : Fin (repetitions w) => uniformCube ρ).real bad ≤ w^3/B^15 ∧
      ∀ g ∉ bad, ∃ good : Finset (Fin (repetitions w)), repetitions w < 2*good.card ∧
        ∀ i ∈ good, ∀ z : Fin n → Point d, GMM.VC.Accurate k μ B w z →
        (bisectList k B w (snap B (g i)) (observed T B z) O).card ≤ 10*k*d^2 ∧
        Represents m V u B w (bisectList k B w (snap B (g i)) (observed T B z) O) := by
  have : NeZero d := ⟨by omega⟩
  have _ := probability_cube ρ
  have h₁ : (Fintype.card (Fin k) : ℝ) ≤ B := by
    rw [Fintype.card_fin]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h₂ : (Fintype.card (Fin d) : ℝ) ≤ B/2 := by simpa using hdB
  obtain ⟨S,hS,hp,hg⟩ := snap_order ρ m (moments m V)
    (fun a => KOf_sym _ (h.sym a)) hB h₂ h₁
  obtain ⟨bad,hm,hbad,hgood⟩ := majority (uniformCube ρ) hS (by linarith : 2 ≤ B) hw hp
  refine ⟨bad,hm,hbad,?_⟩
  intro g hgb
  obtain ⟨good,hmajor,hmem⟩ := hgood g hgb
  refine ⟨good,hmajor,?_⟩
  intro i hi z hz
  obtain ⟨hbound,ho⟩ := hg _ (hmem i hi)
  have hd₀ : 1 ≤ Fintype.card (Fin d) := Fintype.card_pos
  have hO' : ∀ M, Valid (problem k (Fintype.card (Fin d)) B w M) (O M) := by simpa using hO
  constructor
  · refine le_trans (b := 10*k*(Fintype.card (Fin d))^2) ?_ (by simp)
    exact listing_card hk (Fintype.card_fin k).le hd₀
  · refine bisect_on_order hO' (by linarith) hk (by linarith) hd₀
      (by norm_num : (2:ℝ) ≤ 2000000) hkB hw hw' h.nonneg h.mass h.damp h.sym h.psd h.cap
      (GMM.Transport.cut_4k hk le_rfl) hbound ho _ ?_
    intro v hv
    apply hz.direction h.projected
    simpa using query_norm (by linarith : 16 ≤ B) hbound (mem_queried hv)

end GMM.VC
end
#print axioms GMM.VC.snapped_boosted_oracle_list
end PartSnapBoost

