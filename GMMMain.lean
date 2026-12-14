module
public import GMM
public import GMMAdaptive

@[expose] public section

section PartCoarse
noncomputable section
namespace GMM.Concrete
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree MeasureTheory
open scoped Classical
variable {d k n : ℕ} {B w : ℝ}

open GMM.Direction
variable (hd : 0 < d) (hk : 0 < k)

theorem stage_measurable (B w : ℝ) (n j : ℕ) :
    RandomData (fun x : Input k d n B w => stage hd hk x.1 x.2 j) := by
  induction j with
  | zero => exact ⟨measurable_fst,fun _ => measurable_const,fun _ _ => Fibers.const _⟩
  | succ j ih =>
    by_cases hj : j < TreeCost.depth B w d k
    · let i : Fin (TreeCost.depth B w d k) := ⟨j,hj⟩
      have hf := frontier_fibers hd k (ih.branches_fibers hd k) j
      have hm : Measurable (fun x : Input k d n B w => x.2 i) :=
        (measurable_pi_apply i).comp measurable_snd
      simp only [stage,dite_eq_left hj]
      refine ⟨ih.common,?_,?_⟩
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
        apply hf.bind (fun F x => snap B ((x.2 i).2 (slot hk F p) r))
        intro F
        have hm' := (snap_measurable B).comp ((measurable_pi_apply r).comp
          ((measurable_pi_apply (slot hk F p)).comp hm.snd))
        exact ⟨(snap_countable B).mono (by rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩),
          fun y => measurableSet_eq_fun hm' measurable_const⟩
      simp only [advance,ite_eq_right hp]
      exact ih.direction p r
    simp only [stage,dite_eq_right hj]
    exact ih

theorem coarse_measurable (B w : ℝ) (n : ℕ) :
    Measurable (fun x : Input k d n B w => (coarse hd hk x).length) ∧
      ∀ i : ℕ, Measurable (fun x : Input k d n B w =>
        ((coarse hd hk x)[i]?).getD (⟨1,0,by simp⟩ : Component d)) := by
  have hr := stage_measurable hd hk B w n (TreeCost.depth B w d k)
  exact execute_measurable hd k (hr.branches_fibers hd k) (hr.emit_meas hd)

variable (t : Target d k)

def Target.inputLaw (n : ℕ) (B w : ℝ) : Measure (Input k d n B w) :=
  (Measure.pi fun _ : Fin n => t.law).prod (t.tapeLaw B w)

instance Target.input_probability (n : ℕ) (B w : ℝ) :
    IsProbabilityMeasure (t.inputLaw n B w) := by unfold Target.inputLaw; infer_instance

def failure (n : ℕ) (B w : ℝ) : Set (Input k d n B w) :=
  {x | ¬TreeEvent.Good t.g t.weight B w (coarse hd hk x)}

theorem failure_measurable (n : ℕ) (B w : ℝ) : MeasurableSet (failure hd hk t n B w) := by
  obtain ⟨hl,hv⟩ := coarse_measurable hd hk B w n
  exact (good_measurable t.g t.weight B w _ hl hv).compl

/-- Single-threshold, observed-sample guarantee. Pilot batches have the
mixture law. The algorithm never receives their latent representations. -/
theorem coarse_bound {ξ : ℝ} (hw : 0 < w) (hu : w ≤ 1)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hB : 2000000*(d:ℝ)*k ≤ B)
    (hn : 10^10*((d:ℝ)^2 + Real.log (1/ξ))*B^(6120*k)/w^2 ≤ (n:ℝ)) :
    (t.inputLaw n B w).real (failure hd hk t n B w) ≤
      ξ + (TreeCost.nodes B w d k : ℝ)*(15*w^3/B^14 + w^3/B^15) := by
  have he := failure_measurable hd hk t n B w
  refine shared_bound t.law (t.tapeLaw B w) hd hk hw hu hξ hξ' hB hn _ he ?_
  intro s hs
  let E := {z : Tape k d B w | (s,z) ∈ failure hd hk t n B w}
  have hm : MeasurableSet E := (measurable_const.prodMk measurable_id) he
  have hp := t.see_law B w
  have heq : (t.tapeLaw B w).real E = (t.latentLaw B w).real (t.see B w ⁻¹' E) :=
    congrArg ENNReal.toReal (hp.measure_preimage hm.nullMeasurableSet).symm
  refine heq.trans_le (conditional_bound t hd hk s hs hB hw hu _ (hp.measurable hm) ?_)
  exact fun _ h h' => h' h

end GMM.Concrete
end
#print axioms GMM.Concrete.stage_measurable
#print axioms GMM.Concrete.coarse_measurable
#print axioms GMM.Concrete.coarse_bound
end PartCoarse

section PartComplete
noncomputable section
namespace GMM.Concrete
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree MeasureTheory
open scoped Classical
variable {d k n : ℕ} {B w : ℝ}

open GMM.Pipeline GMM.Adaptive GMM.Schedule GMM.Dimension GMM.Learner
open GMM.Composition (mix)
open scoped unitInterval

/-- Every scale has an explicit finite product of independent batches. -/
abbrev Experiments (d k b : ℕ) (τ : ℝ) :=
  (j : Fin (scales τ)) → Input k d (batch b τ k j) (precision b (10000*k) j) (threshold τ j)

def Target.experiments (t : Target d k) (b : ℕ) (τ : ℝ) :
    Measure (Experiments d k b τ) :=
  Measure.pi fun j : Fin (scales τ) =>
    t.inputLaw (batch b τ k j) (precision b (10000*k) j) (threshold τ j)

instance Target.experiments_probability (t : Target d k) (b : ℕ) (τ : ℝ) :
    IsProbabilityMeasure (t.experiments b τ) := by unfold Target.experiments; infer_instance

variable (hd : 0 < d) (hk : 0 < k) (b : ℕ) (τ : ℝ)

/-- The estimator itself takes only the dimensions, accuracy parameters,
samples and internal randomness. No target distribution is supplied. -/
def allLists (x : Experiments d k b τ) (j : ℕ) :=
  if hj : j < scales τ then coarse hd hk (x ⟨j,hj⟩) else []

def estimate (n : ℕ) (η : ℝ) :=
  fromLists (n := n) hk b τ η (allLists hd hk b τ)

theorem allLists_measurable (j : ℕ) (hj : j < scales τ) :
    Measurable (fun x => (allLists hd hk b τ x j).length) ∧
    ∀ i : ℕ, Measurable (fun x =>
      ((allLists hd hk b τ x j)[i]?).getD (⟨1,0,by simp⟩ : Component d)) := by
  simp only [allLists,dite_eq_left hj]
  obtain ⟨hl,hv⟩ := coarse_measurable hd hk (precision b (10000*k) j) (threshold τ j)
    (batch b τ k j)
  have hm : Measurable (fun x : Experiments d k b τ => x ⟨j,hj⟩) := measurable_pi_apply _
  exact ⟨hl.comp hm,fun i => (hv i).comp hm⟩

theorem allLists_length (x : Experiments d k b τ) (j : ℕ) (hj : j < scales τ) :
    (allLists hd hk b τ x j).length ≤ k := by
  rw [allLists,dite_eq_left hj]
  exact execute_length hd _ k

variable (t : Target d k)

theorem scale_bound (hb : 2000000*d*k ≤ b) (ht : 0 < τ) (ht' : τ ≤ 1)
    (j : ℕ) (hj : j < scales τ) :
    let v := precision b (10000*k) j
    let u := threshold τ j
    10^10 * ((d:ℝ)^2 + Real.log (400 * (2:ℝ)^j)) * v^(6120*k) / u^2 ≤ (batch b τ k j : ℝ) →
    (t.experiments b τ).real {x | ¬TreeEvent.Good t.g t.weight v u (allLists hd hk b τ x j)} ≤
      rate j / 400 + (TreeCost.nodes v u d k : ℝ) * (15*u^3 / v^14 + u^3 / v^15) := by
  obtain ⟨hw,hu,hB,hξ,hξ',hr⟩ := scheduled_parameters hd hk hb ht ht' j hj
  intro v u hn
  have hp := measurePreserving_eval (fun i : Fin (scales τ) =>
    t.inputLaw (batch b τ k i) (precision b (10000*k) i) (threshold τ i)) ⟨j,hj⟩
  have hm := failure_measurable hd hk t (batch b τ k j) v u
  have he : (t.experiments b τ).real {x | ¬TreeEvent.Good t.g t.weight v u
      (allLists hd hk b τ x j)} =
      (t.inputLaw (batch b τ k j) v u).real (failure hd hk t (batch b τ k j) v u) := by
    simp only [allLists,dite_eq_left hj]
    exact congrArg ENNReal.toReal (hp.measure_preimage hm.nullMeasurableSet)
  refine he.trans_le (coarse_bound hd hk t hw hu hξ hξ' hB ?_)
  rw [hr]
  exact hn

/-- Statistical guarantee for the explicit product experiment. The proof
uses the weighted infinite Hermite series in the PSD approximation step.
No first-stage correctness or measurability hypothesis is required. -/
theorem density_estimation {ε η : ℝ} (hb : 2000000*d*k ≤ b) (hb₀ : (10:ℝ)^12 ≤ b)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hη : η = ε/(12*coordinates d k)) (hτ : τ = η/(2*k))
    (hn : n = FitCost.samples (10^11) (radius d k) η (coordinates d k)) :
    let q := estimate hd hk b τ n η
    Measurable (Function.uncurry q) ∧
    (∀ p, Density volume (q p)) ∧
    (9/10 ≤ ((t.experiments b τ).prod (fitLaw n t.g t.weight)).real {p |
      tv volume (mix t.weight (fun i => (t.g i).density)) (q p) ≤ ε}) ∧
    ∀ x : Experiments d k b τ,
      (run k τ (precision b (10000*k)) (allLists hd hk b τ x)).length ≤ k ∧
      (∑ j ∈ range (scales τ), ((batch b τ k j : ℝ) + pilotBudget d k b τ j)) + 2 * (n:ℝ) ≤
        (b:ℝ)^(k*487010) * (1/ε)^2 := by
  have hb' : 20001*d*k ≤ b :=
    (Nat.mul_le_mul_right k (Nat.mul_le_mul_right d (by decide : 20001 ≤ 2000000))).trans hb
  obtain ⟨ht,ht'⟩ := scheduled_threshold hd hk he he' hη hτ
  exact from_good (t.experiments b τ) t.g t.weight (allLists hd hk b τ)
    hd hk hb' he he' hη hτ t.hw t.total hb₀ hn
    (fun j hj => (allLists_measurable hd hk b τ j hj).1)
    (fun j hj => (allLists_measurable hd hk b τ j hj).2)
    (allLists_length hd hk b τ)
    (scale_bound hd hk b τ t hb ht ht')

end GMM.Concrete
end
#print axioms GMM.Concrete.allLists_measurable
#print axioms GMM.Concrete.scale_bound
#print axioms GMM.Concrete.density_estimation
end PartComplete

section PartMainTheorem
noncomputable section
namespace GMM.Concrete
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree MeasureTheory
open scoped Classical
variable {d k n : ℕ} {B w : ℝ}

open GMM.Pipeline GMM.Adaptive GMM.Schedule GMM.Dimension GMM.Learner
open GMM.Composition (mix)
open scoped unitInterval

def ofParameters (m : Fin k → V d) (Q : Fin k → Fit.Mat d) (hq : ∀ i, (Q i).PosDef)
    (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1) : Target d k :=
  ⟨m,fun i => Pilot.factorOf (Q i),fun i => Pilot.factorOf_det (hq i),a,ha,hsum⟩

def base (d k : ℕ) := 10^12 * (d*k)
def tolerance (d k : ℕ) (ε : ℝ) := ε/(12*coordinates d k)
def cutoff (d k : ℕ) (ε : ℝ) := tolerance d k ε/(2*k)
def fitCount (d k : ℕ) (ε : ℝ) :=
  FitCost.samples (10^11) (radius d k) (tolerance d k ε) (coordinates d k)

def learner (hd : 0 < d) (hk : 0 < k) (ε : ℝ) :=
  estimate hd hk (base d k) (cutoff d k ε) (fitCount d k ε) (tolerance d k ε)

def sampleBudget (d k : ℕ) (ε : ℝ) : ℝ :=
  let b := base d k
  let τ := cutoff d k ε
  (∑ j ∈ range (scales τ), ((batch b τ k j : ℝ) + pilotBudget d k b τ j)) +
    2 * (fitCount d k ε : ℝ)

/-- The full statistical statement for arbitrary nonsingular Gaussian
mixtures in dimension d. The same learner is used for every choice of
means, covariances and weights. Its probability law uses independent
target observations, uniform cube draws and a uniform fitting seed. -/
theorem gaussian_mixtures (hd : 0 < d) (hk : 0 < k) {ε : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1)
    (m : Fin k → V d) (Q : Fin k → Fit.Mat d) (hq : ∀ i, (Q i).PosDef)
    (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1) :
    let t := ofParameters m Q hq a ha hsum
    let g := fun i => Component.ofCovariance (m i) (Q i) (hq i)
    let μ := (t.experiments (base d k) (cutoff d k ε)).prod (fitLaw (fitCount d k ε) g a)
    let q := learner hd hk ε
    Measurable (Function.uncurry q) ∧
    (∀ x, Density volume (q x)) ∧
    9/10 ≤ μ.real {x | tv volume (mix a (fun i => (g i).density)) (q x) ≤ ε} ∧
    sampleBudget d k ε ≤ ((base d k:ℕ):ℝ)^(k*487010) * (1/ε)^2 := by
  intro t g μ q
  have hb : 2000000*d*k ≤ base d k := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide : 2000000 ≤ 10^12)
  have hc : (10:ℝ)^12 ≤ base d k := by
    have h : 1 ≤ d*k := Nat.mul_pos hd hk
    have h' : 10^12 ≤ base d k := Nat.le_mul_of_pos_right _ h
    exact_mod_cast h'
  obtain ⟨hm,hp,hs,hn⟩ := density_estimation (n := fitCount d k ε)
    hd hk (base d k) (cutoff d k ε) t hb hc he he' (η := tolerance d k ε) rfl rfl rfl
  let _ := t.experiments_probability (base d k) (cutoff d k ε)
  obtain ⟨x⟩ := (inferInstance : Nonempty (Experiments d k (base d k) (cutoff d k ε)))
  exact ⟨hm,hp,hs,(hn x).2⟩

end GMM.Concrete
end
#print axioms GMM.Concrete.gaussian_mixtures
end PartMainTheorem

section PartBudget
noncomputable section
namespace GMM.Concrete
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree MeasureTheory
open scoped Classical
variable {d k n : ℕ} {B w : ℝ}

open GMM.Pipeline GMM.Adaptive GMM.Schedule GMM.Dimension GMM.Learner

/-- A separate implication about work. Its inputs are the three
implementation bounds for node processing, pruning and final fitting.
The sample and accuracy theorem does not require any of those bounds. -/
theorem charged_time {s D b : ℕ} {ε η τ : ℝ} (hd : 0 < d) (hk : 0 < k)
    (x : Experiments d k b τ) (op : ℕ → ℝ) (pairs fitWork : ℝ)
    (hb : 2000000*d*k ≤ b) (hb₀ : (10:ℝ)^12 ≤ b) (hD : D+3 ≤ b)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hη : η = ε/(12*coordinates d k)) (hτ : τ = η/(2*k))
    (hcalls : ∀ j < scales τ,
      let t := precision b (10000*k) j
      let u := threshold τ j
      op j ≤ (TreeCost.nodes t u d k : ℝ) * TreeCost.nodeWork b t u k (batch b τ k j) s D)
    (hpr : pairs ≤ (b:ℝ)^((s+400000)*k) *
      ((pool τ (precision b (10000*k)) (allLists hd hk b τ x)).length : ℝ)^2)
    (ht₂ : fitWork ≤ FitCost.work ((b:ℝ)^k) (10^11) (radius d k) η (coordinates d k) s) :
    ((∑ j ∈ range (scales τ), op j) + pairs) + fitWork ≤
      (b:ℝ)^(k*(s+400000+(D+2)+7003+120010)) * (1/ε)^2 * Real.log (2/ε) := by
  obtain ⟨ht,_⟩ := scheduled_threshold hd hk he he' hη hτ
  have hdk : (d:ℝ)*k ≤ b := by
    have h := hb
    rw [Nat.mul_assoc] at h
    exact_mod_cast (show d*k ≤ b by omega)
  have hl : 0 < 10000*(k:ℝ) := by positivity
  have hb' : 20001*d*k ≤ b :=
    (Nat.mul_le_mul_right k (Nat.mul_le_mul_right d (by decide : 20001 ≤ 2000000))).trans hb
  have hs (j : ℕ) (hj : j < scales τ) :=
    TreeCost.at_scale (p := pilotBudget d k b τ j) (C := 10^10)
      (q := s+400000) (A := b) (by linarith) ht hl hj hd hk hdk (by omega) (by norm_num)
      (by simp only [pilotBudget,Nat.cast_mul]; exact le_rfl) (hcalls j hj)
  obtain ⟨hR,hRr,_⟩ := radii d hk
  exact (cost_from_calls (allLists hd hk b τ x) (pilotBudget d k b τ) op
    hd hk hb' hD he he' (C := 10^10) (by norm_num) (by linarith) hη hτ
    (allLists_length hd hk b τ x) (fun j hj => (hs j hj).1) (fun j hj => (hs j hj).2)
    hpr le_rfl hR hRr (by norm_num) (by linarith) ht₂).2

end GMM.Concrete
end
#print axioms GMM.Concrete.charged_time
end PartBudget

