module
public import GMM
public import GMMFullTree
public import GMMSymbols

@[expose] public section

section PartFullCausal
noncomputable section
namespace GMM.Full
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree MeasureTheory
open GMM.Concrete (Param Target Chart)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d k n : ℕ} {B w : ℝ}

open GMM.Concrete (Tape Observations)
variable (hd : 0 < d) (hk : 0 < k)

theorem past_front {Z W : Data d n B w} {j : ℕ} (h : Agrees Z W j) :
    front hd Z k j = front hd W k j := by
  ext p
  rw [level,level]
  exact and_congr_left fun hp => h.reachable hd k hp.le

theorem advance_past (Z : Data d n B w) (i : Fin (TreeCost.depth B w d k))
    (u : Fin k → Observations d B w) :
    Agrees Z (advance hd hk Z i u) i.val := by
  refine ⟨rfl,fun p hp => ?_⟩
  simp [advance,hp.ne]
  funext r
  simp [Data.directions,hp.ne]

/-- A stage can consult its tape only at indices fixed before that stage.
This holds even if all remaining cube draws have been changed. -/
theorem stage_past (s : Fin n → V d) {z z' : Tape k d B w} (j : ℕ)
    (he : ∀ i : Fin (TreeCost.depth B w d k), i.val < j → z' i = z i) :
    Agrees (stage hd hk s z j) (stage hd hk s z' j) j := by
  induction j with
  | zero => exact ⟨rfl,fun _ hp => (Nat.not_lt_zero _ hp).elim⟩
  | succ j ih =>
    have ha := ih (fun i hi => he i (by omega))
    simp only [stage]
    split
    next hj =>
      let i : Fin (TreeCost.depth B w d k) := ⟨j,hj⟩
      have hzz := he i (Nat.lt_succ_self j)
      have hf := past_front (k := k) hd ha
      refine ⟨ha.1,fun p hp => ?_⟩
      by_cases hl : p.length = j
      · let a := slot hk (front hd (stage hd hk s z j) k j) p
        have hread (r : Fin (VC.repetitions w)) :
            (stage hd hk s z j).G (point i a r) =
            (stage hd hk s z' j).G (point i a r) := by
          rw [stage_bases,stage_bases,bases_point,bases_point,hzz]
        simp only [advance,hl,ite_true,←hf]
        refine ⟨?_,trivial,?_⟩
        · exact congrArg (fun u => u.1 a) hzz.symm
        funext r
        simp only [Data.directions,hl,ite_true]
        exact hread r
      have hh := ha.2 p (by omega)
      simp only [advance,ite_eq_right hl]
      refine ⟨hh.1,hh.2.1,?_⟩
      funext r
      simp only [Data.directions,ite_eq_right hl]
      exact congrFun hh.2.2 r
    next hj =>
      refine ⟨ha.1,fun p hp => ?_⟩
      by_cases hlt : p.length < j
      · exact ha.2 p hlt
      have hzz : z' = z := funext fun i => he i (by omega)
      subst z'
      exact ⟨rfl,rfl,rfl⟩

end GMM.Full
end
#print axioms GMM.Full.past_front
#print axioms GMM.Full.stage_past
end PartFullCausal

section PartFullRun
noncomputable section
namespace GMM.Full
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree MeasureTheory
open GMM.Concrete (Param Target Chart)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d k n : ℕ} {B w : ℝ}

open GMM.Concrete (LatentTape PilotDraw DirDraw PilotHit DirHit chart adaptive_pi)
variable (t : Target d k) (hd : 0 < d) (hk : 0 < k)

def prefixOK (s : Fin n → V d) (j : ℕ) (z : LatentTape k d B w) :=
  Success t hd (stage hd hk s (t.see B w z) j) j

theorem next_level (s : Fin n → V d) (i : Fin (TreeCost.depth B w d k))
    (z : LatentTape k d B w) (h : prefixOK t hd hk s i.val z)
    (u : Fin k → PilotDraw k d B w) (g : Fin k → DirDraw d w)
    (hg : let Z := stage hd hk s (t.see B w z) i.val
          let F := front hd Z k i.val
          ∀ p ∈ F,
            let a := slot hk F p
            let y := Pilot.observation (u a).1 (u a).2 t.m t.L
            PilotHit t B w (region hd Z p) y ∧
            DirHit t B w (chart hd (region hd Z p) y) s (fun r => g a r))
    (z' : LatentTape k d B w) (he : ∀ j, j < i → z' j = z j) (hi : z' i = (u,g)) :
    prefixOK t hd hk s (i.val+1) z' := by
  let Z := stage hd hk s (t.see B w z) i.val
  let W := stage hd hk s (t.see B w z') i.val
  have hpre : Agrees Z W i.val := by
    apply stage_past
    intro j hj
    simp only [Target.see,he j hj]
  have hs : W.shared = s := stage_shared _ _ _ _ _
  let v := (t.see B w z' i).1
  let U := advance hd hk W i v
  have hu : Agrees W U i.val := advance_past hd hk W i v
  have hf := past_front (k := k) hd hpre
  have hw : Success t hd W i.val := hpre.success hd t h
  have step : stage hd hk s (t.see B w z') (i.val+1) = U := by
    rw [stage,dite_eq_left i.isLt]
  unfold prefixOK
  rw [step]
  intro p hr hn hp
  by_cases ht : p.length < i.val
  · exact hu.success hd t hw _ hr hn ht
  have hl : p.length = i.val := by omega
  have hrw := (hu.reachable hd k hl.le).mpr hr
  have hrz := (hpre.reachable hd k hl.le).mpr hrw
  have hm := (level hd Z k i.val p).mpr ⟨hrz,hl⟩
  have heq : region hd Z p = region hd U p :=
    (hpre.region hd k hl.le hrz).trans (hu.region hd k hl.le hrw)
  let a := slot hk (front hd Z k i.val) p
  have hpil : U.pilots p = Pilot.observation (u a).1 (u a).2 t.m t.L := by
    simp only [U,advance,hl,ite_true,←hf,v,Target.see,hi]
    rfl
  have hdir : U.directions p = g a := by
    funext r
    have hb : W.G = bases (t.see B w z') := stage_bases _ _ _ _ _
    simp only [U,Data.directions,advance,hl,ite_true,←hf,hb,bases_point,Target.see,hi]
    rfl
  unfold Hits current
  rw [←heq,hpil,hdir,←hu.1,hs]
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
  let F := front hd Z k i.val
  have hF : F.card ≤ k := prefix_width hd Z t (by linarith) (by linarith) hk hkb i.isLt.le hz
  obtain ⟨A,hA,hpilot⟩ := slots_bound t F hF (slot hk F)
    (region hd Z) (fun p => (region_closed_convex hd Z p).1) s hs hB' hk hd hdb hb hw hu
  refine ⟨A,hA,fun u hu' => ?_⟩
  obtain ⟨D,hD,hdir⟩ := hpilot u hu'
  exact ⟨D,hD,fun g hg => next_level t hd hk s i z hz u g (hdir g hg)⟩


end GMM.Full
end
#print axioms GMM.Full.next_level
#print axioms GMM.Full.conditional_bound
end PartFullRun

section PartSingleScale
noncomputable section
namespace GMM.Full
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree MeasureTheory
open GMM.Concrete (Param Target Chart)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d k n : ℕ} {B w : ℝ}

open GMM.Concrete (good_measurable shared_bound Tape)
variable (hd : 0 < d) (hk : 0 < k) (t : Target d k)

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


end GMM.Full
end
#print axioms GMM.Full.coarse_bound
end PartSingleScale

section PartFullMulti
noncomputable section
namespace GMM.Full
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree MeasureTheory
open GMM.Concrete (Param Target Chart)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d k n : ℕ} {B w : ℝ}

open GMM.Concrete (Experiments scheduled_parameters scheduled_threshold base cutoff tolerance fitCount sampleBudget ofParameters)
open GMM.Pipeline GMM.Adaptive GMM.Schedule GMM.Dimension GMM.Learner
open GMM.Composition (mix)
open scoped unitInterval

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


end GMM.Full
end
#print axioms GMM.Full.allLists_measurable
#print axioms GMM.Full.scale_bound
#print axioms GMM.Full.density_estimation
end PartFullMulti

section PartFullMain
noncomputable section
namespace GMM.Full
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree MeasureTheory
open GMM.Concrete (Param Target Chart)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d k n : ℕ} {B w : ℝ}

open GMM.Concrete (Experiments scheduled_parameters scheduled_threshold base cutoff tolerance fitCount sampleBudget ofParameters)
open GMM.Pipeline GMM.Adaptive GMM.Schedule GMM.Dimension GMM.Learner
open GMM.Composition (mix)
open scoped unitInterval

def learner (hd : 0 < d) (hk : 0 < k) (ε : ℝ) :=
  estimate hd hk (base d k) (cutoff d k ε) (fitCount d k ε) (tolerance d k ε)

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


end GMM.Full
end
#print axioms GMM.Full.gaussian_mixtures
#print axioms GMM.Full.charged_time
end PartFullMain

