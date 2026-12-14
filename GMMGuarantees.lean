module
public import GMM
public import GMMFull

@[expose] public section

section PartCorollaries
noncomputable section
namespace GMM.Full
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree MeasureTheory
open GMM.Concrete (Param Target Chart)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d k n : ℕ} {B w : ℝ}

open GMM.Adaptive GMM.Schedule
variable (t : Target d k) (hd : 0 < d) (hk : 0 < k)

/-- The one-threshold theorem with the constants of the statistical proof.
The size bound holds on every input, including failure and overflow. -/
theorem one_threshold {ξ : ℝ} (hw : 0 < w) (hu : w ≤ 1)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hB : 2000000*(d:ℝ)*k ≤ B)
    (hn : 10^10*((d:ℝ)^2 + Real.log (1/ξ))*B^(6120*k)/w^2 ≤ (n:ℝ)) :
    (∀ x : Input k d n B w, (coarse hd hk x).length ≤ k) ∧
    (TreeCost.nodes B w d k : ℝ) * TreeCost.pilots B w ≤
      267 * B^14 / w * (1 + Real.log (B/w))^2 ∧
    (t.inputLaw n B w).real (failure hd hk t n B w) ≤ ξ + 1424*w^2/B^7 := by
  have hdk : (d:ℝ)*k ≤ B := by
    have h : 0 ≤ (d:ℝ)*k := by positivity
    linarith
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hb : 1 ≤ B := (one_le_mul_of_one_le_of_one_le hd' hk').trans hdk
  refine ⟨fun _ => execute_length hd _ k, TreeCost.total_pilots hb hw hu hd hk hdk,?_⟩
  exact (coarse_bound hd hk t hw hu hξ hξ' hB hn).trans (add_le_add le_rfl
    (by simpa only [show (89:ℝ)*(15+1) = 1424 by norm_num] using
      TreeCost.failure hb hw hu hd hk hdk (by norm_num : (0:ℝ) ≤ 15)))

abbrev Trials (d k : ℕ) (τ B L : ℝ) :=
  (j : Fin (scales τ)) → Input k d (batch B τ k j) (precision B L j) (threshold τ j)

def distribution (τ B L : ℝ) : Measure (Trials d k τ B L) :=
  Measure.pi fun j : Fin (scales τ) =>
    t.inputLaw (batch B τ k j) (precision B L j) (threshold τ j)

instance distribution_prob (τ B L : ℝ) : IsProbabilityMeasure (distribution t τ B L) := by
  unfold distribution
  infer_instance

def lists (τ B L : ℝ) (x : Trials d k τ B L) (j : ℕ) :=
  if hj : j < scales τ then coarse hd hk (x ⟨j,hj⟩) else []

def pilotDraws (d k : ℕ) (τ B L : ℝ) (j : ℕ) :=
  TreeCost.nodes (precision B L j) (threshold τ j) d k *
    TreeCost.pilots (precision B L j) (threshold τ j)

/-- The weight-adaptive reference guarantee with arbitrary degree parameter
L and real base precision B. There are no list or node oracle hypotheses. -/
theorem adaptive_references {τ L : ℝ} (ht : 0 < τ) (hkt : (k:ℝ)*τ ≤ 1)
    (hL : 10000*(k:ℝ) ≤ L) (hb : 2000000*(d:ℝ)*k ≤ B) (hb₀ : 10^12 ≤ B) :
    let refs := fun x => run k τ (precision B L) (lists hd hk τ B L x)
    (∀ x, (refs x).length ≤ k) ∧
    (∑ j ∈ range (scales τ), ((batch B τ k j : ℝ) + pilotDraws d k τ B L j)) ≤ B^(7001*k) / τ^2 ∧
    ∃ E : Set (Trials d k τ B L), MeasurableSet E ∧ 97/100 ≤ (distribution t τ B L).real E ∧
      ∀ x ∈ E, AdaptiveOK t.g t.weight τ B L (refs x) := by
  have hB : 404 ≤ B := by linarith
  have hdk : (d:ℝ)*k ≤ B := by
    have h : 0 ≤ (d:ℝ)*k := by positivity
    linarith
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hdB : (d:ℝ) ≤ B := (le_mul_of_one_le_right (by positivity) hk').trans hdk
  have hlo (j) : B ≤ precision B L j :=
    (target_ge (by linarith : 0 < B) (by linarith : 0 < L) j).trans
      (target_dyadic (by linarith : 1 ≤ B) (by linarith : 0 < L) j).1
  let μ := distribution t τ B L
  have hs (j) (hj : j < scales τ) (hn :
      10^10 * ((d:ℝ)^2 + Real.log (400*(2:ℝ)^j)) * precision B L j^(6120*k) /
        (threshold τ j)^2 ≤ (batch B τ k j : ℝ)) :
      μ.real {x | ¬SingleOK t.g t.weight τ B L j (lists hd hk τ B L x j)} ≤
        rate j / 400 + 10^10 * (threshold τ j)^2 / (precision B L j)^7 := by
    have he := measurePreserving_eval (fun i : Fin (scales τ) =>
      t.inputLaw (batch B τ k i) (precision B L i) (threshold τ i)) ⟨j,hj⟩
    have hm := failure_measurable hd hk t (batch B τ k j) (precision B L j) (threshold τ j)
    have heq : μ.real {x | ¬SingleOK t.g t.weight τ B L j (lists hd hk τ B L x j)} =
        (t.inputLaw (batch B τ k j) (precision B L j) (threshold τ j)).real
          (failure hd hk t (batch B τ k j) (precision B L j) (threshold τ j)) := by
      simp only [lists,dite_eq_left hj]
      exact congrArg ENNReal.toReal (he.measure_preimage hm.nullMeasurableSet)
    have hw : 0 < threshold τ j := by unfold threshold; positivity
    have hr : 0 < rate j/400 := by unfold rate; positivity
    have hu : rate j/400 ≤ 1 := by
      have h : rate j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hh : 1/(rate j/400) = 400*(2:ℝ)^j := by rw [rate_eq]; field_simp
    rw [←hh] at hn
    have hv : 0 < precision B L j := lt_of_lt_of_le (by linarith : 0 < B) (hlo j)
    exact heq.trans_le ((one_threshold t hd hk hw ((mem_scales ht).mp hj)
      hr hu (hb.trans (hlo j)) hn).2.2.trans (by gcongr; norm_num))
  have hp (_ : Trials d k τ B L) (j : ℕ) (hj : j < scales τ) :
      (pilotDraws d k τ B L j : ℝ) ≤ 10^10 * precision B L j^14 /
      threshold τ j * (1 + Real.log (precision B L j / threshold τ j))^2 := by
    have hw : 0 < threshold τ j := by unfold threshold; positivity
    simp only [pilotDraws,Nat.cast_mul]
    exact (TreeCost.total_pilots ((show 1 ≤ B by linarith).trans (hlo j))
      hw ((mem_scales ht).mp hj) hd hk (hdk.trans (hlo j))).trans
        (by gcongr; norm_num)
  obtain ⟨h₁,h₂,h₃⟩ := Adaptive.reduction μ t.g t.weight τ B L (10^10) d
    (lists hd hk τ B L) (fun _ => pilotDraws d k τ B L)
    t.hw t.total ht hkt hk hL hB (by norm_num) (by linarith) (by positivity) hdB hs hp
  exact ⟨h₁,h₂ (Classical.choice inferInstance),h₃⟩

end GMM.Full
end
#print axioms GMM.Full.one_threshold
#print axioms GMM.Full.adaptive_references
end PartCorollaries

section PartDrawCount
noncomputable section
namespace GMM.Full
open Matrix Finset GMM.Fit GMM.Adaptive GMM.Schedule GMM.Learner MeasureTheory
open GMM.Concrete (Experiments DirDraw base cutoff fitCount sampleBudget)
open scoped unitInterval
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-- The common observations of one scale and all its allocated pilot
observations, indexed by slot, tree level and position in the pilot batch. -/
abbrev ScaleDraw (d k b : ℕ) (τ : ℝ) (j : ℕ) :=
  let t := precision b (10000*k) j
  let w := threshold τ j
  Fin (batch b τ k j) ⊕
    ((Fin k × Fin (TreeCost.depth t w d k)) × Fin (TreeCost.pilots t w))

/-- All the target sample positions, including the final fitting batch. -/
abbrev AllocatedDraw (d k b : ℕ) (τ : ℝ) (n : ℕ) :=
  (Σ j : Fin (scales τ), ScaleDraw d k b τ j) ⊕ Fin n

abbrev DrawIndex (d k : ℕ) (ε : ℝ) :=
  AllocatedDraw d k (base d k) (cutoff d k ε) (fitCount d k ε)

/-- Direction arrays and the single independent fitting seed. -/
abbrev AuxiliaryRandomness (d k b : ℕ) (τ : ℝ) :=
  ((j : Fin (scales τ)) →
    Fin (TreeCost.depth (precision b (10000*k) j) (threshold τ j) d k) →
      Fin k → DirDraw d (threshold τ j)) × unitInterval

abbrev DrawInput (d k b : ℕ) (τ : ℝ) (n : ℕ) :=
  Experiments d k b τ × unitInterval × (Fin n → V d)

variable {d k b n : ℕ} {τ ε : ℝ}

def targetDraws (x : DrawInput d k b τ n) : AllocatedDraw d k b τ n → V d
  | .inl ⟨j,.inl i⟩ => (x.1 j).1 i
  | .inl ⟨j,.inr ((a,l),r)⟩ => ((x.1 j).2 l).1 a r
  | .inr i => x.2.2 i

def internalDraws (x : DrawInput d k b τ n) : AuxiliaryRandomness d k b τ :=
  (fun j l => ((x.1 j).2 l).2, x.2.1)

def makeInput (z : AllocatedDraw d k b τ n → V d) (r : AuxiliaryRandomness d k b τ) :
    DrawInput d k b τ n :=
  (fun j => (fun i => z (.inl ⟨j,.inl i⟩),
    fun l => (fun a i => z (.inl ⟨j,.inr ((a,l),i)⟩), r.1 j l)), r.2, fun i => z (.inr i))

/-- An explicit reindexing of the learner's actual input. Every target
observation occurs exactly once, independently of which nodes are visited. -/
def drawEquiv (d k b : ℕ) (τ : ℝ) (n : ℕ) :
    DrawInput d k b τ n ≃ᵐ ((AllocatedDraw d k b τ n → V d) × AuxiliaryRandomness d k b τ) where
  toFun x := (targetDraws x,internalDraws x)
  invFun p := makeInput p.1 p.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨z,r⟩
    apply Prod.ext
    · funext i
      rcases i with ⟨j,i|⟨⟨a,l⟩,i⟩⟩|i <;> rfl
    · rfl
  measurable_toFun := by
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro i
      rcases i with ⟨j,i|⟨⟨a,l⟩,i⟩⟩|i
      · exact measurable_fst.eval.fst.eval
      · change Measurable (fun x : DrawInput d k b τ n => ((x.1 j).2 l).1 a i)
        exact measurable_fst.eval.snd.eval.fst.eval.eval
      · exact measurable_snd.snd.eval
    · unfold internalDraws
      exact (Measurable.of_eval fun j => Measurable.of_eval fun l =>
        measurable_fst.eval.snd.eval.snd).prodMk measurable_snd.fst
  measurable_invFun := by
    unfold makeInput
    exact (Measurable.of_eval fun j => (Measurable.of_eval fun i => measurable_fst.eval).prodMk
      (Measurable.of_eval fun l => (Measurable.of_eval fun a =>
        Measurable.of_eval fun i => measurable_fst.eval).prodMk measurable_snd.fst.eval.eval)).prodMk
          (measurable_snd.snd.prodMk (Measurable.of_eval fun i => measurable_fst.eval))

#print axioms drawEquiv

theorem scaleDraw_card (d k b : ℕ) (τ : ℝ) (j : ℕ) :
    Fintype.card (ScaleDraw d k b τ j) = batch b τ k j + pilotBudget d k b τ j := by
  simp only [ScaleDraw,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,pilotBudget,TreeCost.nodes]

theorem allocated_card (d k b : ℕ) (τ : ℝ) (n : ℕ) :
    Fintype.card (AllocatedDraw d k b τ n) =
      (∑ j ∈ range (scales τ), (batch b τ k j + pilotBudget d k b τ j)) + n := by
  unfold AllocatedDraw
  rw [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
  simp_rw [scaleDraw_card]
  rw [Fin.sum_univ_eq_sum_range (fun j => batch b τ k j + pilotBudget d k b τ j)]

/-- The numerical budget includes one more fitting array. It is generated
internally from the seed and requires no additional target observations. -/
theorem sample_count_exact (d k : ℕ) (ε : ℝ) :
    (Fintype.card (DrawIndex d k ε) : ℝ) + fitCount d k ε = sampleBudget d k ε := by
  unfold DrawIndex sampleBudget
  rw [allocated_card]
  push_cast
  ring

theorem sample_count_le_budget (d k : ℕ) (ε : ℝ) :
    (Fintype.card (DrawIndex d k ε) : ℝ) ≤ sampleBudget d k ε := by
  rw [← sample_count_exact]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

#print axioms sample_count_exact

/-- The draw count depends only on the dimensions and requested accuracy.
To extract the target-independent bound from the statistical theorem,
instantiate it at a single standard Gaussian padded to k components. -/
theorem sample_count (hd : 0 < d) (hk : 0 < k) (he : 0 < ε) (he' : ε ≤ 1) :
    (Fintype.card (DrawIndex d k ε) : ℝ) ≤ (base d k:ℝ)^(k*487010) * (1/ε)^2 := by
  let a : Fin k → ℝ := Pi.single ⟨0,hk⟩ 1
  have ha (i : Fin k) : 0 ≤ a i := by
    simp only [a,Pi.single_apply]
    split <;> norm_num
  have hs : ∑ i, a i = 1 := by simp [a,Pi.single_apply]
  exact (sample_count_le_budget d k ε).trans
    (gaussian_mixtures hd hk he he' (fun _ => 0) (fun _ => 1)
      (fun _ => Matrix.PosDef.one) a ha hs).2.2.2

#print axioms sample_count

end GMM.Full
end
end PartDrawCount

