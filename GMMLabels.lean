module
public import GMM
public import GMMMain

@[expose] public section

section PartLabels
noncomputable section
namespace GMM.Full
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree MeasureTheory
open GMM.Concrete (Param Target Chart)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d k n : ℕ} {B w : ℝ}

/-- A reconstruction label contains the discrete direction index, first
differences and second differences. Its continuous base point is stored
separately. The right summand permits comparison to arbitrary parameters. -/
abbrev Label (d : ℕ) := (ℕ × V d × Lift.Mat (Fin d)) ⊕ Param d
abbrev Cluster (d : ℕ) := Finset (Label d)
abbrev Path (d : ℕ) := List (Cluster d)
abbrev Bases (d : ℕ) := ℕ → V d

def entry (g a : V d) (K : Lift.Mat (Fin d)) : Unwindow.Raw d :=
  let m := fun j => a j - Lift.row K g j
  (m,Lift.cov K m)

def value (B : ℝ) (G : Bases d) : Label d → Param d
  | .inl (i,a,K) => Concrete.decode (Unwindow.restore B (entry (G i) a K))
  | .inr x => x

@[instance_reducible] def metric (B : ℝ) (G : Bases d) : PseudoMetricSpace (Label d) :=
  PseudoMetricSpace.induced (value B G) inferInstance

def pick (a : Cluster d) : Label d :=
  if h : a.Nonempty then Classical.choose h else .inr ⟨0,0⟩

theorem pick_mem {a : Cluster d} (h : a.Nonempty) : pick a ∈ a := by
  rw [pick,dite_eq_left h]
  exact Classical.choose_spec h

structure Data (d n : ℕ) (B w : ℝ) where
  shared : Fin n → V d
  pilots : Path d → Fin (TreeCost.pilots B w) → V d
  G : Bases d
  index : Path d → Fin (VC.repetitions w) → ℕ

def Data.directions (Z : Data d n B w) (p : Path d) (r : Fin (VC.repetitions w)) :=
  Z.G (Z.index p r)

def selected (Z : Data d n B w) (a : Cluster d) := value B Z.G (pick a)

def terminal (Z : Data d n B w) (p : Path d) : Prop :=
  match p.reverse with
  | [] => False
  | a :: _ => Concrete.Stop B (selected Z a)

@[simp] theorem terminal_snoc (Z : Data d n B w) (p : Path d) (a : Cluster d) :
    terminal Z (p ++ [a]) ↔ Concrete.Stop B (selected Z a) := by simp [terminal]

def slot (hk : 0 < k) (F : Finset (Path d)) (p : Path d) : Fin k :=
  if h : p ∈ F ∧ F.card ≤ k then Fin.castLE h.2 (F.equivFin ⟨p,h.1⟩) else ⟨0,hk⟩

theorem distinct_slots (hk : 0 < k) (F : Finset (Path d)) (hF : F.card ≤ k) :
    Set.InjOn (slot hk F) (↑F : Set (Path d)) := by
  intro p hp q hq he
  rw [slot,dite_eq_left ⟨hp,hF⟩,slot,dite_eq_left ⟨hq,hF⟩] at he
  have h : F.equivFin ⟨p,hp⟩ = F.equivFin ⟨q,hq⟩ :=
    Fin.ext (congrArg (fun (x : Fin k) => x.val) he)
  exact congrArg Subtype.val (F.equivFin.injective h)

end GMM.Full
end
#print axioms GMM.Full.distinct_slots
end PartLabels

