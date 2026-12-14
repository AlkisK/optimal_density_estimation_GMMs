module
public import GMM
public import GMMExtras
public import GMMNode

@[expose] public section

section PartParamDist
noncomputable section
namespace GMM.Concrete
open Matrix Finset GMM.Fit GMM.Lift

/-- Component parameters in local coordinates. No nonsingularity is
required, since these also represent intermediate empirical estimates. -/
structure Param (d : ℕ) where
  mean : Fit.V d
  cov : Fit.Mat d

variable {d : ℕ}

def aff (A : Fit.Mat d) (b : Fit.V d) (x : Param d) : Param d :=
  ⟨b + A *ᵥ x.mean, A * x.cov * Aᵀ⟩

theorem nrm_euclidean {I : Type*} [Fintype I] (x : I → ℝ) :
    Lift.nrm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ I)‖ := by
  simp [Lift.nrm, EuclideanSpace.norm_eq]

private theorem nrm_dist {I : Type*} [Fintype I] (x y : I → ℝ) :
    Lift.nrm (x-y) = dist (WithLp.toLp 2 x : EuclideanSpace ℝ I) (WithLp.toLp 2 y) := by
  rw [dist_eq_norm,nrm_euclidean]
  rfl

private def vecCov (x : Param d) (ij : Fin d × Fin d) := x.cov ij.1 ij.2

def paramMetric (x y : Param d) :=
  Lift.D x.mean (fun i j => x.cov i j) y.mean (fun i j => y.cov i j)

private theorem metric_eq (x y : Param d) :
    paramMetric x y = dist (WithLp.toLp 2 x.mean : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y.mean) +
      dist (WithLp.toLp 2 (vecCov x) : EuclideanSpace ℝ (Fin d × Fin d)) (WithLp.toLp 2 (vecCov y)) := by
  rw [← nrm_dist,← nrm_dist]
  rfl

instance : PseudoMetricSpace (Param d) where
  dist := paramMetric
  dist_self := by intro x; simp [metric_eq]
  dist_comm := by
    intro x y
    rw [metric_eq,metric_eq]
    exact congrArg₂ (· + ·) (dist_comm _ _) (dist_comm _ _)
  dist_triangle := by
    intro x y z
    rw [metric_eq,metric_eq,metric_eq,add_add_add_comm]
    exact add_le_add (dist_triangle _ _ _) (dist_triangle _ _ _)

theorem dist_param (x y : Param d) :
    dist x y = Lift.D x.mean (fun i j => x.cov i j) y.mean (fun i j => y.cov i j) := rfl

end GMM.Concrete
end
#print axioms GMM.Concrete.dist_param
end PartParamDist

section PartPull
noncomputable section
namespace GMM.Gaussian.Component
open GMM.Fit Matrix
variable {d : ℕ}

def pull (A : Fit.Mat d) (b : Fit.V d) (hA : A.det ≠ 0) (q : Component d) : Component d :=
  ⟨q.matrix * A, q.bias + q.matrix *ᵥ b, by rw [det_mul]; exact mul_ne_zero q.nonsingular hA⟩

end GMM.Gaussian.Component
end
end PartPull

section PartChart
noncomputable section
namespace GMM.Concrete
open GMM.Fit GMM.Gaussian GMM.Pilot Matrix Finset
open scoped Classical

variable {d k N : ℕ}

/-- The anchor and basis of an actual node, before inverting the basis. -/
structure Chart (d : ℕ) where
  M : Fit.Mat d
  c : V d
  det : M.det ≠ 0

def unitChart (d : ℕ) : Chart d := ⟨1,0,by simp⟩

def Chart.A (f : Chart d) := f.M⁻¹
def Chart.b (f : Chart d) := -(f.A *ᵥ f.c)
def Chart.act (f : Chart d) := Pilot.transform f.M f.c

theorem Chart.invertible (f : Chart d) : f.A.det ≠ 0 := by
  rw [A,det_nonsing_inv,Ring.inverse_eq_inv]
  exact inv_ne_zero f.det

theorem Chart.apply (f : Chart d) (x : V d) :
    f.act x = f.b + f.A *ᵥ x := by
  rw [act,transform,b,A,mulVec_sub,sub_eq_add_neg,add_comm]

def Chart.coord (f : Chart d) : VC.Coordinates d :=
  fun i j => match j with
    | none => f.b i
    | some r => f.A i r

theorem Chart.affine (f : Chart d) : VC.affine f.coord = f.act := by
  funext x i
  rw [VC.affine_eq,Chart.apply]
  rfl

def Chart.target (f : Chart d) (m : V d) (L : Fit.Mat d) : Param d :=
  ⟨f.act m,(f.A * L) * (f.A * L)ᵀ⟩

theorem Chart.pd (f : Chart d) (m : V d) (L : Fit.Mat d) (hL : L.det ≠ 0) :
    (f.target m L).cov.PosDef := by
  have hu : IsUnit (f.A * L).det := by
    rw [det_mul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero f.invertible hL)
  have hu' : IsUnit (f.A * L)ᵀ.det := by rwa [det_transpose]
  have ht := Matrix.PosDef.conjTranspose_mul_self (f.A * L)ᵀ
    (Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr hu'))
  simpa [target] using ht

/-- Retention is a filter on indices, so repeated draws have their original
multiplicity. The index ordering is fixed once for each mask. -/
def keep (R : Set (V d)) (z : Fin N → V d) := univ.filter fun i => z i ∈ R

def retained (R : Set (V d)) (z : Fin N → V d) (i : Fin (keep R z).card) :=
  z ((keep R z).equivFin.symm i).val

theorem retained_range (R : Set (V d)) (z : Fin N → V d) :
    Set.range (retained R z) = R ∩ Set.range z := by
  ext y
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(mem_filter.mp ((keep R z).equivFin.symm i).property).2,_,rfl⟩
  · rintro ⟨hr,i,rfl⟩
    let t : keep R z := ⟨i,mem_filter.mpr ⟨mem_univ _,hr⟩⟩
    exact ⟨(keep R z).equivFin t,by rw [retained,Equiv.symm_apply_apply]⟩

def BasisReady (x : Fin N → V d) :=
  0 < N ∧ affineSpan ℝ (Set.range x) = ⊤

def basisChart (hd : 0 < d) (x : Fin N → V d) (h : BasisReady x) : Chart d :=
  let a : Fin N := ⟨0,h.1⟩
  ⟨chooseBasis (fun i => x i - x a) a,x a,(Pilot.frame x a hd h.2).1⟩

def chart (hd : 0 < d) (R : Set (V d)) (z : Fin N → V d) : Chart d :=
  if h : BasisReady (retained R z) then basisChart hd (retained R z) h else unitChart d

theorem chart_eq (hd : 0 < d) {R : Set (V d)} {z : Fin N → V d}
    (h : BasisReady (retained R z)) : chart hd R z = basisChart hd (retained R z) h :=
  dite_eq_left h

theorem chart_anchors (hd : 0 < d) {R : Set (V d)} {z : Fin N → V d}
    (h : BasisReady (retained R z)) :
    (∃ x ∈ R ∩ Set.range z, (chart hd R z).act x = 0) ∧
    ∀ j : Fin d, ∃ x ∈ R ∩ Set.range z, (chart hd R z).act x = Pi.single j 1 := by
  rw [chart_eq hd h,← retained_range]
  let a : Fin (keep R z).card := ⟨0,h.1⟩
  obtain ⟨_,_,_,hz,he⟩ := Pilot.frame (retained R z) a hd h.2
  refine ⟨⟨_,⟨a,rfl⟩,hz⟩,fun j => ?_⟩
  obtain ⟨i,hi⟩ := he j
  exact ⟨_,⟨i,rfl⟩,hi⟩

theorem ready_of_good {x : Fin N → V d} {m : V d} {L : Fit.Mat d}
    (h : Pilot.Good m L x) : BasisReady x :=
  ⟨h.1,(h.2 ⟨0,h.1⟩).1⟩

end GMM.Concrete
end
#print axioms GMM.Concrete.chart_anchors
#print axioms GMM.Concrete.Chart.pd
end PartChart

section PartCentralRegion
noncomputable section
namespace GMM.Pilot
open Finset Matrix MeasureTheory ProbabilityTheory GMM.Fit GMM.Optimize
variable {d n : ℕ} {B : ℝ}

/-- The region retained after taking a narrow slab in pilot coordinates. -/
def child (R : Set (V d)) (T : V d → V d) (v : V d) (α B : ℝ) :=
  R ∩ {x | Lift.nrm (T x) ≤ B^5 ∧ |v ⬝ᵥ T x - α| ≤ (B^40)⁻¹*B^3}

theorem transform_eq_affine (M : Mat d) (b x : V d) :
    transform M b x = -(M⁻¹ *ᵥ b) + M⁻¹ *ᵥ x := by
  rw [transform,mulVec_sub,sub_eq_add_neg,add_comm]

theorem transform_location {T : V d → V d} {A : Mat d} {b : V d}
    (hT : ∀ x, T x = b + A *ᵥ x) (m : V d) (L : Mat d) (z : V d) :
    T (location m L z) = T m + (A*L) *ᵥ z := by
  rw [hT,hT,location,mulVec_add,mulVec_mulVec,add_assoc]

private theorem norm_sq (v : V d) : Lift.nrm v ^ 2 = ∑ i, (v i)^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem cov_trace (F : Mat d) :
    Lift.trace (fun i j => (F * Fᵀ) i j) = ∑ i, (Lift.nrm (F i))^2 := by
  simp only [Lift.trace,mul_apply,transpose_apply,norm_sq,← sq]

/-- The pilot second moment is exactly squared mean plus covariance trace
in the selected coordinates. -/
theorem pilot_energy (m b : V d) (M L : Mat d) :
    (∫ y : H d, ∑ j, (transform M b (location m L y.ofLp) j)^2 ∂stdGaussian (H d)) =
      Lift.nrm (transform M b m)^2 +
        Lift.trace (fun i j => ((M⁻¹ * L) * (M⁻¹ * L)ᵀ) i j) := by
  have he (j : Fin d) (y : H d) :
      transform M b (location m L y.ofLp) j = score (affineRow M L b m j) y :=
    (affineRow_apply _ _ _ _ j y.ofLp).symm
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => score_integrable 2 _),cov_trace,norm_sq,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [score_second,energy,Fin.sum_univ_succ,norm_sq]
  simp only [transform,affineRow,Fin.cons_zero,Fin.cons_succ]

theorem Good.energy_bound {m : V d} {L : Mat d} {x : Fin n → V d}
    (hg : Good m L x) (a : Fin n) :
    let M := chooseBasis (fun i => x i - x a) a
    let T := transform M (x a)
    let F := M⁻¹ * L
    Lift.nrm (T m)^2 + Lift.trace (fun i j => (F * Fᵀ) i j) ≤ 8*d := by
  obtain ⟨_,_,_,_,_,_,he⟩ := hg.2 a
  rw [pilot_energy] at he
  exact he

#print axioms GMM.Pilot.Good.energy_bound

/-- A unit directional variance error costs at most the Frobenius error,
by Cauchy-Schwarz on the pair of indices. -/
theorem variance_error (S Q : Mat d) {v : V d} (hv : ∑ i, (v i)^2 = 1) :
    |v ⬝ᵥ (S *ᵥ v) - v ⬝ᵥ (Q *ᵥ v)| ≤
      Lift.frob ((fun i j => S i j) - (fun i j => Q i j)) := by
  let a (p : Fin d × Fin d) := v p.1 * v p.2
  let e (p : Fin d × Fin d) := S p.1 p.2 - Q p.1 p.2
  have ha : Lift.nrm a = 1 := by
    simp only [Lift.nrm,a,Fintype.sum_prod_type,mul_pow,← mul_sum,hv,mul_one,Real.sqrt_one]
  have he : v ⬝ᵥ (S *ᵥ v) - v ⬝ᵥ (Q *ᵥ v) = ∑ p, a p * e p := by
    rw [← dotProduct_sub,← sub_mulVec]
    simp only [dotProduct,mulVec,Fintype.sum_prod_type,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [a,e,Matrix.sub_apply]
    ring
  rw [he]
  have h := Direction.projected_mean a e
  rw [ha,one_mul] at h
  exact h

theorem cov_direction (F : Mat d) (v : V d) :
    v ⬝ᵥ ((F * Fᵀ) *ᵥ v) = Lift.nrm (Fᵀ *ᵥ v)^2 := by
  rw [← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,norm_sq]
  simp only [dotProduct,sq]

private theorem central_ball {m z : V d} {F : Mat d} (hB : 8 ≤ B) (hd : (d : ℝ) ≤ B)
    (he : Lift.nrm m^2 + Lift.trace (fun i j => (F*Fᵀ) i j) ≤ 8*d)
    (hz : Lift.nrm z ≤ B^2) :
    Lift.nrm (m + F *ᵥ z) ≤ B^5 := by
  have h0 : 0 < B := by linarith
  have h1 : 1 ≤ B := by linarith
  rw [cov_trace] at he
  have hcap : 8*(d:ℝ) ≤ B^2 := by
    rw [sq]
    exact mul_le_mul hB hd (Nat.cast_nonneg _) h0.le
  have hm : Lift.nrm m ≤ B := by
    apply le_of_sq_le_sq _ h0.le
    exact (le_add_of_nonneg_right (sum_nonneg (fun _ _ => sq_nonneg _))).trans (he.trans hcap)
  have hF (i : Fin d) : Lift.nrm (F i) ≤ B := by
    apply le_of_sq_le_sq _ h0.le
    exact (single_le_sum (f := fun j => Lift.nrm (F j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans
      ((le_add_of_nonneg_left (sq_nonneg _)).trans (he.trans hcap))
  have hc (i : Fin d) : |(m + F *ᵥ z) i| ≤ 2 * B^3 := by
    refine (abs_add_le _ _).trans ((add_le_add ((Lift.coord_le m i).trans hm)
      ((Direction.projected_mean (F i) z).trans
        (mul_le_mul (hF i) hz (Real.sqrt_nonneg _) h0.le))).trans ?_)
    have h3 : B^1 ≤ B^3 := pow_le_pow_right₀ h1 (by norm_num)
    rw [pow_one] at h3
    linarith
  refine (Lift.nrm_upper (by positivity) hc).trans ?_
  rw [Fintype.card_fin]
  calc
    _ ≤ B * (B * B^3) := mul_le_mul hd (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (by positivity) h0.le
    _ = _ := by ring

private theorem central_slab {m z v : V d} {F : Mat d} {α : ℝ} (hB : 8 ≤ B)
    (hmean : |v ⬝ᵥ m - α| ≤ (B^115)⁻¹)
    (hvar : v ⬝ᵥ ((F*Fᵀ) *ᵥ v) ≤ (B^100)⁻¹ + (B^115)⁻¹)
    (hz : Lift.nrm z ≤ B^2) :
    |v ⬝ᵥ (m + F *ᵥ z) - α| ≤ (B^40)⁻¹ * B^3 := by
  have h0 : 0 < B := by linarith
  have h1 : 1 ≤ B := by linarith
  have h115 : (B^115)⁻¹ ≤ (B^100)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ h1 (by norm_num))
  have h48 : (B^115)⁻¹ ≤ (B^48)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ h1 (by norm_num))
  have hlin : Lift.nrm (Fᵀ *ᵥ v) ≤ 2 * (B^50)⁻¹ := by
    rw [cov_direction] at hvar
    apply le_of_sq_le_sq _ (by positivity)
    rw [show (2 * (B^50)⁻¹)^2 = 4 * (B^100)⁻¹ by field_simp; ring]
    linarith only [hvar,h115,show 0 ≤ (B^100)⁻¹ by positivity]
  have hvz : |v ⬝ᵥ (F *ᵥ z)| ≤ 2 * (B^48)⁻¹ := by
    rw [dotProduct_mulVec,← mulVec_transpose]
    exact (Direction.projected_mean _ _).trans
      ((mul_le_mul hlin hz (Real.sqrt_nonneg _) (by positivity)).trans_eq (by field_simp))
  have h11 : 3 ≤ B^11 := by
    have h : B^1 ≤ B^11 := pow_le_pow_right₀ h1 (by norm_num)
    rw [pow_one] at h
    linarith
  rw [dotProduct_add,add_sub_right_comm]
  calc
    _ ≤ |v ⬝ᵥ m - α| + |v ⬝ᵥ (F *ᵥ z)| := abs_add_le _ _
    _ ≤ 3 * (B^48)⁻¹ := by linarith only [hmean,hvz,h48]
    _ ≤ B^11 * (B^48)⁻¹ := mul_le_mul_of_nonneg_right h11 (by positivity)
    _ = _ := by field_simp

/-- The entire latent central ball survives the child cut, even when the
cut is chosen using an approximate mean and an approximate covariance. -/
theorem central_child {T : V d → V d} {m mh v b : V d} {A L Sh : Mat d} {R : Set (V d)}
    (hB : 8 ≤ B) (hd : (d:ℝ) ≤ B) (hR : central m L B ⊆ R)
    (hT : ∀ x, T x = b + A *ᵥ x)
    (he : Lift.nrm (T m)^2 + Lift.trace (fun i j => ((A*L)*(A*L)ᵀ) i j) ≤ 8*d)
    (herr : Lift.D mh (fun i j => Sh i j) (T m)
      (fun i j => ((A*L)*(A*L)ᵀ) i j) ≤ (B^115)⁻¹)
    (hv : ∑ i, (v i)^2 = 1) (hsmall : v ⬝ᵥ (Sh *ᵥ v) ≤ (B^100)⁻¹) :
    central m L B ⊆ child R T v (v ⬝ᵥ mh) B := by
  let F := A * L
  let S := F * Fᵀ
  have hm : Lift.nrm (mh - T m) ≤ (B^115)⁻¹ :=
    le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) herr
  have hq : Lift.frob ((fun i j => Sh i j) - (fun i j => S i j)) ≤ (B^115)⁻¹ :=
    le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)) herr
  have hmean : |v ⬝ᵥ T m - v ⬝ᵥ mh| ≤ (B^115)⁻¹ := by
    rw [abs_sub_comm,← dotProduct_sub]
    have h := Direction.projected_mean v (mh - T m)
    rw [show Lift.nrm v = 1 by rw [Lift.nrm,hv,Real.sqrt_one],one_mul] at h
    exact h.trans hm
  have hvar : v ⬝ᵥ (S *ᵥ v) ≤ (B^100)⁻¹ + (B^115)⁻¹ := by
    have h := (variance_error Sh S hv).trans hq
    linarith only [hsmall,(abs_le.mp h).1]
  intro x hx
  refine ⟨hR hx,?_⟩
  obtain ⟨z,hz,rfl⟩ := hx
  have hz' : Lift.nrm z.ofLp ≤ B^2 := by
    simpa [Lift.nrm,EuclideanSpace.norm_eq] using hz
  change Lift.nrm (T (location m L z.ofLp)) ≤ B^5 ∧
    |v ⬝ᵥ T (location m L z.ofLp) - v ⬝ᵥ mh| ≤ (B^40)⁻¹ * B^3
  rw [transform_location hT]
  exact ⟨central_ball hB hd he hz',central_slab hB hmean hvar hz'⟩

#print axioms GMM.Pilot.central_child
end GMM.Pilot
end
end PartCentralRegion

section PartParamTransfer
noncomputable section
namespace GMM.Concrete
open Matrix Finset GMM.Fit GMM.Lift GMM.Pilot
variable {d n : ℕ} {B : ℝ}

private theorem nrm_sq {I : Type*} [Fintype I] (x : I → ℝ) :
    nrm x ^ 2 = ∑ i, (x i)^2 :=
  Real.sq_sqrt (by positivity)

private theorem nrm_sub (x y : V d) : nrm (x-y) ≤ nrm x + nrm y := by
  rw [nrm_euclidean,nrm_euclidean,nrm_euclidean]
  exact norm_sub_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y)

private theorem anchors {A : Fit.Mat d} {b : V d}
    (hB : 4 ≤ B) (hd : (d:ℝ) ≤ B) (hb : nrm b ≤ B^5)
    (hc : ∀ j : Fin d, nrm (b + A *ᵥ Pi.single j 1) ≤ B^5) :
    (∑ i, ∑ j, A i j ^ 2) ≤ B^12 := by
  have hp : 0 < B := by linarith
  have hcol (j : Fin d) : (∑ i, A i j ^ 2) ≤ (2*B^5)^2 := by
    have he : b + A *ᵥ Pi.single j 1 - b = fun i => A i j := by
      rw [add_sub_cancel_left]
      funext i
      simp [Matrix.mulVec,dotProduct_single]
    have hu := (nrm_sub (b + A *ᵥ Pi.single j 1) b).trans (add_le_add (hc j) hb)
    rw [he,← two_mul] at hu
    rw [← nrm_sq (fun i => A i j)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hu 2
  rw [sum_comm]
  calc
    _ ≤ ∑ _j : Fin d, (2*B^5)^2 := sum_le_sum fun j _ => hcol j
    _ = (d:ℝ) * (2*B^5)^2 := by simp
    _ ≤ B * (2*B^5)^2 := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    _ = 4*B^11 := by ring
    _ ≤ B * B^11 := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = B^12 := by ring

private theorem action_sq {A : Fit.Mat d} (h : (∑ i, ∑ j, A i j ^ 2) ≤ B^12) (v : V d) :
    (∑ i, ((A *ᵥ v) i)^2) ≤ B^12 * ∑ j, (v j)^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ∑ j, (v j)^2))
  rw [sum_mul]
  exact sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq univ (A i) v

private theorem column_sq {A : Fit.Mat d} (h : (∑ i, ∑ j, A i j ^ 2) ≤ B^12) (S : Fit.Mat d) :
    (∑ i, ∑ j, (A*S) i j ^ 2) ≤ B^12 * ∑ i, ∑ j, S i j ^ 2 := by
  rw [sum_comm, sum_comm (f := fun i j => S i j ^ 2),mul_sum]
  exact sum_le_sum fun j _ => action_sq h (fun i => S i j)

private theorem sandwich_sq {A : Fit.Mat d} (h : (∑ i, ∑ j, A i j ^ 2) ≤ B^12)
    (S : Fit.Mat d) :
    (∑ i, ∑ j, (A*S*Aᵀ) i j ^ 2) ≤ B^12 * (B^12 * ∑ i, ∑ j, S i j ^ 2) := by
  have ht := column_sq h (A*S)ᵀ
  rw [show A * (A*S)ᵀ = (A*S*Aᵀ)ᵀ by simp] at ht
  simp only [transpose_apply] at ht
  rw [sum_comm, sum_comm (f := fun i j => (A*S) j i ^ 2)] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (column_sq h S) (by positivity))

/-- Evaluating the inherited ball constraint at the origin and the d
coordinate points controls both terms of the parameter distance. -/
theorem aff_lipschitz {A : Fit.Mat d} {b : V d}
    (hB : 4 ≤ B) (hd : (d:ℝ) ≤ B) (hb : nrm b ≤ B^5)
    (hc : ∀ j : Fin d, nrm (b + A *ᵥ Pi.single j 1) ≤ B^5) (x y : Param d) :
    dist (aff A b x) (aff A b y) ≤ B^12 * dist x y := by
  have hp : 1 ≤ B := by linarith
  have h := anchors hB hd hb hc
  have hlin (v : V d) : nrm (A *ᵥ v) ≤ B^12 * nrm v := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    rw [mul_pow,nrm_sq,nrm_sq]
    exact (action_sq h v).trans (mul_le_mul_of_nonneg_right
      (by nlinarith [show 1 ≤ B^12 from one_le_pow₀ hp]) (by positivity))
  have hquad (S : Fit.Mat d) :
      frob (fun i j => (A*S*Aᵀ) i j) ≤ B^12 * frob (fun i j => S i j) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    unfold frob
    rw [mul_pow,nrm_sq,nrm_sq,Fintype.sum_prod_type,Fintype.sum_prod_type]
    simpa only [sq (B^12),mul_assoc] using sandwich_sq h S
  rw [dist_param,dist_param,Lift.D,Lift.D,mul_add]
  apply add_le_add
  · change nrm (b + A *ᵥ x.mean - (b + A *ᵥ y.mean)) ≤ _
    rw [add_sub_add_left_eq_sub,← Matrix.mulVec_sub]
    exact hlin _
  · change frob (fun i j => (A*x.cov*Aᵀ - A*y.cov*Aᵀ) i j) ≤ _
    rw [← sub_mul,← mul_sub]
    exact hquad (x.cov-y.cov)

def atFrame (M : Fit.Mat d) (c : V d) (x : Param d) :=
  aff M⁻¹ (-(M⁻¹ *ᵥ c)) x

def reframe (M N : Fit.Mat d) (c e : V d) :=
  aff (N⁻¹ * M) (N⁻¹ *ᵥ (c-e))

private theorem reframe_point {M : Fit.Mat d} (hM : M.det ≠ 0)
    (N : Fit.Mat d) (c e x : V d) :
    N⁻¹ *ᵥ (c-e) + (N⁻¹ * M) *ᵥ Pilot.transform M c x = Pilot.transform N e x := by
  unfold Pilot.transform
  rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM),
    Matrix.mul_one,← Matrix.mulVec_add,show c - e + (x-c) = x-e by abel]

theorem reframe_exact {M : Fit.Mat d} (hM : M.det ≠ 0)
    (N : Fit.Mat d) (c e : V d) (x : Param d) :
    reframe M N c e (atFrame M c x) = atFrame N e x := by
  have hmean (A : Fit.Mat d) (u : V d) :
      -(A⁻¹ *ᵥ u) + A⁻¹ *ᵥ x.mean = Pilot.transform A u x.mean := by
    rw [Pilot.transform,Matrix.mulVec_sub,sub_eq_neg_add]
  have hprod : (N⁻¹ * M) * M⁻¹ = N⁻¹ := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM),Matrix.mul_one]
  unfold reframe atFrame aff
  simp only [hmean]
  congr 1
  · exact reframe_point hM N c e _
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hprod,Matrix.mul_assoc,← Matrix.transpose_mul,hprod]

theorem reframe_lipschitz {M N : Fit.Mat d} {c e : V d}
    (hM : M.det ≠ 0) (hB : 4 ≤ B) (hd : (d:ℝ) ≤ B)
    (hb : nrm (Pilot.transform N e c) ≤ B^5)
    (hs : ∀ j : Fin d, ∃ z, Pilot.transform M c z = Pi.single j 1 ∧
      nrm (Pilot.transform N e z) ≤ B^5) (x y : Param d) :
    dist (reframe M N c e x) (reframe M N c e y) ≤ B^12 * dist x y := by
  apply aff_lipschitz hB hd hb
  intro j
  obtain ⟨z,hz,hb'⟩ := hs j
  rw [← hz,show Pilot.transform N e c = N⁻¹ *ᵥ (c-e) from rfl,reframe_point hM]
  exact hb'

/-- At a retained pilot frame, every ancestor whose inherited ball contains
all pilot points yields a bounded transfer of component estimates. -/
theorem frame_lipschitz (z : Fin n → V d) (a : Fin n) (N : Fit.Mat d) (e : V d)
    (hB : 4 ≤ B) (hd : (d:ℝ) ≤ B) (hd' : 0 < d) (hs : affineSpan ℝ (Set.range z) = ⊤)
    (hb : ∀ i, nrm (Pilot.transform N e (z i)) ≤ B^5) (x y : Param d) :
    let M := Pilot.chooseBasis (fun i => z i - z a) a
    dist (reframe M N (z a) e x) (reframe M N (z a) e y) ≤ B^12 * dist x y := by
  obtain ⟨hm,_,_,_,he⟩ := Pilot.frame z a hd' hs
  apply reframe_lipschitz hm hB hd (hb a)
  intro j
  obtain ⟨i,hi⟩ := he j
  exact ⟨z i,hi,hb i⟩

#print axioms GMM.Concrete.frame_lipschitz
#print axioms GMM.Concrete.reframe_exact
end GMM.Concrete
end
end PartParamTransfer

section PartFlow
noncomputable section
namespace GMM.Concrete
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree
open scoped Classical

variable {d k n : ℕ} {B w : ℝ}
abbrev Cluster (d : ℕ) := Finset (Param d)
abbrev Path (d : ℕ) := List (Cluster d)

/-- A single choice per cluster, fixed independently of any unknown component. -/
def pick (a : Cluster d) : Param d :=
  if h : a.Nonempty then Classical.choose h else ⟨0,0⟩

theorem pick_mem {a : Cluster d} (h : a.Nonempty) : pick a ∈ a := by
  rw [pick,dite_eq_left h]
  exact Classical.choose_spec h

def Small (B : ℝ) (x : Param d) (v : V d) :=
  (∑ j, (v j)^2) = 1 ∧ v ⬝ᵥ (x.cov *ᵥ v) ≤ (B^100)⁻¹

def axis (B : ℝ) (x : Param d) : V d :=
  if h : ∃ v, Small B x v then Classical.choose h else 0

def Stop (B : ℝ) (x : Param d) := (x.cov - (B^100)⁻¹ • (1 : Fit.Mat d)).PosDef

def terminal (B : ℝ) (p : Path d) : Prop :=
  match p.reverse with
  | [] => False
  | a :: _ => Stop B (pick a)

@[simp] theorem terminal_snoc (B : ℝ) (p : Path d) (a : Cluster d) :
    terminal B (p ++ [a]) ↔ Stop B (pick a) := by simp [terminal]

def restrictRegion (B : ℝ) (R : Set (V d)) (f : Chart d) (x : Param d) :=
  Pilot.child R f.act (axis B x) (axis B x ⬝ᵥ x.mean) B

/-- The only data consulted at the nodes. There is no component label,
latent noise or unknown Gaussian parameter in this input. -/
structure Data (d n : ℕ) (B w : ℝ) where
  shared : Fin n → V d
  pilots : Path d → Fin (TreeCost.pilots B w) → V d
  directions : Path d → Fin (VC.repetitions w) → V d

variable (hd : 0 < d) (Z : Data d n B w)

def backRegion : Path d → Set (V d)
  | [] => Set.univ
  | a :: q =>
    let R := backRegion q
    restrictRegion B R (chart hd R (Z.pilots q.reverse)) (pick a)

def region (p : Path d) := backRegion hd Z p.reverse
def current (p : Path d) := chart hd (region hd Z p) (Z.pilots p)
def ready (p : Path d) := BasisReady (retained (region hd Z p) (Z.pilots p))

theorem region_snoc (p : Path d) (a : Cluster d) :
    region hd Z (p ++ [a]) = restrictRegion B (region hd Z p) (current hd Z p) (pick a) := by
  unfold region
  rw [List.reverse_append,List.reverse_singleton,List.singleton_append,backRegion]
  simp only [List.reverse_reverse]
  rfl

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

def transfer (p q : Path d) := reframe (current hd Z p).M (current hd Z q).M
    (current hd Z p).c (current hd Z q).c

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

def emitAt (f : Chart d) (x : Param d) : Component d :=
  if h : x.cov.PosDef then
    Component.pull f.A f.b f.invertible (Component.ofCovariance x.mean x.cov h)
  else ⟨1,0,by simp⟩

def emit (p : Path d) : Component d :=
  match p.reverse with
  | [] => ⟨1,0,by simp⟩
  | a :: q => emitAt (current hd Z q.reverse) (pick a)

theorem emit_snoc (p : Path d) (a : Cluster d) :
    emit hd Z (p ++ [a]) = emitAt (current hd Z p) (pick a) := by simp [emit]

end GMM.Concrete
end
#print axioms GMM.Concrete.transfer_bound
end PartFlow

section PartTerminalNorm
/-! Coordinate estimates for an arbitrary whitening map. These use
Euclidean and Frobenius norms and have no dependence on dimension. -/
noncomputable section
namespace GMM.Gaussian.Component
open Matrix Finset GMM.Fit
variable {d : ℕ}

private theorem whiten_transpose {W S : Mat d} {C : ℝ} (hC : 0 < C)
    (hw : W * S * Wᵀ = 1) (hgap : (S - C⁻¹ • (1 : Mat d)).PosSemidef)
    (v : V d) :
    (Wᵀ *ᵥ v) ⬝ᵥ (Wᵀ *ᵥ v) ≤ C * (v ⬝ᵥ v) := by
  let u := Wᵀ *ᵥ v
  have h : 0 ≤ u ⬝ᵥ ((S - C⁻¹ • (1 : Mat d)) *ᵥ u) := by
    simpa using hgap.dotProduct_mulVec_nonneg u
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    sub_nonneg,inv_mul_le_iff₀ hC] at h
  have he : u ⬝ᵥ (S *ᵥ u) = v ⬝ᵥ v := by
    unfold u
    conv_lhs => lhs; rw [mulVec_transpose]
    rw [← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,hw,one_mulVec]
  rw [he] at h
  exact h

theorem whiten_dot {W S : Mat d} {C : ℝ} (hC : 0 < C)
    (hw : W * S * Wᵀ = 1) (hgap : (S - C⁻¹ • (1 : Mat d)).PosSemidef)
    (x : V d) : (W *ᵥ x) ⬝ᵥ (W *ᵥ x) ≤ C * (x ⬝ᵥ x) := by
  let y := W *ᵥ x
  have hx : 0 ≤ x ⬝ᵥ x := sum_nonneg (fun i _ => mul_self_nonneg _)
  by_cases hy : 0 < y ⬝ᵥ y
  · apply le_of_mul_le_mul_left _ hy
    change (y ⬝ᵥ y) * (y ⬝ᵥ y) ≤ _
    have he : y ⬝ᵥ y = (Wᵀ *ᵥ y) ⬝ᵥ x := by rw [mulVec_transpose,← dotProduct_mulVec]
    calc
      _ = ((Wᵀ *ᵥ y) ⬝ᵥ x)^2 := by rw [← sq,he]
      _ ≤ ((Wᵀ *ᵥ y) ⬝ᵥ (Wᵀ *ᵥ y)) * (x ⬝ᵥ x) := by
        simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ (Wᵀ *ᵥ y) x
      _ ≤ C * (y ⬝ᵥ y) * (x ⬝ᵥ x) :=
        mul_le_mul_of_nonneg_right (whiten_transpose hC hw hgap y) hx
      _ = _ := by ring
  · exact (le_of_not_gt hy).trans (mul_nonneg hC.le hx)

private theorem frob_sq (A : Mat d) :
    (Lift.frob A)^2 = ∑ j, ∑ i, A i j * A i j := by
  unfold Lift.frob Lift.nrm
  rw [Real.sq_sqrt (by positivity),Fintype.sum_prod_type]
  simp only [sq]
  rw [sum_comm]

private theorem frob_tr (A : Mat d) : (Lift.frob Aᵀ)^2 = (Lift.frob A)^2 := by
  rw [frob_sq,frob_sq,sum_comm]
  rfl

private theorem frob_left {W : Mat d} {C : ℝ}
    (h : ∀ x : V d, (W *ᵥ x) ⬝ᵥ (W *ᵥ x) ≤ C * (x ⬝ᵥ x))
    (A : Mat d) : (Lift.frob (W*A))^2 ≤ C * (Lift.frob A)^2 := by
  rw [frob_sq,frob_sq,mul_sum]
  apply sum_le_sum
  intro j _
  exact h (fun i => A i j)

theorem whiten_frob {W S : Mat d} {C : ℝ} (hC : 0 < C)
    (hw : W * S * Wᵀ = 1) (hgap : (S - C⁻¹ • (1 : Mat d)).PosSemidef)
    (A : Mat d) : Lift.frob (W*A*Wᵀ) ≤ C * Lift.frob A := by
  have h := whiten_dot hC hw hgap
  apply le_of_sq_le_sq _ (by unfold Lift.frob Lift.nrm; positivity)
  rw [← frob_tr,transpose_mul,transpose_transpose,mul_pow,sq C,mul_assoc]
  refine (frob_left h _).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [frob_tr]
  exact frob_left h _

theorem whiten_mean {W S : Mat d} {C : ℝ} (hC : 1 ≤ C)
    (hw : W * S * Wᵀ = 1) (hgap : (S - C⁻¹ • (1 : Mat d)).PosSemidef)
    (x : V d) : Lift.nrm (W *ᵥ x) ≤ C * Lift.nrm x := by
  have hC' : 0 < C := by linarith
  apply le_of_sq_le_sq _ (by unfold Lift.nrm; positivity)
  rw [mul_pow,Lift.nrm,Lift.nrm,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  simp only [sq]
  exact (whiten_dot hC' hw hgap x).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hC'.le hC)
      (sum_nonneg (fun _ _ => mul_self_nonneg _)))

end GMM.Gaussian.Component
end
#print axioms GMM.Gaussian.Component.whiten_frob
#print axioms GMM.Gaussian.Component.whiten_mean
end PartTerminalNorm

section PartTerminalAxes
/-! Singular coordinates for a pair of Gaussian factors. The whitening
map is retained explicitly, to compare errors before and after the change
of coordinates. -/
noncomputable section
namespace GMM.Gaussian.Component
open Matrix Finset GMM.Fit GMM.Geometry
variable {d : ℕ}

private theorem gram_transform (A L : Mat d) :
    A * (L * Lᵀ) * Aᵀ = (A * L) * (A * L)ᵀ := by
  simp only [transpose_mul,Matrix.mul_assoc]

private theorem gram_axis {W L R : Mat d} {r : V d}
    (hR : Rᵀ * R = 1)
    (h : Matrix.diagonal r * W * L = R) (i : Fin d) :
    (W * (L * Lᵀ) * Wᵀ) i i = ((r i)^2)⁻¹ := by
  have he : Matrix.diagonal r * (W * (L * Lᵀ) * Wᵀ) * (Matrix.diagonal r)ᵀ = 1 := by
    rw [gram_transform,gram_transform,← Matrix.mul_assoc _ W L,h]
    exact mul_eq_one_comm.mp hR
  have hi := congrArg (fun Q : Mat d => Q i i) he
  have hd : (Matrix.diagonal r)ᵀ = Matrix.diagonal r := by
    ext j k
    by_cases h : j = k
    · subst k; rfl
    · simp [h,Ne.symm h]
  simp only [hd,mul_diagonal,diagonal_mul,Matrix.one_apply_eq] at hi
  apply eq_inv_of_mul_eq_one_left
  linear_combination hi

private theorem axis_reparam (r x : V d) (hr : ∀ i, 0 < r i) :
    pdf x (fun i => ((r i)^2)⁻¹) =
      induced (Matrix.diagonal r) (-(Matrix.diagonal r *ᵥ x)) standard := by
  have he : (fun i => -(-(Matrix.diagonal r *ᵥ x)) i / r i) = x := by
    funext i
    simp [mulVec_diagonal,(hr i).ne']
  simpa only [he] using reparametrize r (-(Matrix.diagonal r *ᵥ x)) hr

private theorem axis_density {W L R : Mat d} {r : V d} (m m' : V d)
    (hr : ∀ i, 0 < r i) (hR : Rᵀ * R = 1) (hL : L.det ≠ 0)
    (h : Matrix.diagonal r * W = R * L⁻¹) :
    (ofFactor m L hL).density =
      induced W (-(W *ᵥ m')) (pdf (W *ᵥ (m-m')) (fun i => ((r i)^2)⁻¹)) := by
  rw [axis_reparam r _ hr,induced_comp]
  have he : -(Matrix.diagonal r *ᵥ (W *ᵥ (m-m'))) +
      Matrix.diagonal r *ᵥ (-(W *ᵥ m')) = R *ᵥ (-(L⁻¹ *ᵥ m)) := by
    simp only [mulVec_sub,mulVec_neg,mulVec_mulVec,h]
    abel
  rw [he,h,rotated hR]
  rfl

/-- The rotated coordinates simultaneously whiten the reference and
realize the spectral formula for Hellinger distance. -/
theorem factor_axes (m m' : V d) {L M : Mat d} (hL : L.det ≠ 0) (hM : M.det ≠ 0) :
    ∃ (W : Mat d) (e : V d), W * (M*Mᵀ) * Wᵀ = 1 ∧ (∀ i, 0 < e i) ∧
      (∀ i, (W * (L*Lᵀ) * Wᵀ) i i = e i) ∧
      dist (ofFactor m L hL) (ofFactor m' M hM) = spectralH (W *ᵥ (m-m')) e := by
  have hi : (L⁻¹*M).det ≠ 0 := by
    rw [det_mul,det_nonsing_inv,Ring.inverse_eq_inv]
    exact mul_ne_zero (inv_ne_zero hL) hM
  obtain ⟨U,R,r,hU,hR,hr,h⟩ := singular_axes hi
  let W := U * M⁻¹
  have hw : W*M = U := by
    rw [show W = U * M⁻¹ by rfl,Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM),
      Matrix.mul_one]
  have he : Matrix.diagonal r * W = R * L⁻¹ := by
    unfold W
    rw [← Matrix.mul_assoc,← h,Matrix.mul_assoc,Matrix.mul_assoc,
      mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM),Matrix.mul_one]
  have he' : Matrix.diagonal r * W * L = R := by
    rw [he,Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hL),Matrix.mul_one]
  have hw' : W.det ≠ 0 := by
    have hn : U.det ≠ 0 := abs_ne_zero.mp (by rw [ortho_det hU]; norm_num)
    rw [← hw,det_mul] at hn
    exact left_ne_zero_of_mul hn
  have hq : (ofFactor m' M hM).density = induced W (-(W *ᵥ m')) standard := by
    rw [show W = U * M⁻¹ from rfl,← mulVec_mulVec,← mulVec_neg,rotated hU]
    rfl
  let e := fun i => ((r i)^2)⁻¹
  have hp (i : Fin d) : 0 < e i := inv_pos.mpr (sq_pos_of_pos (hr i))
  refine ⟨W,e,?_,hp,gram_axis hR he',?_⟩
  · rw [gram_transform,hw]
    exact mul_eq_one_comm.mp hU
  · rw [dist_eq,axis_density m m' hr hR hL he,hq]
    exact induced_hellinger_eq hw' _ _ _ hp

end GMM.Gaussian.Component
end
#print axioms GMM.Gaussian.Component.factor_axes
end PartTerminalAxes

section PartTerminal
/-! Hellinger accuracy at a terminal search node. The estimate provides
the covariance lower bound, while the true covariance need not satisfy
any separately supplied conditioning bound. -/
noncomputable section
namespace GMM.Gaussian.Component
open Matrix Finset GMM.Fit GMM.Geometry GMM.Pilot
open scoped MatrixOrder
variable {d : ℕ} {B : ℝ}

private theorem diagonal_error {W S S' : Mat d} {e : V d}
    (hw : W * S' * Wᵀ = 1) (he : ∀ i, (W * S * Wᵀ) i i = e i) :
    covarianceError e ≤ Lift.frob (W * (S-S') * Wᵀ) := by
  let Q := W * (S-S') * Wᵀ
  have hq (i) : Q i i = e i - 1 := by
    unfold Q
    rw [mul_sub,sub_mul,hw,Matrix.sub_apply,he,Matrix.one_apply_eq]
  unfold covarianceError Lift.frob Lift.nrm
  apply Real.sqrt_le_sqrt
  rw [Fintype.sum_prod_type]
  apply sum_le_sum
  intro i _
  rw [← hq]
  exact Finset.single_le_sum (f := fun j => (Q i j)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

private theorem terminal_size (hB : 2 ≤ B) :
    B^100 * (B^115)⁻¹ ≤ (B^5)⁻¹ ∧ (B^5)⁻¹ ≤ 1/2 := by
  have hb : 1 ≤ B := by linarith
  have hp : 0 < B := by linarith
  constructor
  · rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul,← pow_add]
    exact pow_le_pow_right₀ hb (by decide)
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (hB.trans (le_self_pow₀ hb (by decide)))

/-- Terminal accuracy with arbitrary nonsingular covariance factors. -/
theorem terminal_factor {m m' : V d} {L M : Mat d}
    (hB : 2 ≤ B) (hL : L.det ≠ 0) (hM : M.det ≠ 0)
    (hgap : (M*Mᵀ - (B^100)⁻¹ • (1 : Mat d)).PosSemidef)
    (hD : Lift.D m (L*Lᵀ : Mat d) m' (M*Mᵀ : Mat d) ≤ (B^115)⁻¹) :
    dist (ofFactor m L hL) (ofFactor m' M hM) ≤ (B^5)⁻¹ := by
  have hb : 1 ≤ B := by linarith
  have hC : 1 ≤ B^100 := one_le_pow₀ hb
  have hp : 0 < B^100 := by linarith
  obtain ⟨W,e,hw,he,hdiag,hval⟩ := factor_axes m m' hL hM
  have hh : meanError (W *ᵥ (m-m')) + covarianceError e ≤ (B^5)⁻¹ := by
    have hm := whiten_mean hC hw hgap (m-m')
    have hs := (diagonal_error hw hdiag).trans (whiten_frob hp hw hgap _)
    have hu := add_le_add hm hs
    rw [← mul_add] at hu
    exact hu.trans ((mul_le_mul_of_nonneg_left hD hp.le).trans (terminal_size hB).1)
  rw [hval]
  exact (spectral_geometry _ _ he (Or.inr (hh.trans (terminal_size hB).2))).2.1.trans hh

theorem factor_gram {S : Mat d} (hs : S.PosDef) :
    factorOf S * (factorOf S)ᵀ = S := by
  have hp : (factorOf S).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have he : (factorOf S)ᵀ = factorOf S := by simpa using hp.isHermitian.eq
  rw [he]
  exact CFC.sqrt_mul_sqrt_self S hs.posSemidef.nonneg

/-- The covariance form used by the terminal test. -/
theorem terminal {m m' : V d} {S S' : Mat d}
    (hB : 2 ≤ B) (hS : S.PosDef) (hS' : S'.PosDef)
    (hgap : (S' - (B^100)⁻¹ • (1 : Mat d)).PosSemidef)
    (hD : Lift.D m S m' S' ≤ (B^115)⁻¹) :
    dist (ofCovariance m S hS) (ofCovariance m' S' hS') ≤ (B^5)⁻¹ := by
  apply terminal_factor hB (factorOf_det hS) (factorOf_det hS')
  · rwa [factor_gram hS']
  · rwa [factor_gram hS,factor_gram hS']

theorem density_pull {A : Mat d} (b : V d) (hA : A.det ≠ 0) (p : Component d) :
    (pull A b hA p).density = induced A b p.density :=
  (induced_comp p.matrix A p.bias b standard).symm

/-- Applying the same invertible affine coordinate change preserves
Hellinger distance. -/
theorem dist_pull {A : Mat d} (b : V d) (hA : A.det ≠ 0) (p q : Component d) :
    dist (pull A b hA p) (pull A b hA q) = dist p q := by
  rw [dist_eq,dist_eq,density_pull,density_pull]
  exact induced_hellinger hA b p.measurable q.measurable

theorem pull_factor {L A : Mat d} (m b : V d) (hL : L.det ≠ 0) (hA : A.det ≠ 0)
    (hAL : (A*L).det ≠ 0) :
    pull A b hA (ofFactor (b+A *ᵥ m) (A*L) hAL) = ofFactor m L hL := by
  have he : (A*L)⁻¹ * A = L⁻¹ := by
    rw [Matrix.mul_inv_rev,Matrix.mul_assoc,nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA),
      Matrix.mul_one]
  have hb : -((A*L)⁻¹ *ᵥ (b+A *ᵥ m)) + (A*L)⁻¹ *ᵥ b = -(L⁻¹ *ᵥ m) := by
    rw [mulVec_add,mulVec_mulVec,he]
    abel
  simp only [pull,ofFactor,he,hb]

/-- Transfer the local terminal guarantee to the original coordinates. -/
theorem terminal_pull {m b y : V d} {L A S' : Mat d}
    (hB : 2 ≤ B) (hL : L.det ≠ 0) (hA : A.det ≠ 0) (hS' : S'.PosDef)
    (hgap : (S' - (B^100)⁻¹ • (1 : Mat d)).PosSemidef)
    (hD : Lift.D (b + A *ᵥ m) ((A * L) * (A * L)ᵀ : Mat d) y S' ≤ (B^115)⁻¹) :
    dist (ofFactor m L hL) (pull A b hA (ofCovariance y S' hS')) ≤ (B^5)⁻¹ := by
  have hAL : (A*L).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hA hL
  rw [← pull_factor m b hL hA hAL,dist_pull]
  apply terminal_factor hB hAL (factorOf_det hS')
  · rwa [factor_gram hS']
  · rwa [factor_gram hS']

end GMM.Gaussian.Component
end
#print axioms GMM.Gaussian.Component.terminal_factor
#print axioms GMM.Gaussian.Component.terminal
#print axioms GMM.Gaussian.Component.dist_pull
#print axioms GMM.Gaussian.Component.terminal_pull
end PartTerminal

section PartChartTransfer
noncomputable section
namespace GMM.Concrete
open GMM.Fit Matrix
variable {d n : ℕ}

theorem Chart.target_eq (f : Chart d) (m : V d) (L : Fit.Mat d) :
    f.target m L = atFrame f.M f.c ⟨m,L*Lᵀ⟩ := by
  unfold Chart.target atFrame aff
  rw [f.apply]
  simp only [Chart.b,Chart.A,Matrix.transpose_mul,Matrix.mul_assoc]

theorem Chart.target_reframe (f g : Chart d) (m : V d) (L : Fit.Mat d) :
    reframe f.M g.M f.c g.c (f.target m L) = g.target m L := by
  rw [Chart.target_eq,Chart.target_eq,reframe_exact f.det]

/-- An inherited ball bound on the retention region controls the
change from the new pilot coordinates to the ancestor's coordinates. -/
theorem chart_transfer {B : ℝ} (hB : 4 ≤ B) (hd : (d:ℝ) ≤ B) (hd' : 0 < d)
    {R : Set (V d)} {z : Fin n → V d} (h : BasisReady (retained R z))
    (g : Chart d) (hb : ∀ x ∈ R, Lift.nrm (g.act x) ≤ B^5) (x y : Param d) :
    let f := chart hd' R z
    dist (reframe f.M g.M f.c g.c x) (reframe f.M g.M f.c g.c y) ≤ B^12 * dist x y := by
  let a : Fin (keep R z).card := ⟨0,h.1⟩
  have ht (i : Fin (keep R z).card) : Lift.nrm (Pilot.transform g.M g.c (retained R z i)) ≤ B^5 := by
    apply hb
    have hm : retained R z i ∈ Set.range (retained R z) := ⟨i,rfl⟩
    rw [retained_range] at hm
    exact hm.1
  rw [chart_eq hd' h]
  exact frame_lipschitz (retained R z) a g.M g.c hB hd hd' h.2 ht x y

#print axioms GMM.Concrete.Chart.target_reframe
#print axioms GMM.Concrete.chart_transfer
end GMM.Concrete
end
end PartChartTransfer

section PartBodyCharge
noncomputable section
namespace GMM.Pilot
open GMM.Fit GMM.Optimize GMM.Tree MeasureTheory Matrix Module
variable {d k N : ℕ} {B w : ℝ} {R R' : Set (V d)}


/-- The latent body uses the Euclidean norm. Bounding it by the preimage
of a sup-norm ball is enough to initialize the volume potential. -/
theorem body_initial (m : V d) (L : Mat d) (R : Set (V d)) (hB : 0 < B) (hw : 0 < w) :
    volume.real (body m L R B w) ≤ (2*(B^3/w))^d := by
  let S := Metric.closedBall (0 : V d) (B^3/w)
  have hr : 0 ≤ B^3/w := by positivity
  have hm : MeasurableSet S := measurableSet_closedBall
  have hp := PiLp.volume_preserving_ofLp (Fin d)
  have hs : body m L R B w ⊆ WithLp.ofLp ⁻¹' S := by
    intro x hx
    change x.ofLp ∈ Metric.closedBall (0 : V d) (B^3/w)
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hr]
    exact fun i => (PiLp.norm_apply_le x i).trans hx.1
  have he : volume (WithLp.ofLp ⁻¹' S : Set (H d)) = ENNReal.ofReal ((2*(B^3/w))^d) := by
    rw [hp.measure_preimage hm.nullMeasurableSet]
    simpa only [Fintype.card_fin] using Real.volume_pi_closedBall (0 : V d) hr
  apply (measureReal_mono hs (by rw [he]; exact ENNReal.ofReal_ne_top)).trans_eq
  rw [Measure.real_def,he,ENNReal.toReal_ofReal (by positivity)]

theorem body_mono (m : V d) (L : Mat d) (B w : ℝ) (h : R' ⊆ R) :
    body m L R' B w ⊆ body m L R B w :=
  fun _ hx => ⟨hx.1,h hx.2⟩

theorem body_volume_mono (m : V d) (L : Mat d) (B w : ℝ) (hR : IsClosed R) (h : R' ⊆ R) :
    volume.real (body m L R' B w) ≤ volume.real (body m L R B w) :=
  measureReal_mono (body_mono m L B w h) (body_compact m L hR B w).measure_lt_top.ne

private theorem combine_location (m : V d) (L : Mat d) (x y : V d)
    {s t : ℝ} (hst : s+t = 1) :
    location m L (s • x + t • y) = s • location m L x + t • location m L y := by
  unfold location
  rw [mulVec_add,mulVec_smul,mulVec_smul,smul_add,smul_add,
    add_add_add_comm,← add_smul,hst,one_smul]

private theorem norm_combine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} {r s t : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t = 1) :
    ‖s • x + t • y‖ ≤ r := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs,abs_of_nonneg ht]
  refine (add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)).trans_eq ?_
  rw [← add_mul,hst,one_mul]

theorem body_convex (m : V d) (L : Mat d) (hc : Convex ℝ R) (B w : ℝ) :
    Convex ℝ (body m L R B w) := by
  intro x hx y hy s t hs ht hst
  refine ⟨norm_combine hx.1 hy.1 hs ht hst,?_⟩
  rw [WithLp.ofLp_add,WithLp.ofLp_smul,WithLp.ofLp_smul,combine_location m L _ _ hst]
  exact hc hx.2 hy.2 hs ht hst

variable {T : V d → V d} {b v : V d} {A : Mat d} {α : ℝ}

private theorem nrm_eq_euclidean (x : V d) :
    Lift.nrm x = ‖(WithLp.toLp 2 x : H d)‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 x : H d)),EuclideanSpace.norm_sq_eq]
  simp [Lift.nrm,Real.norm_eq_abs]

/-- Intersecting with the prescribed ball and slab preserves the geometry
needed at every subsequent node. -/
theorem child_geometry (hR : IsClosed R) (hc : Convex ℝ R)
    (hT : ∀ x, T x = b + A *ᵥ x)
    (hchild : R' = R ∩ {x | Lift.nrm (T x) ≤ B^5 ∧
      |v ⬝ᵥ T x - α| ≤ (B^40)⁻¹*B^3}) :
    IsClosed R' ∧ Convex ℝ R' := by
  subst R'
  have ht : Continuous T := by
    rw [funext hT]
    exact continuous_const.add (Matrix.toLin' A).continuous_of_finiteDimensional
  have hf : Continuous (fun x => Lift.nrm (T x)) := by
    simp_rw [nrm_eq_euclidean]
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp ht).norm
  have hg : Continuous (fun x => v ⬝ᵥ T x) := by
    unfold dotProduct
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul ((continuous_apply i).comp ht))
  constructor
  · exact hR.inter ((isClosed_le hf continuous_const).inter
      (isClosed_le (hg.sub continuous_const).abs continuous_const))
  · intro x hx y hy s t hs ht' hst
    have he : T (s • x + t • y) = s • T x + t • T y := by
      rw [hT,hT x,hT y]
      exact combine_location b A x y hst
    refine ⟨hc hx.1 hy.1 hs ht' hst,?_,?_⟩
    · rw [nrm_eq_euclidean,he,WithLp.toLp_add,WithLp.toLp_smul,WithLp.toLp_smul]
      exact norm_combine ((nrm_eq_euclidean _).symm.trans_le hx.2.1)
        ((nrm_eq_euclidean _).symm.trans_le hy.2.1) hs ht' hst
    · have eq : v ⬝ᵥ T (s • x + t • y) - α =
          s • (v ⬝ᵥ T x - α) + t • (v ⬝ᵥ T y - α) := by
        rw [he,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_sub,smul_sub,
          sub_add_sub_comm,← add_smul,hst,one_smul]
      rw [eq,← Real.norm_eq_abs]
      exact norm_combine ((Real.norm_eq_abs _).trans_le hx.2.2)
        ((Real.norm_eq_abs _).trans_le hy.2.2) hs ht' hst

private def slabMap (v : V d) (A L : Mat d) : H d →ₗ[ℝ] ℝ where
  toFun := fun x => v ⬝ᵥ (A *ᵥ (L *ᵥ x.ofLp))
  map_add' := by
    intro x y
    rw [WithLp.ofLp_add,mulVec_add,mulVec_add,dotProduct_add]
  map_smul' := by
    intro c x
    rw [WithLp.ofLp_smul,mulVec_smul,mulVec_smul,dotProduct_smul]
    rfl

private theorem slab_eval (hT : ∀ x, T x = b + A *ᵥ x)
    (v m : V d) (L : Mat d) (z : H d) (α : ℝ) :
    slabMap v A L z - (α - (v ⬝ᵥ b + v ⬝ᵥ (A *ᵥ m))) =
      v ⬝ᵥ T (location m L z.ofLp) - α := by
  rw [hT,location,mulVec_add,dotProduct_add,dotProduct_add]
  change v ⬝ᵥ (A *ᵥ (L *ᵥ z.ofLp)) - _ = _
  ring

variable {a : Fin N → Fin k} {z : Fin N → H d} {m : Fin k → V d} {L : Fin k → Mat d}

private theorem far_observation
    (h₀ : ∃ x ∈ R ∩ Set.range (observation a z m L), T x = 0)
    (he : ∀ j : Fin d, ∃ x ∈ R ∩ Set.range (observation a z m L), T x = Pi.single j 1)
    (hv : ∑ i, (v i)^2 = 1) (α : ℝ) :
    ∃ r, observation a z m L r ∈ R ∧
      1/(2*Real.sqrt d) ≤ |v ⬝ᵥ T (observation a z m L r) - α| := by
  rcases Slab.far_coordinate d v hv α with h|⟨j,h⟩
  · obtain ⟨x,⟨hx,r,rfl⟩,hTx⟩ := h₀
    exact ⟨r,hx,by rw [hTx,dotProduct_zero]; exact h⟩
  · obtain ⟨x,⟨hx,r,rfl⟩,hTx⟩ := he j
    exact ⟨r,hx,by rw [hTx,dotProduct_single,mul_one]; exact h⟩

/-- A nonterminal refinement charges the actual label of a retained
anchor. No heaviness hypothesis on the charged label is needed. -/
theorem body_charge (hR : IsClosed R) (hc : Convex ℝ R)
    (hin : InBodies a z m L R B w)
    (hT : ∀ x, T x = b + A *ᵥ x)
    (h₀ : ∃ x ∈ R ∩ Set.range (observation a z m L), T x = 0)
    (he : ∀ j : Fin d, ∃ x ∈ R ∩ Set.range (observation a z m L), T x = Pi.single j 1)
    (hv : ∑ i, (v i)^2 = 1) (hd : 0 < d) (hB : 2 ≤ B) (hdb : (d:ℝ) ≤ B)
    (hchild : R' = R ∩ {x | Lift.nrm (T x) ≤ B^5 ∧
      |v ⬝ᵥ T x - α| ≤ (B^40)⁻¹*B^3}) :
    (∀ i, volume.real (body (m i) (L i) R' B w) ≤ volume.real (body (m i) (L i) R B w)) ∧
    ∃ i, w^5/B^40 ≤ volume.real (body (m i) (L i) R B w) ∧
      2 * volume.real (body (m i) (L i) R' B w) ≤ volume.real (body (m i) (L i) R B w) := by
  obtain ⟨r,hr,hfar⟩ := far_observation h₀ he hv α
  obtain ⟨hz,hm⟩ := hin r hr
  have hsub : R' ⊆ R := by rw [hchild]; exact Set.inter_subset_left
  have hclosed := (child_geometry hR hc hT hchild).1
  refine ⟨fun i => body_volume_mono (m i) (L i) B w hR hsub,a r,hm,?_⟩
  have hdim : finrank ℝ (H d) = d := by rw [finrank_euclideanSpace,Fintype.card_fin]
  refine Slab.paper_halving volume (body_compact _ _ hR B w) (body_convex _ _ hc B w)
    (body_compact _ _ hclosed B w) (body_mono _ _ B w hsub) hz
    (slabMap v A (L (a r))) (α - (v ⬝ᵥ b + v ⬝ᵥ (A *ᵥ m (a r)))) B ?_
    (by rw [hdim]; exact hd) hB (by rw [hdim]; exact hdb) ?_
  · intro y hy
    rw [slab_eval hT]
    rw [hchild] at hy
    exact hy.2.2.2
  · rw [hdim,slab_eval hT]
    exact hfar

#print axioms body_charge

/-- Evidence from one pilot batch and the actual slab selected at the node. -/
def WitnessedCut (m : Fin k → V d) (L : Fin k → Mat d) (B w : ℝ) (R S : Set (V d)) : Prop :=
  ∃ (N : ℕ) (a : Fin N → Fin k) (z : Fin N → H d) (T : V d → V d)
    (b : V d) (A : Mat d) (v : V d) (α : ℝ),
    InBodies a z m L R B w ∧ (∀ x, T x = b + A *ᵥ x) ∧
    (∃ x ∈ R ∩ Set.range (observation a z m L), T x = 0) ∧
    (∀ j : Fin d, ∃ x ∈ R ∩ Set.range (observation a z m L), T x = Pi.single j 1) ∧
    (∑ i, (v i)^2 = 1) ∧
    S = R ∩ {x | Lift.nrm (T x) ≤ B^5 ∧ |v ⬝ᵥ T x - α| ≤ (B^40)⁻¹*B^3}

variable {C X : Type*} {s : Search (Fin k) C X}

private theorem append_induction {motive : List C → Prop} (p : List C)
    (nil : motive []) (snoc : ∀ q a, motive q → motive (q ++ [a])) : motive p := by
  have h (l : List C) : motive l.reverse := by
    induction l with
    | nil => exact nil
    | cons a l ih => simpa using snoc l.reverse a ih
  simpa using h p.reverse

theorem charges_of_pilots (s : Search (Fin k) C X) (m : Fin k → V d) (L : Fin k → Mat d)
    (regions : List C → Set (V d)) (hd : 0 < d) (hB : 2 ≤ B) (hdb : (d:ℝ) ≤ B)
    (hw : 0 < w)
    (hvol : ∀ p i, s.vol p i = volume.real (body (m i) (L i) (regions p) B w))
    (hroot : regions [] = Set.univ)
    (hcut : ∀ p c, s.Valid (p ++ [c]) → ¬s.terminal (p ++ [c]) →
      WitnessedCut m L B w (regions p) (regions (p ++ [c]))) :
    s.Charges ((2*(B^3/w))^d) (w^5/B^40) := by
  have hb : 0 < B := by linarith
  have hreg (p : List C) (hp : s.Valid p) (ht : ¬s.terminal p) :
      IsClosed (regions p) ∧ Convex ℝ (regions p) := by
    induction p using append_induction with
    | nil => rw [hroot]; exact ⟨isClosed_univ,convex_univ⟩
    | snoc p c ih =>
      have hr := ih hp.pre (hp p c (Tree.edge_last p c)).1
      obtain ⟨_,_,_,_,_,_,_,_,_,hT,_,_,_,he⟩ := hcut p c hp ht
      exact child_geometry hr.1 hr.2 hT he
  refine ⟨fun i => (hvol [] i).trans_le (body_initial _ _ _ hb hw),?_,by positivity⟩
  intro p c hp ht
  have hr := hreg p hp.pre (hp p c (Tree.edge_last p c)).1
  obtain ⟨_,_,_,_,_,_,_,_,hin,hT,h₀,he,hv,hchild⟩ := hcut p c hp ht
  simp_rw [hvol]
  exact body_charge hr.1 hr.2 hin hT h₀ he hv hd hB hdb hchild

theorem depth_of_charges
    (h : s.Charges ((2*(B^3/w))^d) (w^5/B^40)) (hb : 0 < B) (hw : 0 < w)
    (p : List C) (hp : s.Valid p) :
    (¬s.terminal p → p.length < TreeCost.depth B w d k) ∧
    (s.terminal p → p.length ≤ TreeCost.depth B w d k) := by
  have hM : 0 < (2*(B^3/w))^d := by positivity
  constructor
  · intro ht
    simpa only [TreeCost.depth,TreeCost.ratio,Fintype.card_fin] using h.log_depth hM p hp ht
  · intro ht
    simpa only [TreeCost.depth,TreeCost.ratio,Fintype.card_fin] using h.terminal_depth hM p ⟨hp,ht⟩

#print axioms charges_of_pilots
#print axioms depth_of_charges

end GMM.Pilot
end
end PartBodyCharge

section PartDecision
noncomputable section
namespace GMM.Concrete
open Matrix Finset GMM.Fit GMM.Gaussian GMM.Tree
open scoped Classical

variable {d k n : ℕ} {B w : ℝ} {x : Param d}

theorem axis_spec (hs : x.cov.IsHermitian) (ht : ¬Stop B x) :
    Small B x (axis B x) := by
  suffices hh : ∃ v, Small B x v by
    rw [axis,dite_eq_left hh]
    exact Classical.choose_spec hh
  by_contra h
  apply ht
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact hs.sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  intro u hu
  have hp : 0 < u ⬝ᵥ u := lt_of_le_of_ne
    (sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp hu))
  let t := (Real.sqrt (u ⬝ᵥ u))⁻¹
  have ht' : 0 < t := by unfold t; positivity
  have he : (t • u) ⬝ᵥ (t • u) = 1 := by
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
    unfold t
    rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  have norm1 : ∑ j, (t • u : V d) j ^ 2 = 1 := by simpa [dotProduct,sq] using he
  have hl : (B^100)⁻¹ < (t • u) ⬝ᵥ (x.cov *ᵥ (t • u)) :=
    lt_of_not_ge fun hle => h ⟨_,norm1,hle⟩
  let D := x.cov - (B^100)⁻¹ • (1 : Fit.Mat d)
  have hv : 0 < (t • u) ⬝ᵥ (D *ᵥ (t • u)) := by
    unfold D; rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
      he,smul_eq_mul,mul_one,sub_pos]
    exact hl
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hv
  simpa [D] using pos_of_mul_pos_right (pos_of_mul_pos_right hv ht'.le) ht'.le

theorem Stop.positive (hB : 0 < B) (hs : Stop B x) : x.cov.PosDef := by
  have hh := Matrix.PosDef.add hs ((Matrix.PosDef.one (n := Fin d) (R := ℝ)).smul
    (show 0 < (B^100)⁻¹ by positivity))
  rwa [sub_add_cancel] at hh

theorem stop_accurate (f : Chart d) (m : V d) (L : Fit.Mat d) (hL : L.det ≠ 0)
    (hB : 2 ≤ B) (ht : Stop B x)
    (hn : dist x (f.target m L) ≤ (B^115)⁻¹) :
    dist (Component.ofFactor m L hL) (emitAt f x) ≤ (B^5)⁻¹ := by
  have hp := ht.positive (by linarith)
  rw [emitAt,dite_eq_left hp]
  rw [dist_comm,dist_param,Chart.target,f.apply] at hn
  exact Component.terminal_pull hB hL f.invertible hp (Matrix.PosDef.posSemidef ht) hn

variable (hd : 0 < d) (Z : Data d n B w)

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
    (hs : (pick a).cov.IsHermitian) (ht : ¬terminal B (p ++ [a]))
    (hn : dist (pick a) ((current hd Z p).target m L) ≤ (B^115)⁻¹) :
    Pilot.central m L B ⊆ region hd Z (p ++ [a]) := by
  rw [region_snoc]
  have ha := axis_spec hs (mt (terminal_snoc B p a).mpr ht)
  exact Pilot.central_child hB hdb hR (current hd Z p).apply
    (energy_from_pilot hd Z hg) hn ha.1 ha.2

end GMM.Concrete
end
#print axioms GMM.Concrete.axis_spec
#print axioms GMM.Concrete.stop_accurate
#print axioms GMM.Concrete.keep_central
end PartDecision

section PartUnwindow
noncomputable section
namespace GMM.Unwindow
open GMM.Lift Finset Matrix

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

abbrev Raw (d : ℕ) := VC.Point d × Lift.Mat (Fin d)
abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

variable {d k : ℕ} {B τ r c e : ℝ} {V P X Y S C : M d} {x y m : VC.Point d}

def left (r : ℝ) (V : M d) := 1 - r⁻¹ • V

/-- The half-identity check in quadratic-form coordinates. -/
def Lower (c : ℝ) (P : M d) : Prop :=
  ∀ z : VC.Point d, z ⬝ᵥ z ≤ c * (z ⬝ᵥ (P *ᵥ z))

def passes (B : ℝ) (z : Raw d) : Prop :=
  nrm z.1 ≤ B^40 ∧ frob z.2 ≤ B^40 ∧ Lower 2 (left (B^20) (Matrix.of z.2))

def restore (B : ℝ) (z : Raw d) : Raw d :=
  let V := Matrix.of z.2
  let X := (left (B^20) V)⁻¹
  (X *ᵥ z.1,fun i j => (V*X) i j)

def recovered (B : ℝ) (L : Finset (Raw d)) : Finset (Raw d) := by
  classical
  exact (L.filter (passes B)).image (restore B)

structure Correct (m : Fin k → VC.Point d) (S : Fin k → M d) (u : Fin k → ℝ)
    (B τ : ℝ) (L : Finset (Raw d)) : Prop where
  sound : ∀ z ∈ L, ∃ i, 0 < u i ∧ D z.1 z.2 (m i) (S i) ≤ (B^300)⁻¹
  covers : ∀ i, τ ≤ u i → nrm (m i)^2 + (S i).trace ≤ 8*(d:ℝ) →
    ∃ z ∈ L, D z.1 z.2 (m i) (S i) ≤ (B^300)⁻¹

theorem recovered_card (B : ℝ) (L : Finset (Raw d)) : (recovered B L).card ≤ L.card := by
  classical
  unfold recovered
  exact card_image_le.trans (card_filter_le _ _)

theorem sq_dot (z : VC.Point d) : nrm z ^ 2 = z ⬝ᵥ z := by
  rw [nrm,Real.sq_sqrt (by positivity)]
  simp [dotProduct,sq]

theorem diag_le (z : VC.Point d) (i : Fin d) : z i ^ 2 ≤ z ⬝ᵥ z := by
  rw [← sq_dot, nrm,Real.sq_sqrt (by positivity)]
  exact single_le_sum (f := fun j => z j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

/-- The quadratic check itself proves nonsingularity, without an assumption
on the rank or the symmetry of the candidate. -/
theorem Lower.unit (h : Lower 2 P) : IsUnit P.det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  have ht : P *ᵥ (u-v) = 0 := by rw [mulVec_sub,huv,sub_self]
  have he := h (u-v)
  rw [ht,dotProduct_zero,mul_zero] at he
  apply sub_eq_zero.mp
  funext i
  change (u-v) i = 0
  nlinarith [diag_le (u-v) i]

theorem Lower.entry (h : Lower c P) (hc : 0 ≤ c) (hX : P * X = 1) (i j : Fin d) :
    |X i j| ≤ c := by
  let z : VC.Point d := fun a => X a j
  have hcol : P *ᵥ z = fun l => if l = j then (1:ℝ) else 0 := by
    funext l
    change (P*X) l j = _
    rw [hX, Matrix.one_apply]
  have he := h z
  have heq : z ⬝ᵥ (P *ᵥ z) = z j := by
    rw [hcol]
    simp [dotProduct]
  rw [heq] at he
  have hj : z j ≤ c := by nlinarith [diag_le z j]
  change |z i| ≤ c
  apply le_of_sq_le_sq _ hc
  rw [sq_abs,sq c]
  exact (diag_le z i).trans (he.trans (mul_le_mul_of_nonneg_left hj hc))

def Entries (c : ℝ) (P : M d) := ∀ i j, |P i j| ≤ c

theorem Entries.mul {s t : ℝ} (hP : Entries s P) (hX : Entries t X)
    (hs : 0 ≤ s) : Entries ((d:ℝ)*(s*t)) (P*X) := by
  intro i j
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _l : Fin d, s*t := sum_le_sum (fun l _ => by
      rw [abs_mul]
      exact mul_le_mul (hP i l) (hX l j) (abs_nonneg _) hs)
    _ = _ := by simp

theorem Entries.vec {s t : ℝ} (hP : Entries s P) (hs : 0 ≤ s)
    (hx : ∀ i, |x i| ≤ t) (i : Fin d) : |(P *ᵥ x) i| ≤ (d:ℝ)*(s*t) := by
  change |∑ j, P i j * x j| ≤ _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _l : Fin d, s*t := sum_le_sum (fun l _ => by
      rw [abs_mul]
      exact mul_le_mul (hP i l) (hx l) (abs_nonneg _) hs)
    _ = _ := by simp

theorem Entries.quad (hP : Entries c P) (hc : 0 ≤ c) (z : VC.Point d) :
    |z ⬝ᵥ (P *ᵥ z)| ≤ (d:ℝ)^2*c*(z ⬝ᵥ z) := by
  change |∑ i, z i * (P *ᵥ z) i| ≤ _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin d, nrm z * ((d:ℝ)*(c*nrm z)) := sum_le_sum (fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (coord_le z i) (hP.vec hc (coord_le z) i) (abs_nonneg _)
        (Real.sqrt_nonneg _))
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sq_dot]
      ring

theorem Entries.scaled (hP : Entries c P) (hc : 0 ≤ c)
    (hr : 0 < r) {t : ℝ} (ht : (d:ℝ)^2*c ≤ r*t) (z : VC.Point d) :
    |r⁻¹ * (z ⬝ᵥ (P *ᵥ z))| ≤ t * (z ⬝ᵥ z) := by
  have h0 : 0 ≤ z ⬝ᵥ z := by rw [← sq_dot]; positivity
  rw [abs_mul,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,← mul_assoc]
  exact (hP.quad hc z).trans (mul_le_mul_of_nonneg_right ht h0)

theorem Entries.passes (hP : Entries c P) (hc : 0 ≤ c)
    (hr : 0 < r) (ht : (d:ℝ)^2*c ≤ r*(1/2)) : Lower 2 (left r P) := by
  intro z
  rw [left,sub_mulVec,one_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  linarith [(abs_le.mp (hP.scaled hc hr ht z)).2]

theorem Lower.perturb (h : Lower 2 (left r V)) (hC : Entries e (V-C))
    (he : 0 ≤ e) (hr : 0 < r) (ht : (d:ℝ)^2*e ≤ r*(1/6)) : Lower 3 (left r C) := by
  intro z
  have heq : left r C = left r V + r⁻¹ • (V-C) := by
    rw [left,left,smul_sub]
    abel
  rw [heq,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
  linarith [h z,(abs_le.mp (hC.scaled he hr ht z)).1]

theorem coordinates (h : D x V y C ≤ e) :
    (∀ i, |(x-y) i| ≤ e) ∧ Entries e (V-C) := by
  change nrm (x-y) + frob (V-C : Lift.Mat (Fin d)) ≤ e at h
  have hv : 0 ≤ frob (V-C : Lift.Mat (Fin d)) := Real.sqrt_nonneg _
  have hm : 0 ≤ nrm (x-y) := Real.sqrt_nonneg _
  constructor
  · intro i
    exact (coord_le (x-y) i).trans ((le_add_of_nonneg_right hv).trans h)
  intro i j
  have hx : |(V-C) i j| ≤ frob (V-C : Lift.Mat (Fin d)) :=
    coord_le (fun p : Fin d × Fin d => (V-C) p.1 p.2) (i,j)
  exact hx.trans ((le_add_of_nonneg_left hm).trans h)

private theorem perturb_size (hb : 100 ≤ B) (hd : (d:ℝ) ≤ B) :
    (d:ℝ)^2*(1/B^370) ≤ B^20*(1/6) := by
  have h1 : 1 ≤ B := by linarith
  have h0 : 0 < B := by linarith
  have he : 1/B^370 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ h1)
  have h3 : B^3 ≤ B^20 := pow_le_pow_right₀ h1 (by norm_num)
  calc
    _ ≤ B^2*1 := by gcongr
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right (show 6 ≤ B by linarith) (sq_nonneg B)]

/-- Resolvent calculation in the actual finite-dimensional matrix ring. -/
theorem inverse_gap (hX : X * left r V = 1) (hY : left r C * Y = 1) :
    X - Y = X * ((r⁻¹ • (V-C)) * Y) := by
  calc
    X - Y = X * (left r C * Y) - (X * left r V) * Y := by
      rw [hX,hY,mul_one,one_mul]
    _ = X * ((left r C - left r V) * Y) := by rw [sub_mul,mul_sub,mul_assoc X]
    _ = _ := by rw [left,left,sub_sub_sub_cancel_left,smul_sub]

theorem inverse_entries (hX : X * left r V = 1) (hY : left r C * Y = 1)
    (hx : Entries 2 X) (hy : Entries 3 Y) (hr : 1 ≤ r) (hc : Entries e (V-C))
    (he : 0 ≤ e) : Entries ((d:ℝ)*(2*((d:ℝ)*(e*3)))) (X-Y) := by
  have ht : Entries e (r⁻¹ • (V-C)) := by
    intro i j
    rw [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ r))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hr)).trans (hc i j)
  rw [inverse_gap hX hY]
  exact hx.mul (ht.mul hy he) (by norm_num)

theorem undo_product (hX : left r V * X = 1) (hr : r ≠ 0) :
    V * X = r • (X - 1) := by
  rw [left,sub_mul,one_mul,Matrix.smul_mul] at hX
  have he : X - 1 = r⁻¹ • (V * X) := sub_eq_iff_eq_add.mpr
    ((sub_eq_iff_eq_add.mp hX).trans (add_comm _ _))
  rw [he,smul_smul,mul_inv_cancel₀ hr,one_smul]

theorem true_inverse (hs : S.PosDef) (hr : 0 < r) :
    let W := Window.contraction r S
    left r (S * W) = W ∧ left r (S * W) * (1 + r⁻¹ • S) = 1 ∧
      (1 + r⁻¹ • S) * W = 1 := by
  obtain ⟨_,_,_,_,hl,hr'⟩ := Window.contraction_spec hs hr
  let W := Window.contraction r S
  have hw : left r (S * W) = W := by
    rw [add_mul,one_mul,Matrix.smul_mul] at hl
    exact sub_eq_iff_eq_add.mpr hl.symm
  exact ⟨hw,by rw [hw]; exact hr',hl⟩

theorem nrm_upper_d (hc : 0 ≤ c) (hx : ∀ i, |x i| ≤ c) : nrm x ≤ (d:ℝ)*c := by
  simpa only [Fintype.card_fin] using nrm_upper hc hx

theorem frob_upper_d {A : Lift.Mat (Fin d)} (hc : 0 ≤ c) (hx : ∀ i j, |A i j| ≤ c) :
    frob A ≤ (d:ℝ)^2*c := by
  simpa only [Fintype.card_fin] using frob_upper hc hx

private theorem final_arithmetic (hb : 100 ≤ B) (hd : (d:ℝ) ≤ B)
    (he : e = 1/B^370) :
    let δ := (d:ℝ)*(2*((d:ℝ)*(e*3)))
    (d:ℝ)*((d:ℝ)*(δ*B^40)+(d:ℝ)*(3*e)) + (d:ℝ)^2*(B^20*δ) ≤ (B^300)⁻¹ := by
  have h1 : 1 ≤ B := by linarith
  have h0 : 0 < B := by linarith
  have he' : 0 ≤ e := by rw [he]; positivity
  have h₂ : B^2 ≤ B^44 := pow_le_pow_right₀ h1 (by norm_num)
  have h₂₄ : B^24 ≤ B^44 := pow_le_pow_right₀ h1 (by norm_num)
  have h₂₆ : 15 ≤ B^26 := (show 15 ≤ B^1 by rw [pow_one]; linarith).trans
    (pow_le_pow_right₀ h1 (by norm_num))
  dsimp only
  calc
    _ ≤ B*(B*(B*(2*(B*(e*3)))*B^40)+B*(3*e)) + B^2*(B^20*(B*(2*(B*(e*3))))) := by gcongr
    _ = (6*B^44+3*B^2+6*B^24)*e := by ring
    _ ≤ (B^26*B^44)*e := by
      apply mul_le_mul_of_nonneg_right _ he'
      linarith [mul_le_mul_of_nonneg_right h₂₆ (show 0 ≤ B^44 by positivity)]
    _ = _ := by rw [he]; field_simp

theorem restored_distance (hb : 100 ≤ B) (hd : (d:ℝ) ≤ B)
    (hx : nrm x ≤ B^40) (h : D x V y C ≤ 1/B^370)
    (hp : Lower 2 (left (B^20) V)) (hY : left (B^20) C * Y = 1)
    (hYS : S = B^20 • (Y-1)) (hYm : Y *ᵥ y = m) :
    let X := (left (B^20) V)⁻¹
    D (X *ᵥ x) (V * X) m S ≤ (B^300)⁻¹ := by
  have h0 : 0 < B := by linarith
  have h1 : 1 ≤ B := by linarith
  let e := 1/B^370
  let X := (left (B^20) V)⁻¹
  let δ := (d:ℝ)*(2*((d:ℝ)*(e*3)))
  have he : 0 ≤ e := by unfold e; positivity
  have hδ : 0 ≤ δ := by unfold δ; positivity
  obtain ⟨hm,hC⟩ := coordinates h
  have h3 := hp.perturb hC he (by positivity) (perturb_size hb hd)
  have hX : left (B^20) V * X = 1 := Matrix.mul_nonsing_inv _ hp.unit
  have hX' : X * left (B^20) V = 1 := Matrix.nonsing_inv_mul _ hp.unit
  have hXX : Entries 2 X := hp.entry (by norm_num) hX
  have hYY : Entries 3 Y := h3.entry (by norm_num) hY
  have hXY : Entries δ (X-Y) := inverse_entries hX' hY hXX hYY (one_le_pow₀ h1) hC he
  have hvar : V * X - S = B^20 • (X-Y) := by
    rw [undo_product hX (by positivity),hYS,← smul_sub,sub_sub_sub_cancel_right]
  have hmean : X *ᵥ x - m = (X-Y) *ᵥ x + Y *ᵥ (x-y) := by
    rw [← hYm,sub_mulVec,mulVec_sub]
    abel
  refine le_trans ?_ (final_arithmetic hb hd (show e = 1/B^370 from rfl))
  refine add_le_add (nrm_upper_d (by positivity) ?_) (frob_upper_d (by positivity) ?_)
  · intro i
    change |(X *ᵥ x - m) i| ≤ _
    rw [hmean,Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add
      (hXY.vec hδ (fun j => (coord_le x j).trans hx) i) (hYY.vec (by norm_num) hm i))
  · intro i j
    change |(V*X - S) i j| ≤ _
    rw [hvar,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ B^20)]
    exact mul_le_mul_of_nonneg_left (hXY i j) (by positivity)

theorem restore_close {z : Raw d} (hb : 100 ≤ B) (hd : (d:ℝ) ≤ B)
    (hs : S.PosDef) (hz : passes B z)
    (h : D z.1 z.2 (VC.newMean B m S) (VC.newCov B S) ≤ 1/B^370) :
    D (restore B z).1 (restore B z).2 m S ≤ (B^300)⁻¹ := by
  have h0 : 0 < B := by linarith
  obtain ⟨_,hY,hW⟩ := true_inverse hs (by positivity : 0 < B^20)
  refine restored_distance (V := Matrix.of z.2) (C := S * Window.contraction (B^20) S)
    (x := z.1) (y := VC.newMean B m S) hb hd hz.1 h hz.2.2 hY ?_ ?_
  · rw [add_sub_cancel_left,smul_smul,mul_inv_cancel₀ (by positivity : B^20 ≠ 0),one_smul]
  · rw [VC.newMean,mulVec_mulVec,hW,one_mulVec]

private theorem size_bounds (hb : 100 ≤ B) (hd : (d:ℝ) ≤ B) :
    (d:ℝ)*(10*B) ≤ B^40 ∧ (d:ℝ)^2*(10*B) ≤ B^40 ∧
      (d:ℝ)^2*(10*B) ≤ B^20*(1/2) := by
  have h1 : 1 ≤ B := by linarith
  have h0 : 0 < B := by linarith
  have hh : (d:ℝ)^2*(10*B) ≤ B^20*(1/2) := by
    calc
      _ ≤ B^2*(10*B) := by gcongr
      _ ≤ B^4*(1/2) := by linarith [mul_le_mul_of_nonneg_right (show 20 ≤ B by linarith) (show 0 ≤ B^3 by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by norm_num)) (by norm_num)
  refine ⟨?_,hh.trans ?_,hh⟩
  · calc
      _ ≤ B*(B*B) := by gcongr; linarith
      _ = B^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by norm_num)
  · exact (mul_le_of_le_one_right (by positivity) (by norm_num)).trans
      (pow_le_pow_right₀ h1 (by norm_num))

private theorem abs_approx {a b : ℝ} (hB : 100 ≤ B) (ha : |a-b| ≤ 1/B^370)
    (h : |b| ≤ 8*B) : |a| ≤ 10*B := by
  have h1 : 1 ≤ B := by linarith
  have h0 : 0 < B := by linarith
  have he : 1/B^370 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ h1)
  have hab : |a| ≤ |a-b| + |b| := by simpa using abs_add_le (a-b) b
  linarith

/-- Every candidate within the statistical tolerance of a bounded
windowed component passes both size checks and the inverse check. -/
theorem near_passes {z : Raw d} (hb : 100 ≤ B) (hd : (d:ℝ) ≤ B)
    (hc : C.PosDef) (hy : nrm y^2 + C.trace ≤ 8*(d:ℝ))
    (hz : D z.1 z.2 y C ≤ 1/B^370) : passes B z := by
  have h0 : 0 < B := by linarith
  have htr : 0 ≤ C.trace := hc.posSemidef.trace_nonneg
  have htr' : C.trace ≤ 8*B := by linarith [sq_nonneg (nrm y)]
  have hm : nrm y ≤ 8*B := by nlinarith
  have hsym : Sym C := by
    intro i j
    simpa using hc.isHermitian.apply j i
  have hps : PSD C := by
    intro v
    change 0 ≤ v ⬝ᵥ (C *ᵥ v)
    simpa using hc.posSemidef.dotProduct_mulVec_nonneg v
  obtain ⟨h₁,h₂⟩ := coordinates (V := Matrix.of z.2) hz
  have hmean (i : Fin d) : |z.1 i| ≤ 10*B :=
    abs_approx hb (h₁ i) ((coord_le _ _).trans hm)
  have hvar : Entries (10*B) (Matrix.of z.2) := fun i j =>
    abs_approx hb (h₂ i j) ((abs_entry_le_trace hsym hps i j).trans htr')
  obtain ⟨hu,hv,hw⟩ := size_bounds hb hd
  exact ⟨(nrm_upper_d (by positivity) hmean).trans hu,
    (frob_upper_d (A := z.2) (by positivity) hvar).trans hv,
    hvar.passes (by positivity) (by positivity) hw⟩

theorem heavy_window {p : ℝ} (hb : 100 ≤ B) (hd : (d:ℝ) ≤ B)
    (hs : S.PosDef) (hp : 0 ≤ p) (hw : τ ≤ p)
    (hm : nrm m^2 + S.trace ≤ 8*(d:ℝ)) :
    τ/2 ≤ VC.newMass B p m S ∧
      nrm (VC.newMean B m S)^2 + (S * Window.contraction (B^20) S).trace ≤ 8*(d:ℝ) := by
  have h1 : 1 ≤ B := by linarith
  have h0 : 0 < B := by linarith
  have hlarge : 8*(d:ℝ) ≤ B^20 := by
    calc
      _ ≤ B * B := by gcongr; linarith
      _ = B^2 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by norm_num)
  rw [sq_dot] at hm
  obtain ⟨hl,hm'⟩ := Window.matrix_heavy hs (by positivity : 0 < B^20) m hm hlarge
  rw [VC.newMass,mul_assoc,sq_dot]
  refine ⟨?_,hm'⟩
  exact (show τ/2 ≤ p*(1/2) by linarith).trans (mul_le_mul_of_nonneg_left hl hp)

variable {L : Finset (Raw d)}

/-- One run of reconstruction followed by filtering and exact matrix window
removal. The input list can contain repeated candidates or nonsymmetric
estimates. No assumption of a well-conditioned original covariance is made. -/
theorem local_list {m : Fin k → VC.Point d} {S : Fin k → M d} {u : Fin k → ℝ}
    (hb : 100 ≤ B) (hd : (d:ℝ) ≤ B)
    (hs : ∀ i, (S i).PosDef) (hu : ∀ i, 0 ≤ u i)
    (hr : Direction.Represents (fun i => VC.newMean B (m i) (S i))
      (fun i => VC.newCov B (S i)) (fun i => VC.newMass B (u i) (m i) (S i)) B τ L) :
    Correct m S u B τ (recovered B L) := by
  classical
  constructor
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨hL,hpass⟩ := mem_filter.mp hy
    obtain ⟨i,hi,he⟩ := hr.sound y hL
    refine ⟨i,lt_of_le_of_ne (hu i) ?_,restore_close hb hd (hs i) hpass he⟩
    intro h
    simp [VC.newMass,← h] at hi
  · intro i hi hm
    obtain ⟨hw,hm'⟩ := heavy_window hb hd (hs i) (hu i) hi hm
    have h16 : nrm (VC.newMean B (m i) (S i))^2 + Lift.trace (VC.newCov B (S i)) ≤
        16*(Fintype.card (Fin d):ℝ) := by
      rw [Fintype.card_fin]
      exact hm'.trans (by linarith [Nat.cast_nonneg (α := ℝ) d])
    obtain ⟨y,hy,he⟩ := hr.covers i hw h16
    have h0 : 0 < B := by linarith
    have hc := (Window.contraction_spec (hs i) (by positivity : 0 < B^20)).2.1
    have hpass := near_passes hb hd hc hm' he
    exact ⟨restore B y,mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hpass⟩,rfl⟩,
      restore_close hb hd (hs i) hpass he⟩

#print axioms GMM.Unwindow.local_list

theorem restored_hermitian (h : V.IsHermitian) (hp : Lower 2 (left r V)) :
    (V * (left r V)⁻¹).IsHermitian := by
  by_cases hr : r = 0
  · simpa [hr,left] using h
  have hP : (left r V).IsHermitian := by
    change (left r V)ᴴ = left r V
    simp only [left,conjTranspose_sub,conjTranspose_one,conjTranspose_smul,star_trivial,h.eq]
  have hX : ((left r V)⁻¹)ᴴ = (left r V)⁻¹ := by
    rw [conjTranspose_nonsing_inv,hP.eq]
  rw [undo_product (Matrix.mul_nonsing_inv _ hp.unit) hr]
  change (r • ((left r V)⁻¹ - 1))ᴴ = _
  simp only [conjTranspose_sub,conjTranspose_one,conjTranspose_smul,star_trivial,hX]

theorem recovered_symm (h : ∀ z ∈ L, (Matrix.of z.2).IsHermitian) :
    ∀ z ∈ recovered B L, (Matrix.of z.2).IsHermitian := by
  classical
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  obtain ⟨hL,hpass⟩ := mem_filter.mp hy
  exact restored_hermitian (h y hL) hpass.2.2

theorem bisect_symm (k : ℕ) (B τ : ℝ) (g : VC.Point d) (F : VC.Point d → ℕ → ℝ)
    (O : (ℕ → ℝ) → Bisection.Box (Direction.Axes k) → Bool) :
    ∀ z ∈ Direction.bisectList k B τ g F O, (Matrix.of z.2).IsHermitian := by
  classical
  intro z hz
  obtain ⟨p,_,rfl⟩ := mem_image.mp hz
  apply Matrix.ext
  intro i j
  rw [conjTranspose_apply,star_trivial]
  exact estimateS_sym _ _ _ j i

#print axioms GMM.Unwindow.recovered_symm
#print axioms GMM.Unwindow.bisect_symm

end GMM.Unwindow
end
end PartUnwindow

