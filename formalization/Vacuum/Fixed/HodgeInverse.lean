module

public import Vacuum.Fixed.Reconstruction
public import Vacuum.Fixed.AxialData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inversion of the round curl on the full high-order ball

Take the potential with zero mean and Δψ equal to the given curl.
Its ordinary height derivative b is the coefficient of ∂a. At
k ≥ 7 the synthesized potential has four height derivatives in
the open interval and all four extend continuously to the poles.
-/

@[expose] public section
noncomputable section
open Real Set
namespace Vacuum.Fixed.Zonal

def inverseWeight (i : ℕ) := -(1+eigen (i+1)) / eigen (i+1)

theorem inverseWeight_bound (i : ℕ) : |inverseWeight i| ≤ 7/6 := by
  have h := six_le_eigen_succ i
  have he : 0 < eigen (i+1) := by linarith
  rw [inverseWeight,abs_div,abs_neg,abs_of_pos (by positivity),abs_of_pos he,div_le_iff₀ he]
  linarith

def potential (x : Coeff) :=
  addMeanZero (diagonal inverseWeight (7/6) (by norm_num) inverseWeight_bound x)

theorem potential_bound (x : Coeff) : ‖potential x‖ ≤ 7/6 * ‖x‖ := by
  rw [potential,norm_addMeanZero]
  exact norm_diag_le _ _ _ _ _

theorem potential_eq (m : ℕ) (x : Coeff) (i : ℕ) :
    -level (2*i) * unweight (m+2) (potential x) i = unweight m (addMeanZero x) i := by
  rw [level_even,unweight_apply,unweight_apply,pow_add,freq_sq]
  cases i with
  | zero => simp
  | succ i =>
    rw [potential,addMeanZero_succ,diagonal_apply,addMeanZero_succ,inverseWeight]
    have he : 0 < eigen (i+1) := by linarith [six_le_eigen_succ i]
    have hf := freq_pos (i+1)
    field_simp

/-- The four slots b, ∂t b, ∂²t b and ∂³t b. -/
def synthTwist (k : ℕ) (x : Coeff) : Twist where
  b := series (k+4) 1 (potential x)
  b₁ := series (k+4) 2 (potential x)
  b₂ := series (k+4) 3 (potential x)
  b₃ := series (k+4) 4 (potential x)

variable {k : ℕ}

theorem synth_regular (hk : 7 ≤ k) (x : Coeff) : (synthTwist k x).Regular := by
  unfold synthTwist
  exact ⟨series_cont (by omega) _,series_cont (by omega) _,series_cont (by omega) _,
    series_cont (by omega) _,series_deriv (by omega) _,series_deriv (by omega) _,
    series_deriv (by omega) _⟩

theorem synth_odd (hk : 7 ≤ k) (x : Coeff) : (synthTwist k x).Odd := by
  have hi : Reflects 1 (series (k+4) 0 (potential x)) :=
    fun _ ht => by rw [one_mul]; exact series_invariant _ _ _ ht
  exact hi.derivative (synth_regular hk x).val
    (series_deriv (j := 0) (by omega) _)

theorem synth_potential (hk : 7 ≤ k) (x : Coeff) :
    Laplace (series (k+4) 0 (potential x)) (synthTwist k x).b (synthTwist k x).A := by
  have h := synth_regular hk x
  exact ⟨series_cont (by omega) _,h.val,h.a_cont,series_deriv (by omega) _,h.curl⟩

/-- Every high-order input to the linearized curl has a genuine
regular field, with exactly the prescribed weighted spectrum. -/
theorem synth_target (hk : 7 ≤ k) (x : Coeff) : Target k x (synthTwist k x) := by
  refine ⟨synth_regular hk x,synth_odd hk x,?_⟩
  intro i
  rw [(synth_potential hk x).moment_eq,← series_represents (m := k+4) (by omega) (potential x) i]
  exact (potential_eq (k+2) x i).symm

theorem synth_vector (hk : 7 ≤ k) (x : Coeff) :
    VectorRepresents (k+3) (fromCurl x) (synthTwist k x).b :=
  (synth_regular hk x).fromCurl_iff.mp (synth_target hk x).curl

theorem vector_exists (hk : 7 ≤ k) (v : Coeff) :
    ∃ z : Twist, z.Regular ∧ z.Odd ∧ VectorRepresents (k+3) v z.b := by
  refine ⟨synthTwist k (toCurl v),synth_regular hk _,synth_odd hk _,?_⟩
  simpa only [leftCurl] using synth_vector hk (toCurl v)

theorem Target.recover {x : Coeff} {z : Twist} (h : Target k x z) (hk : 7 ≤ k) :
    EqOn z.b (synthTwist k x).b heights :=
  twist_unique h.regular (synth_regular hk _) h.odd (synth_odd hk _) h.curl (synth_target hk _).curl

end Vacuum.Fixed.Zonal
