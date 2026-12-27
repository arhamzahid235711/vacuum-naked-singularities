module

public import Vacuum.Fixed.JointSeries
public import Vacuum.Fixed.Geometric
public import Vacuum.Fixed.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independent consistency test for angular_solutions, 35af958

Take the scalar conformal logarithm −d on the sphere, where d is the
upper radius, and the identity relabelling. The inverse of
4 + 2 exp(2d) Δ is uniformly bounded on all even modes including
the mean. This gives a displacement for each trial vector. The exact
cut equation then has a quadratic returned expansion.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Vacuum.Fixed.AngularAudit
open Meridian Zonal

def slope (d : ℝ) := exp (2 * max d 0)

def denom (d : ℝ) (i : ℕ) := 4 - 2*slope d*eigen i
def multiplier (d : ℝ) (i : ℕ) := (1+eigen i) / denom d i

theorem denom_bound (d : ℝ) (i : ℕ) : 1+eigen i ≤ |denom d i| := by
  cases i with
  | zero => norm_num [denom]
  | succ i =>
    have he := six_le_eigen_succ i
    have hs : 1 ≤ slope d := Real.one_le_exp_iff.mpr (by linarith [le_max_right d 0])
    exact (le_abs_self (-(denom d (i+1)))).trans_eq (abs_neg _)
      |>.trans' (by unfold denom; nlinarith)

theorem denom_ne (d : ℝ) (i : ℕ) : denom d i ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (by linarith [eigen_nonneg i]) (denom_bound d i))

theorem multiplier_bound (d : ℝ) (i : ℕ) : |multiplier d i| ≤ 1 := by
  rw [multiplier,abs_div,abs_of_pos (by linarith [eigen_nonneg i] : 0 < 1 + eigen i)]
  exact div_le_one_of_le₀ (denom_bound d i) (abs_nonneg _)

def P (d : ℝ) : Coeff →L[ℝ] Coeff := diagonal (multiplier d) 1 zero_le_one (multiplier_bound d)

theorem P_bound (d : ℝ) (v : Coeff) : ‖P d v‖ ≤ ‖v‖ :=
  (norm_diag_le _ _ _ _ _).trans_eq (one_mul _)

theorem P_lower (d : ℝ) (v : Coeff) : P d (lower 0 v) = lower 0 (P d v) := by
  apply lp.ext
  funext i
  simp only [P,diagonal_apply,lower_apply]
  ring

theorem P_order (d : ℝ) (v : Coeff) (k i : ℕ) :
    denom d i * unweight (k+2) (P d v) i = unweight k v i := by
  rw [unweight_apply,unweight_apply,pow_add,freq_sq,P,diagonal_apply,multiplier]
  have he : 0 < 1+eigen i := by linarith [eigen_nonneg i]
  have hd := denom_ne d i
  have hf := freq_pos i
  field_simp

def W (k : ℕ) (d : ℝ) (x : Inputs) (j : ℕ) := series (k+2) j (P d x.2)
def lapW (k : ℕ) (d : ℝ) (x : Inputs) (t : ℝ) := lap t (W k d x 1 t) (W k d x 2 t)
def old (k : ℕ) (d : ℝ) (x : Inputs) (t : ℝ) :=
  4 * W k d x 0 t + (2 * slope d) * lapW k d x t

variable {k : ℕ} {d : ℝ} {v c : Coeff}

theorem W_high (k : ℕ) (d : ℝ) (v c : Coeff) (j : ℕ) :
    W k d (inputs v c) j = series (k+1+2) j (P d c) := by
  dsimp [W,inputs]
  rw [P_lower,← series_lower]

theorem W_lap (hk : 8 ≤ k) (d : ℝ) (x : Inputs) :
    Laplace (W k d x 0) (W k d x 1) (lapW k d x) := by
  have hp : ContinuousOn (W k d x 1) heights := series_cont (by omega) _
  have hq : ContinuousOn (W k d x 2) heights := series_cont (by omega) _
  have hh : ContinuousOn (lapW k d x) heights :=
    (radius_cont.mul hq).sub ((continuousOn_id.const_mul _).mul hp)
  refine ⟨series_cont (by omega) _,hp,hh,series_deriv (by omega) _,?_⟩
  intro t ht
  have hd : HasDerivAt (W k d x 1) (W k d x 2 t) t := series_deriv (by omega) _ _ ht
  convert (radius_deriv t).fun_mul hd using 1
  unfold lapW lap
  ring

theorem old_cont (hk : 8 ≤ k) (d : ℝ) (x : Inputs) : ContinuousOn (old k d x) heights :=
  ((W_lap hk d x).val.const_mul _).add ((W_lap hk d x).lap.const_mul _)

theorem old_rep (hk : 8 ≤ k) (d : ℝ) (v c : Coeff) :
    Represents (k+1) c (old k d (inputs v c)) := by
  have h := W_lap hk d (inputs v c)
  have hr : Represents (k+1+2) (P d c) (W k d (inputs v c) 0) := by
    rw [W_high]; exact series_represents (by omega) _
  intro i
  unfold old
  rw [moment_add (h.val.const_mul _) (h.lap.const_mul _),moment_scale,moment_scale,
    h.moment_eq,level_even,← hr i,← P_order d c (k+1) i]
  unfold denom
  ring

theorem old_even (hk : 8 ≤ k) (d : ℝ) (x : Inputs) : Invariant (old k d x) := by
  have h₀ : Reflects 1 (W k d x 0) := fun t ht => by
    rw [one_mul]; exact series_invariant _ _ _ ht
  have h₁ := h₀.derivative (W_lap hk d x).slope (W_lap hk d x).first
  have hd : ∀ u ∈ strip, HasDerivAt (W k d x 1) (W k d x 2 u) u := series_deriv (by omega) _
  have h₂ := h₁.derivative (show ContinuousOn (W k d x 2) heights from series_cont (by omega) _) hd
  intro t ht
  dsimp [old,lapW,lap,R]
  rw [h₀ t ht,h₁ t ht,h₂ t ht]
  ring

end Vacuum.Fixed.AngularAudit
