module

public import Vacuum.Fixed.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Projected system in the true angular marking

The scalar operators use H^k coordinates. The input z represents the
mean-free round curl at order k+2. Thus the second row, which uses the
first curl, must be reweighted on its finite set of modes. The scalar
pullback from the marked chart to the conformal chart is composition
with Θ⁻¹. Only fixed smooth data and the finite-dimensional auxiliary
variable are composed with Θ⁻¹ in the system.
-/

@[expose] public section
noncomputable section
namespace Vacuum.Fixed

def roundA (z : Coeff) : Coeff := addMeanZero (lower 1 (lower 1 z))

/-- Remove the mean, retain the first n nonconstant even modes,
and change weights from order k to k+2. -/
def project (n : ℕ) (a : Coeff) : Band n :=
  fun i ↦ freq (i.val+1) ^ 2 * a (i.val+1)

@[simp] theorem project_roundA (n : ℕ) (z : Coeff) : project n (roundA z) = low n z := by
  funext i
  rw [project, roundA, addMeanZero_succ, lower_apply, lower_apply, pow_two, mul_assoc,
    mul_inv_cancel_left₀ (freq_pos _).ne', mul_inv_cancel_left₀ (freq_pos _).ne']
  rfl

theorem project_sub (n : ℕ) (x y : Coeff) :
    project n (x-y) = project n x - project n y := by
  funext i
  exact mul_sub _ _ _

theorem project_bound (n : ℕ) (x : Coeff) :
    ‖project n x‖ ≤ (1 + eigen n) * ‖x‖ := by
  have he := eigen_nonneg n
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [project, norm_mul, Real.norm_of_nonneg (sq_nonneg _), freq_sq]
  have h : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have hl : eigen (i.val+1) ≤ eigen n := by
    unfold eigen
    push_cast
    gcongr
  exact mul_le_mul (by linarith) (norm_coord _ _) (norm_nonneg _) (by positivity)

/-- A and B in GC-027c, and the scalar transport from marked to
conformal labels. No norm-continuity hypothesis on transport. -/
structure Charts where
  A : Coeff →ₗ[ℝ] Coeff
  B : Coeff →ₗ[ℝ] Coeff
  back : Coeff ≃ₗ[ℝ] Coeff

namespace Charts

variable {n : ℕ} (T : Charts)

/-- Left side of (14). -/
def rows (u : Unknown n) : Rows n :=
  (T.B u.1 - T.back (extend u.2), project n (T.back.symm (T.A u.1)))

/-- Right side of (14) for the round target z. -/
def rhs (n : ℕ) (z : Coeff) : Rows n :=
  (T.back (high (n+1) (roundB z)), low n z)

private theorem extend_sub (a b : Band n) : extend (a-b) = extend a - extend b := by
  apply lp.ext
  funext i
  change extend (a-b) i = extend a i - extend b i
  rw [extend_apply, extend_apply, extend_apply]
  split
  · rfl
  · simp

theorem rows_sub (u v : Unknown n) : T.rows (u-v) = T.rows u - T.rows v := by
  unfold rows
  rw [Prod.fst_sub, Prod.snd_sub, Prod.mk_sub_mk, map_sub, extend_sub, map_sub, map_sub,
    map_sub, project_sub, sub_sub_sub_comm]

/-- Actual low and high projections in the true marking. -/
def Prescribed (n : ℕ) (z x : Coeff) : Prop :=
  project n (T.back.symm (T.A x)) = low n z ∧
  high (n+1) (T.back.symm (T.B x)) = high (n+1) (roundB z)

/-- The enlarged system is equivalent to the target after dropping
the auxiliary scalar. No constraint on a transformed mean remains. -/
theorem rows_iff (x z : Coeff) :
    (∃ L : Band (n+1), T.rows (x,L) = T.rhs n z) ↔ T.Prescribed n z x := by
  constructor
  · rintro ⟨L, he⟩
    simp only [rows, rhs, Prod.mk.injEq] at he
    have hb := congrArg T.back.symm he.1
    rw [map_sub, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at hb
    refine ⟨he.2, ?_⟩
    have hh := congrArg (high (n+1)) hb
    have hhi (b : Coeff) : high (n+1) (high (n+1) b) = high (n+1) b := by
      change high (n+1) (b - extend (low (n+1) b)) = _
      rw [high_sub, high_extend, sub_zero]
    rw [high_sub, high_extend, sub_zero, hhi] at hh
    exact hh
  · rintro ⟨hl, hh⟩
    refine ⟨low (n+1) (T.back.symm (T.B x)), Prod.ext ?_ hl⟩
    have hb := congrArg T.back hh
    change T.back (T.back.symm (T.B x) - _) = _ at hb
    rw [map_sub, LinearEquiv.apply_symm_apply] at hb
    exact hb

end Charts

end Vacuum.Fixed
