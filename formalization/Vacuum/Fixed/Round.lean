module

public import Vacuum.Fixed.Bands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exact round inverse in GC-027c

Write n = ⌊ℓ₀/2⌋. The variable is the round curl h at order k+2
paired with a scalar L in degrees 0,2,...,2n at order k. The target
is one unrestricted scalar at order k and a mean-free low band.
The round operator has rows (Δ+2)h − L and the low part of h.
-/

@[expose] public section
noncomputable section
namespace Vacuum.Fixed

abbrev Unknown (n : ℕ) := Coeff × Band (n+1)
abbrev Rows (n : ℕ) := Coeff × Band n

/-- The multiplier (Δ+2) on the mean-free round curl. -/
def roundB (x : Coeff) : Coeff :=
  addMeanZero (diagonal (fun i ↦ shift (i+1)) 2 (by norm_num)
    (fun i ↦ shift_upper (i+1)) x)

@[simp] theorem roundB_zero (x : Coeff) : roundB x 0 = 0 := rfl

@[simp] theorem roundB_succ (x : Coeff) (i : ℕ) :
    roundB x (i+1) = shift (i+1) * x i := rfl

theorem roundB_bound (x : Coeff) : ‖roundB x‖ ≤ 2 * ‖x‖ := by
  rw [roundB, norm_addMeanZero]
  exact norm_diag_le _ _ _ _ _

theorem roundB_add (x y : Coeff) : roundB (x + y) = roundB x + roundB y := by
  apply lp.ext
  funext i
  cases i with
  | zero => exact (add_zero (0 : ℝ)).symm
  | succ i => exact mul_add _ _ _

theorem roundB_smul (a : ℝ) (x : Coeff) : roundB (a • x) = a • roundB x := by
  apply lp.ext
  funext i
  cases i with
  | zero => exact (mul_zero a).symm
  | succ i => exact mul_left_comm _ _ _

variable {n : ℕ}

def roundRows (u : Unknown n) : Rows n := (roundB u.1 - extend u.2, low n u.1)

/-- Solve the second row on low modes, the first on high modes. -/
def solveCurl (y : Rows n) : Coeff :=
  extend y.2 +
    diagonal (fun i ↦ (shift (i+1))⁻¹) (7/4) (by norm_num)
      (fun i ↦ shift_inv_bound (i+1)) (high n (dropMean y.1))

theorem solveCurl_apply (y : Rows n) (i : ℕ) :
    solveCurl y i = if h : i < n then y.2 ⟨i, h⟩ else (shift (i+1))⁻¹ * y.1 (i+1) := by
  change extend y.2 i + (shift (i+1))⁻¹ * high n (dropMean y.1) i = _
  rw [extend_apply, high_apply, dropMean_apply]
  split <;> simp

/-- L absorbs the entire low projection of the first equation,
including the round mean of the given datum. -/
def roundSolve (y : Rows n) : Unknown n :=
  (solveCurl y, low (n+1) (roundB (solveCurl y) - y.1))

theorem round_right (y : Rows n) : roundRows (roundSolve y) = y := by
  apply Prod.ext
  · apply lp.ext
    funext i
    change roundB (solveCurl y) i -
      extend (low (n+1) (roundB (solveCurl y) - y.1)) i = y.1 i
    rw [extend_apply]
    split
    next h =>
      change roundB (solveCurl y) i - (roundB (solveCurl y) i - y.1 i) = _
      abel
    next h =>
      cases i with
      | zero => exact False.elim (h (Nat.zero_lt_succ n))
      | succ i =>
        rw [sub_zero, roundB_succ, solveCurl_apply, dite_eq_right (by omega : ¬i < n),
          mul_inv_cancel_left₀ (shift_nonzero _)]
  · funext i
    change solveCurl y i.val = _
    rw [solveCurl_apply, dite_eq_left i.isLt]

theorem solveCurl_round (u : Unknown n) : solveCurl (roundRows u) = u.1 := by
  apply lp.ext
  funext i
  rw [solveCurl_apply]
  split
  · rfl
  next h =>
    change (shift (i+1))⁻¹ * (roundB u.1 (i+1) - extend u.2 (i+1)) = _
    rw [extend_apply, dite_eq_right (by omega : ¬i+1 < n+1), sub_zero, roundB_succ,
      inv_mul_cancel_left₀ (shift_nonzero _)]

theorem round_left (u : Unknown n) : roundSolve (roundRows u) = u := by
  unfold roundSolve
  rw [solveCurl_round]
  change (u.1, low (n+1) (roundB u.1 - (roundB u.1 - extend u.2))) = _
  rw [sub_sub_cancel, low_extend]

theorem solveCurl_bound (y : Rows n) : ‖solveCurl y‖ ≤ (n + 7/4 : ℝ) * ‖y‖ := by
  have h : ‖high n (dropMean y.1)‖ ≤ ‖y‖ :=
    (high_bound _ _).trans ((dropMean_bound _).trans (norm_fst_le y))
  unfold solveCurl
  apply (norm_add_le _ _).trans
  rw [add_mul]
  exact add_le_add ((extend_bound y.2).trans
    (mul_le_mul_of_nonneg_left (norm_snd_le y) (by positivity)))
    ((norm_diag_le _ _ _ _ _).trans (mul_le_mul_of_nonneg_left h (by norm_num)))

/-- A convenient common inverse bound, uniform in the order k. -/
def invBound (n : ℕ) : ℝ := 2 * (n : ℝ) + 5

theorem invBound_pos (n : ℕ) : 0 < invBound n := by unfold invBound; positivity

theorem roundSolve_bound (y : Rows n) : ‖roundSolve y‖ ≤ invBound n * ‖y‖ := by
  rw [Prod.norm_def, max_le_iff]
  have hx := solveCurl_bound y
  have h := (low_bound (n+1) (roundB (solveCurl y) - y.1)).trans
    (norm_sub_le_of_le (roundB_bound _) (norm_fst_le y))
  unfold roundSolve invBound
  dsimp only
  constructor <;> nlinarith [norm_nonneg y, Nat.cast_nonneg (α := ℝ) n]

theorem roundRows_bound (u : Unknown n) : ‖roundRows u‖ ≤ (n + 3 : ℝ) * ‖u‖ := by
  rw [Prod.norm_def, max_le_iff]
  constructor
  · apply (norm_sub_le_of_le (roundB_bound u.1) (extend_bound u.2)).trans
    push_cast
    nlinarith [norm_fst_le u, norm_snd_le u, Nat.cast_nonneg (α := ℝ) n]
  · exact ((low_bound n u.1).trans (norm_fst_le u)).trans
      (le_mul_of_one_le_left (norm_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n]))

/-- The unscaled twist and auxiliary field for the round chart. -/
def roundSeed (n : ℕ) (z : Coeff) : Unknown n :=
  (z, low (n+1) (roundB z))

theorem roundSeed_bound (n : ℕ) (z : Coeff) : ‖roundSeed n z‖ ≤ 2 * ‖z‖ := by
  rw [Prod.norm_def, max_le_iff]
  exact ⟨by change ‖z‖ ≤ _; linarith [norm_nonneg z],
    (low_bound _ _).trans (roundB_bound z)⟩

theorem roundRows_seed (n : ℕ) (z : Coeff) :
    roundRows (roundSeed n z) = (high (n+1) (roundB z), low n z) := rfl

private theorem extend_add (a b : Band n) : extend (a + b) = extend a + extend b := by
  apply lp.ext
  funext i
  change extend (a + b) i = extend a i + extend b i
  rw [extend_apply, extend_apply, extend_apply]
  split
  · rfl
  · simp

private theorem extend_smul (c : ℝ) (a : Band n) : extend (c • a) = c • extend a := by
  apply lp.ext
  funext i
  change extend (c • a) i = c * extend a i
  rw [extend_apply, extend_apply]
  split
  · rfl
  · simp

/-- The round isomorphism of GC-027c. -/
def roundIso (n : ℕ) : Unknown n ≃L[ℝ] Rows n :=
  let e : Unknown n ≃ₗ[ℝ] Rows n :=
    { toFun := roundRows
      invFun := roundSolve
      left_inv := round_left
      right_inv := round_right
      map_add' := fun x y ↦ by
        apply Prod.ext
        · change roundB (x.1 + y.1) - extend (x.2 + y.2) =
            (roundB x.1 - extend x.2) + (roundB y.1 - extend y.2)
          rw [roundB_add, extend_add]
          abel
        · rfl
      map_smul' := fun a x ↦ by
        apply Prod.ext
        · change roundB (a • x.1) - extend (a • x.2) = a • (roundB x.1 - extend x.2)
          rw [roundB_smul, extend_smul, smul_sub]
        · rfl }
  e.toContinuousLinearEquivOfBounds (n + 3) (invBound n) roundRows_bound roundSolve_bound

@[simp] theorem roundIso_apply (u : Unknown n) : roundIso n u = roundRows u := rfl

@[simp] theorem roundIso_symm_apply (y : Rows n) : (roundIso n).symm y = roundSolve y := rfl

end Vacuum.Fixed
