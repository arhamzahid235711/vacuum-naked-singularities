module

public import Vacuum.Fixed.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Detection of the emitted cut

All scalars are even and axisymmetric. The displacement d uses H²
weights, while the two expansion deviations from 2 use H^(k+1).
Only their difference enters (11). The coefficient estimate below
requires the geometric remainder bound in that equation.
-/

@[expose] public section
noncomputable section
namespace Vacuum.Fixed

/-- Convert a full scalar at order m to unweighted coefficients. -/
def unweight (m : ℕ) : Coeff →L[ℝ] Coeff :=
  diagonal (fun i ↦ (freq i ^ m)⁻¹) 1 zero_le_one fun i ↦ by
    rw [abs_of_pos (inv_pos.mpr (pow_pos (freq_pos _) _))]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_freq _))

@[simp] theorem unweight_apply (m : ℕ) (v : Coeff) (i : ℕ) :
    unweight m v i = (freq i ^ m)⁻¹ * v i := rfl

theorem unweight_injective (m : ℕ) : Function.Injective (unweight m) := by
  intro x y h
  apply lp.ext
  funext i
  exact mul_left_cancel₀ (inv_ne_zero (pow_pos (freq_pos i) m).ne')
    (congrArg (fun v : Coeff ↦ v i) h)

/-- The principal variation 2(Δ+2) in (11). -/
def cutLinear (d : Coeff) : Coeff := (2 : ℝ) • diagonal shift 2 (by norm_num) shift_upper d

theorem cutLinear_apply (d : Coeff) (i : ℕ) :
    cutLinear d i = 2 * ((2 - eigen i) * unweight 2 d i) := by
  change 2 * (shift i * d i) = _
  rw [shift, div_eq_mul_inv, mul_assoc, unweight_apply, freq_sq]

theorem cutLinear_lower (d : Coeff) : 8/7 * ‖d‖ ≤ ‖cutLinear d‖ := by
  have h : ‖(8/7 : ℝ) • d‖ ≤ ‖cutLinear d‖ := by
    apply lp.norm_mono (by norm_num)
    intro i
    change ‖8/7 * d i‖ ≤ ‖(2:ℝ) * (shift i * d i)‖
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 8/7),
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), Real.norm_eq_abs (shift i), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [shift_lower i]) (norm_nonneg _)
  rwa [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 8/7)] at h

/-- Estimate (11), with all its small coefficients in e. -/
def CutRemainder (k : ℕ) (c c' d : Coeff) (e : ℝ) : Prop :=
  ‖unweight (k+1) (c' - c) + cutLinear d‖ ≤ e * ‖d‖

namespace CutRemainder

variable {k : ℕ} {c c' d : Coeff} {e : ℝ}

theorem stability (h : CutRemainder k c c' d e) :
    (8/7 - e) * ‖d‖ ≤ ‖unweight (k+1) (c' - c)‖ := by
  have h₁ := norm_sub_le_of_le h (le_refl ‖unweight (k+1) (c' - c)‖)
  rw [add_sub_cancel_left] at h₁
  linarith [cutLinear_lower d]

/-- The constant mode is detected along with every higher even
degree. In particular the homothetic factor cannot drift. -/
theorem detect (h : CutRemainder k c c' d e) (hs : e < 8/7) :
    c' = c ↔ d = 0 := by
  constructor
  · intro he
    have hv := h.stability
    rw [he, sub_self, map_zero, norm_zero] at hv
    by_contra hd
    exact (mul_pos (sub_pos.mpr hs) (norm_pos_iff.mpr hd)).not_ge hv
  · intro hd
    subst d
    simp only [CutRemainder, cutLinear, map_zero, smul_zero, add_zero, norm_zero, mul_zero] at h
    have hz := norm_eq_zero.mp (h.antisymm (norm_nonneg _))
    exact sub_eq_zero.mp ((map_eq_zero_iff _ (unweight_injective _)).mp hz)

end CutRemainder
end Vacuum.Fixed
