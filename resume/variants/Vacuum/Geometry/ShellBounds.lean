module

public import Vacuum.Geometry.ShellWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Elementary bounds for the fractional weights. The transition cost is
absorbed using |s|^(4/3) ≤ |s|, without any derivative estimate on a
ratio that degenerates at the front.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Shell

open Real

variable {s : ℝ}

namespace Band

theorem pos (h : Band s) : 0 < |s| := abs_pos.mpr h.ne

theorem unit (h : Band s) : |s| ≤ 1 := by linarith [h.upper]

theorem sq_upper (h : Band s) : s^2 ≤ 1/9 := by nlinarith [h.upper,sq_abs s,abs_nonneg s]

theorem strong (h : Band s) : 1 ≤ singular s :=
  one_le_rpow_of_pos_of_le_one_of_nonpos h.pos h.unit (by norm_num)

theorem weak (h : Band s) : |s| * singular s ≤ 1 := by
  rw [singular,mul_comm,← rpow_add_one h.pos.ne']
  exact rpow_le_one h.pos.le h.unit (by norm_num)

theorem H_range (h : Band s) : 31/32 ≤ H s ∧ H s ≤ 33/32 := by
  have he : |s * singular s| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (by linarith [h.strong] : 0 ≤ singular s)]
    exact h.weak
  unfold H
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]

theorem multiplierL (h : Band s) : -H s - s*dH s ≤ -61/64 := by
  have he : s * singular s ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_abs_self s) (by linarith [h.strong])).trans h.weak
  unfold dH
  linarith [h.H_range.1]

theorem pow_nonneg (s : ℝ) : 0 ≤ power s := rpow_nonneg (abs_nonneg _) _

theorem pow_upper (h : Band s) : power s ≤ |s| := by
  rw [power_factor h.ne]
  exact mul_le_of_le_one_left h.pos.le (rpow_le_one h.pos.le h.unit (by norm_num))

theorem sq_lower (h : Band s) : s^2 ≤ power s := by
  rw [← sq_abs, ← rpow_natCast]
  exact rpow_le_rpow_of_exponent_ge h.pos h.unit (by norm_num)

theorem pow_deriv_bound (h : Band s) : |dPower s| ≤ 4/3 := by
  have hp := rpow_le_one h.pos.le h.unit (by norm_num : (0:ℝ) ≤ 1/3)
  rw [dPower,abs_mul,abs_mul,side_unit,one_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 4/3),abs_of_pos (rpow_pos_of_pos h.pos _)]
  exact mul_le_of_le_one_right (by norm_num) hp

theorem polar_ratio (h : Band s) {ρ : ℝ} (hr : (1-s)*ρ=1) : 0 < ρ ∧ ρ ≤ 3/2 := by
  have hu := le_trans (le_abs_self s) h.upper
  have hp : 0 < 1-s := by linarith
  have he := (eq_div_iff hp.ne').mpr (show ρ*(1-s)=1 by rw [mul_comm,hr])
  rw [he]
  exact ⟨by positivity,(div_le_iff₀ hp).mpr (by linarith)⟩

end Band

namespace Cutoff

variable (C : Cutoff)

theorem bump_range (s : ℝ) : 0 ≤ C.bump s ∧ C.bump s ≤ C.μ :=
  ⟨mul_nonneg C.size.1.le (C.range s).1,
    mul_le_of_le_one_right C.size.1.le (C.range s).2⟩

theorem inc_ge (s : ℝ) : 0 ≤ C.increment s :=
  mul_nonneg (C.bump_range s).1 (Band.pow_nonneg s)

theorem inc_bound (h : Band s) : C.increment s ≤ 1/65536 :=
  (mul_le_of_le_one_right (C.bump_range s).1 (h.pow_upper.trans h.unit)).trans
    ((C.bump_range s).2.trans C.size.2)

theorem inc_weight (s : ℝ) : C.increment s ≤ power s :=
  mul_le_of_le_one_left (Band.pow_nonneg s) (by linarith [(C.bump_range s).2,C.size.2])

theorem gain (h : Band s) : C.μ * power s ≤ s^2+C.increment s := by
  by_cases he : |s| ≤ 1/16
  · rw [increment,bump,C.plateau _ he,mul_one]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · have hs : (1:ℝ)/256 ≤ s^2 := by nlinarith [sq_abs s,abs_nonneg s]
    have hp := mul_le_of_le_one_right C.size.1.le (h.pow_upper.trans h.unit)
    linarith [C.inc_ge s,C.size.2]

theorem slope_bound (h : Band s) : |C.derivative s| ≤ 1/16384 := by
  have h₁ : |C.μ * deriv C.χ s * power s| ≤ 1/65536 := by
    rw [abs_mul,abs_mul,abs_of_nonneg C.size.1.le,abs_of_nonneg (Band.pow_nonneg s)]
    exact (mul_le_of_le_one_right (mul_nonneg C.size.1.le (abs_nonneg _))
      (h.pow_upper.trans h.unit)).trans (C.slope s h.unit)
  have h₂ : |C.bump s*dPower s| ≤ (1/65536)*(4/3) := by
    rw [abs_mul,abs_of_nonneg (C.bump_range s).1]
    exact mul_le_mul ((C.bump_range s).2.trans C.size.2) h.pow_deriv_bound (abs_nonneg _)
      (by norm_num)
  exact (abs_add_le _ _).trans (by linarith)

/-- The smooth fractional derivative contributes 4d/3 to sD′.
The signed cutoff derivative has an extra power of |s|. -/
theorem transition (h : Band s) :
    |s*C.derivative s-(4/3)*C.increment s| ≤ (1/65536)*s^2 := by
  have he : s*C.derivative s-(4/3)*C.increment s =
      (C.μ * deriv C.χ s) * (s * power s) := by
    unfold derivative increment
    linear_combination C.bump s * scale_power h.ne
  rw [he,abs_mul,abs_mul,abs_of_nonneg C.size.1.le,abs_mul,abs_of_nonneg (Band.pow_nonneg s)]
  apply mul_le_mul (C.slope s h.unit) _ (mul_nonneg h.pos.le (Band.pow_nonneg _)) (by norm_num)
  exact (mul_le_mul_of_nonneg_left h.pow_upper h.pos.le).trans_eq (by rw [← sq,sq_abs])

theorem L_bound (h : Band s) :
    2*C.increment s-s*C.derivative s ≤ (3/4)*(s^2+C.increment s) := by
  linarith [(abs_le.mp (C.transition h)).1,C.inc_ge s,sq_nonneg s]

theorem N_bound (h : Band s) {ρ : ℝ} (hr : (1-s)*ρ=1) :
    C.derivative s+6*ρ*C.increment s ≤ 1/4096 := by
  have hn : C.derivative s ≤ 1/16384 := (le_abs_self _).trans (C.slope_bound h)
  nlinarith [(h.polar_ratio hr).2,C.inc_bound h,C.inc_ge s]

end Cutoff
end Vacuum.Geometry.Spin.Shell
