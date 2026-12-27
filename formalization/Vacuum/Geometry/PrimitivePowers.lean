module

public import Vacuum.Geometry.PrimitiveCurve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Exact exponents of the two singular primitive estimates on each
signed half. In the incoming estimate the two comparison points
must both be on the same open side. In the outgoing estimate the
trace is subtracted at the actual null front.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Primitive

open MeasureTheory Set Filter Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {a b R σ : ℝ} {f g : ℝ → V}

theorem power_integrable (ha : 0 < a ∨ 0 ≤ σ) :
    IntegrableOn (fun t : ℝ => t^σ) (Icc a b) := by
  have h : ContinuousOn (fun t : ℝ => t^σ) (Icc a b) :=
    continuousOn_id.rpow_const fun _ ht =>
      ha.imp (fun hh => (lt_of_lt_of_le hh ht.1).ne') id
  exact h.integrableOn_compact isCompact_Icc

theorem kernel_incoming (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in Icc a b, t^(-(4/3:ℝ))) ≤ 3*a^(-(1/3:ℝ)) := by
  have hn : 0 ∉ uIcc a b := by rw [uIcc_of_le hab]; exact fun ht => ha.not_ge ht.1
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
    integral_rpow (.inr ⟨by norm_num,hn⟩),show -(4/3:ℝ)+1 = -(1/3) by norm_num]
  linarith only [rpow_nonneg (ha.le.trans hab) (-(1/3:ℝ))]

theorem kernel_outgoing (hb : 0 ≤ b) :
    (∫ t in Icc 0 b, t^(-(-(1/2:ℝ)))) = 2/3 * b^(3/2:ℝ) := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb,
    integral_rpow (.inl (by norm_num)),show -(-(1/2:ℝ))+1 = 3/2 by norm_num,
    Real.zero_rpow (by norm_num)]
  ring

namespace Curve
variable (h : Curve R f g)
include h

theorem incoming (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ R)
    (he : IntegrableOn (energy (4/3) g) (Icc 0 R)) :
    a^(1/3:ℝ) * ‖f b - f a‖^2 ≤ 3 * total R (4/3) g := by
  have hf : ContinuousOn f (Icc a b) :=
    h.field.mono fun _ ht => ⟨ha.trans_le ht.1,ht.2.trans hb⟩
  have hp := rpow_pos_of_pos ha (1/3:ℝ)
  have hc : 0 < 3*a^(-(1/3:ℝ)) := mul_pos (by norm_num) (rpow_pos_of_pos ha _)
  have hd := h.comparison ha.le hb hab hc hf he (power_integrable (.inl ha))
    (kernel_incoming ha hab)
  rw [rpow_neg ha.le] at hd
  refine (mul_le_mul_of_nonneg_left hd hp.le).trans_eq ?_
  field_simp

theorem outgoing (hb : 0 < b) (hr : b ≤ R) (hf : ContinuousOn f (Icc 0 R))
    (he : IntegrableOn (energy (-(1/2)) g) (Icc 0 R)) :
    b^(-(3/2:ℝ)) * ‖f b - f 0‖^2 ≤ 2/3 * total R (-(1/2)) g := by
  have hp := rpow_pos_of_pos hb (3/2:ℝ)
  have hc : 0 < 2/3 * b^(3/2:ℝ) := mul_pos (by norm_num) hp
  have hd := h.comparison le_rfl hr hb.le hc (hf.mono (Icc_subset_Icc le_rfl hr)) he
    (power_integrable (.inr (by norm_num))) (kernel_outgoing hb.le).le
  rw [rpow_neg hb.le]
  refine (mul_le_mul_of_nonneg_left hd (inv_pos.mpr hp).le).trans_eq ?_
  field_simp

theorem ordinary (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ R)
    (hf : ContinuousOn f (Icc a b)) (he : IntegrableOn (energy 0 g) (Icc 0 R)) :
    ‖f b - f a‖^2 ≤ (b-a) * total R 0 g := by
  rcases hab.eq_or_lt with heq|hlt
  · simp [heq]
  apply h.comparison ha hb hab (sub_pos.mpr hlt) hf he (power_integrable (.inr (by simp)))
  simp [Real.volume_real_Icc_of_le hab]

end Curve
end Vacuum.Geometry.Primitive
