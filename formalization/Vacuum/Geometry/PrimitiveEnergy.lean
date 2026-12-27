module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A one-dimensional transport estimate on a single side of the front.
The weight can be singular or vanish at zero. The primitive need
not differentiate there and no weighted trace is supplied.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Primitive

open MeasureTheory Set Filter

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {a b σ C : ℝ} {f g : ℝ → V}

def energy (σ : ℝ) (g : ℝ → V) (t : ℝ) : ℝ := t^σ * ‖g t‖^2

omit [NormedSpace ℝ V] [CompleteSpace V] in
theorem energy_nonneg (σ : ℝ) (g : ℝ → V) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ energy σ g t := mul_nonneg (Real.rpow_nonneg ht _) (sq_nonneg _)

theorem young (σ u v : ℝ) {t : ℝ} (ht : 0 < t) (d : ℝ) :
    2*u*v*d ≤ u^2 * t^(-σ) + v^2 * (t^σ * d^2) := by
  have hp := Real.rpow_pos_of_pos ht σ
  rw [Real.rpow_neg ht.le]
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add,mul_left_comm (t^σ) (u^2),mul_inv_cancel₀ hp.ne']
  nlinarith only [sq_nonneg (u - v * t^σ * d)]

theorem weighted (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 < C)
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (hg : IntegrableOn g (Icc a b)) (he : IntegrableOn (energy σ g) (Icc a b))
    (hk : IntegrableOn (fun t : ℝ => t^(-σ)) (Icc a b))
    (hb : (∫ t in Icc a b, t^(-σ)) ≤ C) :
    ‖f b - f a‖^2 ≤ C * ∫ t in Icc a b, energy σ g t := by
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg)
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc] at ht
  let J := ∫ t in Icc a b, ‖g t‖
  have hu : ‖f b-f a‖ ≤ J := by
    rw [← ht]
    exact norm_integral_le_integral_norm _
  have hq : (∫ t in Icc a b, 2*J*C*‖g t‖) ≤
      ∫ t in Icc a b, J^2 * t^(-σ) + C^2 * energy σ g t := by
    apply integral_mono_ae (hg.norm.const_mul _) ((hk.const_mul _).add (he.const_mul _))
    have hzero : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae hzero] with t ht hne
    exact young σ J C (lt_of_le_of_ne (ha.trans ht.1) hne.symm) ‖g t‖
  rw [integral_const_mul,integral_add (hk.const_mul _) (he.const_mul _),
    integral_const_mul,integral_const_mul] at hq
  change 2*J*C*J ≤ _ at hq
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) hu 2)
  apply le_of_mul_le_mul_left _ hc
  linarith only [hq,mul_le_mul_of_nonneg_left hb (sq_nonneg J)]

end Vacuum.Geometry.Primitive
