module

public import Vacuum.Geometry.MixedArithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A primitive across the full signed interval. The integrable
reciprocal weight |u/v|^(-5/6) permits one singular factor in
a differentiated angular product with the other factor in the
ordinary spacetime volume norm.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory Set Filter Complex

def crossFactor := 1 + 2 * kernelMass

theorem cross_pos : 0 < crossFactor := by
  unfold crossFactor
  linarith [kernelMass_nonneg]

variable {a b : ℝ} {f g : ℝ → ℂ} {G : ℝ → ℝ}

theorem cross_primitive (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (hg : IntegrableOn g (Icc a b)) (hi : Integrable G volume) (hn : ∀ t, 0 ≤ G t)
    (he : ∀ t ∈ Icc a b, t ≠ 0 → ∀ d : ℝ,
      2*d*crossFactor*‖g t‖ ≤ d^2 * (2*kernel t) + crossFactor^2 * G t) :
    ‖f b-f a‖^2 ≤ crossFactor * ∫ t, G t := by
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg)
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc] at ht
  let J := ∫ t in Icc a b, ‖g t‖
  have hu : ‖f b - f a‖ ≤ J := by rw [← ht]; exact norm_integral_le_integral_norm _
  let H (t : ℝ) := J^2 * (2*kernel t) + crossFactor^2 * G t
  have hh : Integrable H volume := ((kernel_finite.const_mul 2).const_mul _).fun_add (hi.const_mul _)
  have hq : (∫ t in Icc a b, 2*J*crossFactor*‖g t‖) ≤ ∫ t, H t := by
    refine le_trans ?_ (integral_mono_measure (Measure.restrict_le_self (s:=Icc a b)) ?_ hh)
    · apply integral_mono_ae (hg.norm.const_mul _) hh.integrableOn
      have hzero : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hzero] with t h ht
      exact he t h ht J
    · exact Eventually.of_forall fun t => add_nonneg
        (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (kernel_nonneg _)))
        (mul_nonneg (sq_nonneg _) (hn _))
  unfold H at hq
  rw [integral_const_mul,integral_add ((kernel_finite.const_mul _).const_mul _)
    (hi.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul] at hq
  change 2*J*crossFactor*J ≤ J^2 * (2*kernelMass) + crossFactor^2 * (∫ t, G t) at hq
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) hu 2)
  apply le_of_mul_le_mul_left _ cross_pos
  have hc : 2*kernelMass ≤ crossFactor := by unfold crossFactor; linarith
  linarith only [hq,mul_le_mul_of_nonneg_left hc (sq_nonneg J)]

theorem cross_young {x : Vec} (hx : Annular x) (d g G : ℝ)
    (h : mag (5/6) x * g^2 ≤ G) :
    2*d*crossFactor*g ≤ d^2 * (2*kernel (x 0)) + crossFactor^2 * G :=
  (Primitive.young (5/6) d crossFactor hx.band.pos g).trans
    (add_le_add (mul_le_mul_of_nonneg_left hx.kernel_le (sq_nonneg _))
      (mul_le_mul_of_nonneg_left h (sq_nonneg _)))

end Vacuum.Geometry.Spin.Spherical.Calc
