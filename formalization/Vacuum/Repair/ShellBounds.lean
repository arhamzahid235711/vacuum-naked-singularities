module

public import Vacuum.Repair.Dyadic

/-!
# Estimates for the outer part of the Newton series

Each derivative falling on a shell costs one power of its radius.
Integrating the source singularity over an arbitrary translated ball
uses exactly the restriction d < 1.
-/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real

namespace Vacuum.Repair.Newton

variable {t r d a K B α : ℝ} {m : ℕ} {f g : Scalar}

def smallFactor (w : Word) : ℝ := shellPeak w * 27 * (π * 4 / 3)

def largeFactor (d : ℝ) (w : Word) : ℝ :=
  shellPeak w * ballConstant (d+2) * 3 ^ (1-d)

lemma smallFactor_nonneg (w : Word) : 0 ≤ smallFactor w := by
  have := shellPeak_nonneg w
  unfold smallFactor
  positivity

lemma largeFactor_nonneg (hd : d < 1) (w : Word) : 0 ≤ largeFactor d w := by
  have := shellPeak_nonneg w
  have := ballConstant_pos (show d+2 < 3 by linarith)
  unfold largeFactor
  positivity

lemma shell_integral (ht : 0 < t) (w : Word)
    (h : ∀ y : Space, ‖y‖ < 3*t → |g y| ≤ B) :
    |∫ y, jet w (shell t) y * g y| ≤ smallFactor w * t ^ (2 - (w.length:ℝ)) * B := by
  have hsub (y : Space) (hy : y ∉ ball (0:Space) (3*t)) :
      jet w (shell t) y * g y = 0 := by
    simp only [mem_ball, dist_zero_right, not_lt] at hy
    rw [shell_jet_exterior ht w y (by linarith), zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsub, ← Real.norm_eq_abs]
  have hn : 0 ≤ shellPeak w := shellPeak_nonneg w
  apply (norm_setIntegral_le_of_norm_le_const (C := shellPeak w *
    t^(-(1+(w.length:ℝ))) * B) measure_ball_lt_top ?_).trans
  · rw [ball_volume _ (by positivity)]
    have hh : (3*t)^3 = 27 * t^(3:ℝ) := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      norm_num
      ring
    rw [hh, show (2:ℝ)-w.length = -(1+(w.length:ℝ)) + 3 by ring, Real.rpow_add ht]
    unfold smallFactor
    exact le_of_eq (by ring)
  intro y hy
  rw [Real.norm_eq_abs, abs_mul]
  rw [mem_ball, dist_zero_right] at hy
  exact mul_le_mul (shell_jet_bound ht w y) (h y hy) (abs_nonneg _) (by positivity)

lemma whole_shell (ht : 0 < t) (ha : 0 < a) (hd : 0 < d) (hd' : d < 1)
    (hf : Weighted m α (d+2) a K f) (w : Word) (x : Space) :
    |jet w (conv (shell t) f) x| ≤ largeFactor d w * K * t ^ (-(d + (w.length:ℝ))) := by
  have hh : ∀ y : Space, |f y| ≤ K * radius a y ^ (-(d+2)) := by
    simpa using hf.bound [] (by simp)
  have hk := hf.nonneg
  have hn := shellPeak_nonneg w
  let C := shellPeak w * t ^ (-(1 + (w.length:ℝ))) * K
  have hC : 0 ≤ C := by unfold C; positivity
  have hsub (y : Space) (hy : y ∉ ball x (3*t)) :
      jet w (shell t) (x-y) * f y = 0 := by
    simp only [mem_ball, dist_comm y x, dist_eq_norm, not_lt] at hy
    rw [shell_jet_exterior ht w _ (by linarith), zero_mul]
  rw [jet_conv (shell_smooth _) (shell_compact ht) hf.regular.continuous, conv_swap,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hsub, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ y in ball x (3*t), C * radius a y ^ (-(d+2)) := by
      apply norm_integral_le_of_norm_le ((radius_integrableOn_ball ha _ _ _).const_mul _)
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, show C = _ from rfl, mul_assoc
        (shellPeak w * t ^ (-(1 + (w.length:ℝ)))) K]
      exact mul_le_mul (shell_jet_bound ht _ _) (hh y) (abs_nonneg _) (by positivity)
    _ ≤ C * (ballConstant (d+2) * (3*t) ^ (3-(d+2))) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (radius_ball ha (by linarith) (by linarith) (by positivity) _) hC
    _ = _ := by
      rw [show (3:ℝ)-(d+2)=1-d by ring, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) ht.le,
        show -(d+(w.length:ℝ)) = -(1+(w.length:ℝ)) + (1-d) by ring, Real.rpow_add ht]
      unfold largeFactor C
      ring

end Vacuum.Repair.Newton
