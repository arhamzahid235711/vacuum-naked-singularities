module

public import Vacuum.Repair.Scaling

/-!
# Smooth dyadic pieces of the inverse Laplacian
-/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real
namespace Vacuum.Repair.Newton

def trunc (t : ℝ) : Scalar := dilate t⁻¹ t⁻¹ fundamental
def mass (t : ℝ) : Scalar := dilate t⁻¹ (t⁻¹^3) source
def shell (t : ℝ) : Scalar := trunc t - trunc (2*t)

variable {t : ℝ} {x : Space}

lemma trunc_smooth (t : ℝ) : ContDiff ℝ ∞ (trunc t) :=
  dilate_smooth fundamental_smooth _ _

lemma mass_smooth (t : ℝ) : ContDiff ℝ ∞ (mass t) :=
  dilate_smooth source_smooth _ _

lemma shell_smooth (t : ℝ) : ContDiff ℝ ∞ (shell t) :=
  (trunc_smooth _).sub (trunc_smooth _)

lemma trunc_outer (ht : 0 < t) (hx : t ≤ ‖x‖) : trunc t x = kernel x := by
  change t⁻¹ * fundamental (t⁻¹ • x) = _
  rw [fundamental_outer (by rw [inverse_norm ht]; exact (one_le_div ht).mpr hx)]
  unfold kernel
  rw [inverse_norm ht, inv_div, ← div_eq_mul_inv]
  field_simp

lemma trunc_bound (ht : 0 < t) (x : Space) :
    |trunc t x| ≤ normalization * ‖x‖⁻¹ := by
  change |t⁻¹ * fundamental (t⁻¹ • x)| ≤ _
  rw [abs_mul, abs_of_pos (by positivity : 0 < t⁻¹)]
  apply (mul_le_mul_of_nonneg_left (fundamental_bound _) (by positivity : 0 ≤ t⁻¹)).trans
  rw [inverse_norm ht, inv_div, div_eq_mul_inv]
  apply le_of_eq
  field_simp

lemma mass_exterior (ht : 0 < t) (x : Space) (hx : t < ‖x‖) : mass t x = 0 := by
  unfold mass dilate
  rw [source_exterior _ (by rw [inverse_norm ht]; exact (one_lt_div ht).mpr hx), mul_zero]

lemma shell_exterior (ht : 0 < t) (x : Space) (hx : 2*t < ‖x‖) : shell t x = 0 := by
  unfold shell
  rw [Pi.sub_apply, trunc_outer ht (by linarith), trunc_outer (by positivity) hx.le, sub_self]

lemma mass_compact (ht : 0 < t) : HasCompactSupport (mass t) :=
  compact_of_exterior (mass_exterior ht)

lemma shell_compact (ht : 0 < t) : HasCompactSupport (shell t) :=
  compact_of_exterior (shell_exterior ht)

lemma lap_trunc (t : ℝ) : lap (trunc t) = mass t := by
  rw [trunc, lap_dilate fundamental_smooth]
  simp only [mass, source, pow_succ, pow_zero, one_mul]

lemma lap_shell (t : ℝ) : lap (shell t) = mass t - mass (2*t) := by
  rw [shell, lap_sub (trunc_smooth _) (trunc_smooth _), lap_trunc, lap_trunc]

lemma mass_one (ht : 0 < t) : (∫ x, mass t x) = 1 := by
  rw [mass, dilate_integral ht, source_mass]
  field_simp

lemma shell_scale (t : ℝ) : shell t = dilate t⁻¹ t⁻¹ (shell 1) := by
  simp only [shell, trunc, dilate_sub, dilate_dilate, inv_one, one_mul, mul_one, mul_inv_rev]
  rw [mul_comm (2:ℝ)⁻¹ t⁻¹]

def shellPeak (w : Word) : ℝ := peak (jet w (shell 1))

lemma shellPeak_nonneg (w : Word) : 0 ≤ shellPeak w :=
  peak_nonneg (jet_smooth (shell_smooth 1) w).continuous
    (jet_compact (shell_compact one_pos) w)

lemma shell_jet_exterior (ht : 0 < t) (w : Word) (x : Space) (hx : 2*t < ‖x‖) :
    jet w (shell t) x = 0 :=
  jet_outside (shell_exterior ht) w hx

lemma shell_jet_bound (ht : 0 < t) (w : Word) (x : Space) :
    |jet w (shell t) x| ≤ shellPeak w * t ^ (-(1 + (w.length : ℝ))) := by
  rw [shell_scale, jet_dilate (contDiff_infty.mp (shell_smooth 1) w.length) _ _ _ le_rfl]
  unfold dilate
  rw [abs_mul, abs_of_pos (by positivity : 0 < t⁻¹ * t⁻¹ ^ w.length),
    Real.rpow_neg ht.le, Real.rpow_add ht, Real.rpow_one, Real.rpow_natCast, mul_inv_rev,
    inv_pow, mul_comm t⁻¹, mul_comm (shellPeak w)]
  exact mul_le_mul_of_nonneg_left
    (peak_bound (jet_smooth (shell_smooth 1) w).continuous
      (jet_compact (shell_compact one_pos) w) _) (by positivity)

lemma mass_bound (ht : 0 < t) (x : Space) :
    |mass t x| ≤ peak source * t⁻¹^3 := by
  unfold mass dilate
  rw [abs_mul, abs_of_pos (by positivity : 0 < t⁻¹^3), mul_comm (peak source)]
  exact mul_le_mul_of_nonneg_left (peak_bound source_smooth.continuous source_compact _)
    (by positivity)

end Vacuum.Repair.Newton
