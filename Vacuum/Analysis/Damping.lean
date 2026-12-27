module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Signed transport on a characteristic

The imaginary part of the complex coefficient has no effect on the estimate.
At zeros we control the one-sided increment of the norm directly, avoiding
division by the solution. The rate in the exponential is the full real rate.
-/

@[expose] public section
noncomputable section
open Filter Set Topology Real InnerProductSpace

namespace Vacuum.Damping

theorem radial (z c F : ℂ) {k M : ℝ} (hc : c.re ≤ k) (hF : ‖F‖ ≤ M) :
    ⟪z, c * z + F⟫_ℝ ≤ (k * ‖z‖ + M) * ‖z‖ := by
  have main : ⟪z, c * z⟫_ℝ = c.re * ‖z‖^2 := by
    rw [Complex.inner, mul_assoc, Complex.mul_conj, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_eq_norm_sq, mul_zero, sub_zero]
  rw [inner_add_right, main, add_mul, mul_assoc k, ← sq, mul_comm M]
  refine add_le_add (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) ?_
  refine (le_abs_self _).trans ?_
  exact (norm_inner_le_norm (𝕜 := ℝ) z F).trans (mul_le_mul_of_nonneg_left hF (norm_nonneg _))

theorem radial_slope {Y : ℝ → ℂ} {t k M : ℝ} {c F : ℂ}
    (hd : HasDerivAt Y (c * Y t + F) t) (hc : c.re ≤ k) (hF : ‖F‖ ≤ M)
    {r : ℝ} (hr : k * ‖Y t‖ + M < r) :
    ∃ᶠ u in 𝓝[>] t, (u - t)⁻¹ * (‖Y u‖ - ‖Y t‖) < r := by
  by_cases hz : Y t = 0
  · apply (hd.hasDerivWithinAt (s := Ici t)).liminf_right_slope_norm_le
    simpa [hz] using lt_of_le_of_lt hF (show M < r by simpa [hz] using hr)
  have hp := norm_pos_iff.mpr hz
  have der := hd.norm_sq.sqrt (pow_ne_zero 2 hp.ne')
  simp only [Real.sqrt_sq (norm_nonneg _)] at der
  refine (der.hasDerivWithinAt (s := Ici t)).liminf_right_slope_le ?_
  apply (div_lt_iff₀ (by positivity : 0 < 2 * ‖Y t‖)).mpr
  have hv := (radial (Y t) c F hc hF).trans_lt (mul_lt_mul_of_pos_right hr hp)
  linarith

variable {Y : ℝ → ℂ} {a b k M : ℝ}

/-- Along the closed segment the fields may be in different unitary gauges.
Each choice contributes the real part of its coefficient to the bound. -/
structure Transport (Y : ℝ → ℂ) (a b k M : ℝ) : Prop where
  cont : ContinuousOn Y (Icc a b)
  row : ∀ t ∈ Ico a b, ∃ c F : ℂ, HasDerivAt Y (c * Y t + F) t ∧ c.re ≤ k ∧ ‖F‖ ≤ M

theorem Transport.estimate (h : Transport Y a b k M) (hab : a ≤ b) :
    ‖Y b‖ ≤ gronwallBound ‖Y a‖ k M (b - a) := by
  refine le_gronwallBound_of_liminf_deriv_right_le
    (f' := fun t => k * ‖Y t‖ + M) h.cont.norm ?_ le_rfl (fun _ _ => le_rfl)
    b (right_mem_Icc.mpr hab)
  intro t ht r hr
  obtain ⟨c,F,hd,hc,hF⟩ := h.row t ht
  exact radial_slope hd hc hF hr

/-- No loss in the exponential damping rate, even when the solution vanishes. -/
theorem Transport.decay {δ : ℝ} (h : Transport Y a b (-δ) M)
    (hab : a ≤ b) (hδ : 0 < δ) :
    ‖Y b‖ ≤ ‖Y a‖ * exp (-δ * (b-a)) + M / δ * (1 - exp (-δ * (b-a))) := by
  have ht := h.estimate hab
  rw [gronwallBound_of_K_ne_0 (neg_ne_zero.mpr hδ.ne'), div_neg] at ht
  exact ht.trans_eq (by ring)

/-- Uniform bound at an arbitrary point of the late strip. -/
theorem Transport.maximum {δ B : ℝ} (h : Transport Y a b (-δ) M)
    (hab : a ≤ b) (hδ : 0 < δ) (hA : ‖Y a‖ ≤ B) (hM : M ≤ δ * B) :
    ‖Y b‖ ≤ B := by
  have e := Real.exp_pos (-δ * (b - a))
  have hle : Real.exp (-δ * (b-a)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (sub_nonneg.mpr hab))
  have hd : M / δ ≤ B := (div_le_iff₀ hδ).mpr (by simpa [mul_comm] using hM)
  apply (h.decay hab hδ).trans
  nlinarith [mul_le_mul_of_nonneg_right hA e.le,
    mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hle)]

/-- The length of a launch segment is controlled by the ratio of two
fixed multiples of the same repair radius. -/
theorem launch_duration {r K L : ℝ} (hr : 0 < r) (hK : 0 < K) (hL : 0 < L)
    (ha : log (L * r) ≤ a) (hb : b ≤ log (K * r)) :
    b - a ≤ log (K / L) := by
  rw [Real.log_div hK.ne' hL.ne']
  rw [Real.log_mul hL.ne' hr.ne'] at ha
  rw [Real.log_mul hK.ne' hr.ne'] at hb
  linarith

/-- A bounded launch segment followed by an arbitrarily long damped one.
The initial and forcing bounds can depend on the fixed twist. -/
theorem launch_and_decay {t δ T B : ℝ} (hab : a ≤ t) (htb : t ≤ b)
    (ht : t - a ≤ T) (hδ : 0 < δ) (hk : 0 ≤ k) (hM : 0 ≤ M) (hB : ‖Y a‖ ≤ B)
    (early : Transport Y a t k M) (late : Transport Y t b (-δ) M) :
    ‖Y b‖ ≤ max (gronwallBound B k M T) (M / δ) := by
  have hn := (norm_nonneg _).trans hB
  have h₁ : ‖Y t‖ ≤ gronwallBound B k M (t - a) := by
    apply (early.estimate hab).trans
    by_cases h : k = 0
    · simpa [h, gronwallBound_K0] using hB
    rw [gronwallBound_of_K_ne_0 h, gronwallBound_of_K_ne_0 h]
    exact add_le_add (mul_le_mul_of_nonneg_right hB (exp_pos _).le) le_rfl
  refine late.maximum htb hδ
    (le_max_of_le_left (h₁.trans (gronwallBound_mono hn hM hk ht))) ?_
  rw [mul_comm, ← div_le_iff₀ hδ]
  exact le_max_right _ _

end Vacuum.Damping
