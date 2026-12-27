module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The sign in the extreme Bianchi row

The axial shape has a plateau extending to within twice the cutoff of
both poles. The estimates below retain distinct tolerances for solving
the boundary constraint and for transferring the coefficient to repairs.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real

namespace Vacuum.Damping

def profileIntegral (a : ℝ → ℝ) := ∫ t in (0:ℝ)..π, a t ^ 2 * sin t

/-- The angular integral is unnormalized, so a constant unit profile has
integral two. Only this normalization gives the stated uniform sign. -/
theorem plateau {a : ℝ → ℝ} {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) (1/8))
    (ha : Continuous a) (hb : ∀ t ∈ Icc 0 π, a t ∈ Icc (0:ℝ) 1)
    (hc : ∀ t ∈ Icc (2*γ) (π - 2*γ), a t = 1) :
    19/10 ≤ profileIntegral a ∧ profileIntegral a ≤ 2 := by
  have hi : IntervalIntegrable (fun x => a x ^ 2 * sin x) volume 0 π :=
    ((ha.pow 2).mul continuous_sin).intervalIntegrable 0 π
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) π)] (fun x => a x ^ 2 * sin x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg (sq_nonneg _) (sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2)
  constructor
  · have hu : 2 * γ ≤ π - 2 * γ := by linarith [two_le_pi, hγ.2]
    refine le_trans ?_ (intervalIntegral.integral_mono_interval
      (by linarith [hγ.1] : 0 ≤ 2 * γ) hu (by linarith [hγ.1]) hn hi)
    have eq : (∫ x in 2*γ..(π - 2*γ), a x ^ 2 * sin x) =
        ∫ x in 2*γ..(π - 2*γ), sin x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hu] at hx
      simp [hc x hx]
    rw [eq, integral_sin, cos_pi_sub]
    nlinarith [one_sub_sq_div_two_le_cos (x := 2*γ), hγ.1, hγ.2]
  · have h := intervalIntegral.integral_mono_on pi_pos.le hi
      (continuous_sin.intervalIntegrable 0 π) (fun t ht => mul_le_of_le_one_left
        (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2) (by nlinarith [(hb t ht).1,(hb t ht).2]))
    unfold profileIntegral
    rw [integral_sin, cos_zero, cos_pi] at h
    linarith

/-- Boundary expansion errors, scaled relative to the square of the
fixed nonzero twist. -/
structure Boundary (ε A q D κ : ℝ) : Prop where
  positive : 0 < ε
  size : ε^2 ≤ 1/4
  large : 19/10 ≤ A
  small : A ≤ 2
  height : q ∈ Icc (0:ℝ) 1
  divergence : |D - ε^2 * (q^2 - A/2) / 2| ≤ ε^2/100
  exponent : |κ - ε^2 * A/16| ≤ ε^2/100

variable {ε A q D κ : ℝ}

theorem Boundary.sign (h : Boundary ε A q D κ) :
    0 < κ ∧ κ ≤ 27*ε^2/200 ∧ D/2 - 2*κ ≤ -ε^2/5 := by
  obtain ⟨d₁,d₂⟩ := abs_le.mp h.divergence
  obtain ⟨e₁,e₂⟩ := abs_le.mp h.exponent
  have minA := mul_le_mul_of_nonneg_left h.large (sq_nonneg ε)
  have maxA := mul_le_mul_of_nonneg_left h.small (sq_nonneg ε)
  have Q : q^2 ≤ 1 := by nlinarith [h.height.1, h.height.2]
  have maxQ := mul_le_mul_of_nonneg_left Q (sq_nonneg ε)
  have ep := sq_pos_of_pos h.positive
  constructor
  · linarith
  constructor <;> linarith

/-- The boundary equation is the homogeneous incoming Raychaudhuri equation
with D = div B, adv = B(D), shear2 = |S B|², and κ = 2 P₀. -/
theorem of_constraint {a : ℝ → ℝ} {γ θ adv shear2 : ℝ}
    (hγ : γ ∈ Icc (0:ℝ) (1/8)) (ha : Continuous a)
    (hb : ∀ t ∈ Icc 0 π, a t ∈ Icc (0:ℝ) 1)
    (hc : ∀ t ∈ Icc (2*γ) (π - 2*γ), a t = 1)
    (ht : θ ∈ Icc 0 π) (he : 0 < ε) (hs : ε^2 ≤ 1/4)
    (ray : D - adv = D^2/2 + shear2/4 - 4*κ + 2*κ*D)
    (err : |adv + D^2/2 + (shear2 - 2*ε^2*(a θ)^2)/4 + 2*κ*D| ≤ ε^2/200)
    (mean : |κ - ε^2 * profileIntegral a/16| ≤ ε^2/800) :
    Boundary ε (profileIntegral a) (a θ) D κ := by
  have m := plateau hγ ha hb hc
  refine ⟨he, hs, m.1, m.2, hb _ ht, ?_, ?_⟩
  · obtain ⟨m₁,m₂⟩ := abs_le.mp mean
    obtain ⟨r₁,r₂⟩ := abs_le.mp err
    rw [abs_le]
    constructor <;> linarith
  · exact mean.trans (by linarith [sq_nonneg ε])

/-- Here r = a/s, H = v h_L and T = v tr l. In logarithmic time
the transverse speed is r-1. The last estimate includes the weight. -/
theorem Boundary.transfer (h : Boundary ε A q D κ) {r H T : ℝ}
    (hr : |r - 2*κ| ≤ ε^2 / 120)
    (hH : |H + 2*κ| ≤ ε^2 / 120)
    (hT : |T - (2 - D)| ≤ ε^2 / 120) :
    r - 1 ∈ Icc (-(11/10):ℝ) (-(9/10)) ∧
    1 + r + 2*H - T/2 ≤ -ε^2/6 ∧
    2 + (1 - ε^2/64) * (r-1) + 2*H - T/2 ≤ -(ε^2/8) := by
  obtain ⟨hk, hk', hneg⟩ := h.sign
  obtain ⟨a₁,a₂⟩ := abs_le.mp hr
  obtain ⟨b₁,b₂⟩ := abs_le.mp hH
  obtain ⟨c₁,c₂⟩ := abs_le.mp hT
  have speed : r - 1 ∈ Icc (-(11/10):ℝ) (-(9/10)) :=
    ⟨by linarith [h.size], by linarith [h.size]⟩
  have main : 1 + r + 2*H - T/2 ≤ -ε^2/6 := by linarith [sq_nonneg ε]
  refine ⟨speed, main, ?_⟩
  linarith [mul_le_mul_of_nonneg_left speed.1 (sq_nonneg ε), sq_nonneg ε]

end Vacuum.Damping
