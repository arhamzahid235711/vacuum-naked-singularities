module

public import Vacuum.Geometry.RowLedger
public import Vacuum.Geometry.ShellConnection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Conversion from the original weighted, order-zero spin coefficients
to the three quadratic classes of the row estimates. The strict gain
3/4 > 2/3 for C_L is used here.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Shell

open Complex Real

/-- The full order-zero part of the material coefficients in MS-2d
(9), written in scale-invariant form. -/
structure Small (M : Lorentz) (E : Tetrad) (u v : Vec → ℝ) (x : Vec) (U : Polar)
    (δ : ℝ) : Prop extends SmallGeometry M E u v x U δ where
  BL : v x * ‖(coeff M E x (E 1 x)).B‖ ≤ δ
  CL : v x * ‖(coeff M E x (E 1 x)).C‖ ≤ δ * |ratio u v x| ^ (3/4:ℝ)
  Am : v x * ‖onM M E x Coefficients.A - U.Am‖ ≤ δ
  Bm : v x * ‖Spin.Bm M E x‖ ≤ δ * |ratio u v x| ^ (-(1/6):ℝ)
  Cbar : v x * ‖Spin.Cbar M E x‖ ≤ δ

def amplitude (δ v : ℝ) := δ^2/v^2

def envelope (s : ℝ) := |s| ^ (-(5/6):ℝ)

theorem amplitude_nonneg (δ v : ℝ) : 0 ≤ amplitude δ v := by unfold amplitude; positivity

theorem envelope_nonneg (s : ℝ) : 0 ≤ envelope s := rpow_nonneg (abs_nonneg _) _

theorem scaled_square {v δ : ℝ} (hv : 0 < v) {z : ℂ} (hz : v*‖z‖ ≤ δ) :
    normSq z ≤ amplitude δ v := by
  rw [normSq_eq_norm_sq,amplitude,le_div_iff₀ (by positivity)]
  simpa [mul_pow,mul_comm] using
    (pow_le_pow_left₀ (mul_nonneg hv.le (norm_nonneg z)) hz 2)

theorem scaled_power {v δ s p : ℝ} (hv : 0 < v) {z : ℂ}
    (hz : v*‖z‖ ≤ δ * |s| ^ p) :
    normSq z ≤ amplitude δ v * |s| ^ (p*2) := by
  have h := scaled_square hv hz
  have e : |s| ^ (p*2) = (|s| ^ p)^2 := by
    simpa using (rpow_mul_natCast (abs_nonneg s) p 2)
  rw [e,amplitude]
  unfold amplitude at h
  rw [mul_pow] at h
  exact h.trans_eq (by ring)

variable {M : Lorentz} {E : Tetrad} {u v : Vec → ℝ} {x : Vec} {U : Polar} {δ : ℝ}

namespace Small

variable (e : Small M E u v x U δ) (h : ChartAt M E u v x)
include e h

theorem weak_shear :
    normSq (Spin.Bm M E x) ≤
      amplitude δ (v x) * |ratio u v x| ^ (-(1/3):ℝ) := by
  have hs := scaled_power h.positive e.Bm
  rwa [show -(1/6:ℝ)*2 = -(1/3) by norm_num] at hs

theorem row_size : RowSize (deviations M E x U) (amplitude δ (v x)) (ratio u v x) := by
  have hp := h.band.pos
  have hu := h.band.unit
  have hn := amplitude_nonneg δ (v x)
  refine ⟨scaled_square h.positive e.AL,scaled_square h.positive e.BL,?_,
    scaled_square h.positive e.Am,?_,scaled_square h.positive e.Cm,
    scaled_square h.positive e.Abar,?_,scaled_square h.positive e.Cbar⟩
  · exact (scaled_power h.positive e.CL).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hp hu (by norm_num)) hn)
  · exact (scaled_power h.positive e.Bm).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hp hu (by norm_num)) hn)
  · exact (scaled_power h.positive e.Bbar).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hp hu (by norm_num)) hn)

theorem scale_correction :
    singular (ratio u v x) * normSq (correction M E x) ≤
      amplitude δ (v x)^2 * envelope (ratio u v x) := by
  have hp := h.band.pos
  have he := mul_le_mul (scaled_square h.positive e.Cbar) (e.weak_shear h)
    (normSq_nonneg _) (amplitude_nonneg _ _)
  have hn : 0 ≤ singular (ratio u v x) := by linarith [h.band.strong]
  rw [correction,normSq_mul]
  apply (mul_le_mul_of_nonneg_left he hn).trans_eq
  unfold envelope singular
  rw [show -(5/6:ℝ) = -(1/2) + -(1/3) by norm_num,Real.rpow_add hp]
  ring

theorem C_bound (hr : (v x-u x)*U.ρ=1) (hd : δ ≤ 1/16384) :
    v x * ‖onM M E x Coefficients.C‖ ≤ 2 := by
  have hw := h.band.polar_ratio (h.rescaled_radius hr)
  change 0 < v x * U.ρ ∧ v x * U.ρ ≤ 3/2 at hw
  have hu : 0 < U.ρ := pos_of_mul_pos_right hw.1 h.positive.le
  have he := norm_le_norm_sub_add (onM M E x Coefficients.C) (↑U.ρ:ℂ)
  rw [Complex.norm_real,norm_of_nonneg hu.le] at he
  linarith only [mul_le_mul_of_nonneg_left he h.positive.le,e.Cm,hw.2,hd]

theorem scale_cubic (hr : (v x-u x)*U.ρ=1) (hd : δ ≤ 1/16384) :
    (v x)^2 * normSq (cubic M E x) ≤
      4 * amplitude δ (v x)^2 * envelope (ratio u v x) := by
  have hc : (v x)^2 * normSq (onM M E x Coefficients.C) ≤ 4 := by
    have he := pow_le_pow_left₀ (mul_nonneg h.positive.le (norm_nonneg _)) (e.C_bound h hr hd) 2
    rw [mul_pow,← normSq_eq_norm_sq] at he
    norm_num at he
    exact he
  have hb := pow_le_pow_left₀ (normSq_nonneg _) (e.weak_shear h) 2
  rw [mul_pow,← Real.rpow_mul_natCast (abs_nonneg _)] at hb
  have he := hb.trans (mul_le_mul_of_nonneg_left
    (show |ratio u v x| ^ (-(1/3:ℝ)*(↑(2:ℕ):ℝ)) ≤ envelope (ratio u v x) from
      rpow_le_rpow_of_exponent_ge h.band.pos h.band.unit (by norm_num)) (sq_nonneg _))
  rw [cubic,normSq_mul,normSq_ofReal,← sq,mul_left_comm]
  have hd' := mul_le_mul he hc (mul_nonneg (sq_nonneg _) (normSq_nonneg _))
    (mul_nonneg (sq_nonneg _) (envelope_nonneg _))
  exact hd'.trans_eq (by ring)

end Small
end Vacuum.Geometry.Spin.Shell
