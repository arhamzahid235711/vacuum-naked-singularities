module

public import Vacuum.Geometry.ShellEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
From measured spin coefficients to the four divergence errors.
The singular incoming coefficient has only the loss |s|^(−1/6).
No small bound is imposed on derivatives of the tilts in this step.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Shell

open Complex Real

/-- The subset of the order-zero assumptions in MS-2d (9) that
enters the frame and weight derivative terms. -/
structure SmallGeometry (M : Lorentz) (E : Tetrad) (u v : Vec → ℝ) (x : Vec) (U : Polar)
    (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  L : |D (E 1 x) u x| ≤ δ * |ratio u v x|
  first : |D (E 2 x) u x| ≤ δ * |ratio u v x|
  second : |D (E 3 x) u x| ≤ δ * |ratio u v x|
  AL : v x * ‖(coeff M E x (E 1 x)).A‖ ≤ δ
  Cm : v x * ‖onM M E x Coefficients.C - ↑U.ρ‖ ≤ δ
  Abar : v x * ‖onBarM M E x Coefficients.A - U.Abar‖ ≤ δ
  Bbar : v x * ‖onBarM M E x Coefficients.B + ↑U.ρ‖ ≤ δ * |ratio u v x| ^ (-(1/6):ℝ)

variable {M : Lorentz} {E : Tetrad} {u v : Vec → ℝ} {x : Vec} {U : Polar} {δ : ℝ}

theorem div_sides (h : OpticalAt M E x) :
    M.divergence (E 2) x = -2*(onBarM M E x Coefficients.A).re ∧
    M.divergence (E 3) x = 2*(onBarM M E x Coefficients.A).im := by
  rw [h.div_e,h.div_e,h.diag,h.diag,h.skew 2 3 2]
  simp [boost,rot,onBarM,coeff,Coefficients.A]
  constructor <;> ring

theorem div_normals (h : OpticalAt M E x) :
    M.divergence (E 0) x = 2*(onBarM M E x Coefficients.B).re ∧
    M.divergence (E 1) x =
      -2*(coeff M E x (E 1 x)).A.re+2*(onM M E x Coefficients.C).re := by
  rw [h.div_N h.parallel_here,h.div_L,h.Bbar_entry,(measured_coefficient M E x).2]
  simp [trL,boost,rot,coeff,Coefficients.A]
  constructor <;> ring

theorem SmallGeometry.close (e : SmallGeometry M E u v x U δ) (h : ChartAt M E u v x)
    (ho : OpticalAt M E x) : Close M E u v x U (4*δ) := by
  have hn := e.nonneg
  have hp := h.positive.le
  have hs := mul_nonneg hn (abs_nonneg (ratio u v x))
  refine ⟨by linarith,by linarith [e.L],by linarith [e.first],by linarith [e.second],?_,?_,?_,?_⟩
  · have ha := (mul_le_mul_of_nonneg_left (abs_re_le_norm _) hp).trans e.AL
    have hc := (mul_le_mul_of_nonneg_left (abs_re_le_norm _) hp).trans e.Cm
    rw [← abs_of_nonneg hp,← abs_mul] at ha hc
    rw [sub_re,ofReal_re] at hc
    rw [(div_normals ho).2,abs_le]
    constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hc).1,(abs_le.mp hc).2]
  · have hb := (mul_le_mul_of_nonneg_left (abs_re_le_norm _) hp).trans e.Bbar
    rw [← abs_of_nonneg hp,← abs_mul,add_re,ofReal_re] at hb
    have hw : |ratio u v x| ^ (-(1/6):ℝ) ≤ singular (ratio u v x) :=
      rpow_le_rpow_of_exponent_ge h.band.pos h.band.unit (by norm_num)
    have he := hb.trans (mul_le_mul_of_nonneg_left hw hn)
    rw [(div_normals ho).1,abs_le]
    constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,
      mul_nonneg hn (by linarith [h.band.strong] : 0 ≤ singular (ratio u v x))]
  · have ha := (mul_le_mul_of_nonneg_left (abs_re_le_norm _) hp).trans e.Abar
    rw [← abs_of_nonneg hp,← abs_mul,sub_re,Polar.Abar] at ha
    rw [(div_sides ho).1,abs_le]
    constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,hn]
  · have ha := (mul_le_mul_of_nonneg_left (abs_im_le_norm _) hp).trans e.Abar
    rw [← abs_of_nonneg hp,← abs_mul,sub_im,Polar.Abar] at ha
    rw [(div_sides ho).2,abs_le]
    constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,hn]

end Vacuum.Geometry.Spin.Shell
