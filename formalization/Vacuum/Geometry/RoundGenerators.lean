module

public import Vacuum.Geometry.RoundEstimate
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
Rotations and the spin Lie derivative on the unit sphere in the
same angular convention as the comparison generators. Their
coordinate coefficients are polynomials. The two nonconstant
first-derivative coefficients are recorded exactly.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Complex

variable (b : Direction)

def phase (z : Point) := b.s * z 0 + b.t * z 1 + b.z

def rate (z : Point) := z 0 * b.t - z 1 * b.s

def X (z : Point) := -weight z * b.t + z 1 * phase b z

def Y (z : Point) := weight z * b.s - z 0 * phase b z

def lie (m : ℝ) (f : Section) (z : Point) : ℂ :=
  X b z * D (dir 0) f z + Y b z * D (dir 1) f z + m * I * phase b z * f z

def edth (δ m : ℝ) (f : Section) (z : Point) : ℂ :=
  weight z * (D (dir 0) f z + δ * I * D (dir 1) f z) +
  m * ((δ:ℂ) * z 0 + I * z 1) * f z

variable {z : Point} {f : Section} {n : WithTop ℕ∞}

theorem X_eq (u v : ℝ) : X b = fun z => -b.grad₂ (place u v z) := by
  funext z
  change -weight z*b.t+z 1*phase b z = -(weight z*b.t-z 1*phase b z)
  ring

theorem Y_eq (u v : ℝ) : Y b = fun z => b.grad₁ (place u v z) := rfl

theorem d_phase (z a : Point) : D a (phase b) z = b.s * a 0 + b.t * a 1 := by
  have he : phase b = b.numerator ∘ place 0 1 := rfl
  rw [he,D_comp _ (b.numerator_diff _) (place_deriv _ _ _).differentiableAt,
    place_d,b.D_numerator]
  rfl

theorem d_X (z a : Point) :
    D a (X b) z = -rate b z * a 0 + phase b z * a 1 := by
  have he : X b = (-b.grad₂) ∘ place 0 1 := X_eq b 0 1
  have hh := (b.grad₂_reg (place 0 1 z) 1).differentiableAt one_ne_zero
  rw [he,D_comp _ hh.neg (place_deriv _ _ _).differentiableAt,place_d]
  have ht := b.D_grad₂ (place 0 1 z) (inject a)
  rw [D,fderiv_neg]
  change -D (inject a) b.grad₂ (place 0 1 z) = _
  rw [ht]
  change -(rate b z * a 0 - phase b z * a 1) = _
  ring

theorem d_Y (z a : Point) :
    D a (Y b) z = -phase b z * a 0 - rate b z * a 1 := by
  have he : Y b = b.grad₁ ∘ place 0 1 := rfl
  have hh := (b.grad₁_reg (place 0 1 z) 1).differentiableAt one_ne_zero
  rw [he,D_comp _ hh (place_deriv _ _ _).differentiableAt,place_d,b.D_grad₁]
  rfl

theorem dot (z : Point) :
    X b z * z 0 + Y b z * z 1 = -weight z * rate b z := by
  unfold X Y rate
  ring

theorem phase_regular (z : Point) (n : WithTop ℕ∞) : ContDiffAt ℝ n (phase b) z := by
  unfold phase
  fun_prop

theorem X_regular (z : Point) (n : WithTop ℕ∞) : ContDiffAt ℝ n (X b) z := by
  unfold X weight phase
  fun_prop

theorem Y_regular (z : Point) (n : WithTop ℕ∞) : ContDiffAt ℝ n (Y b) z := by
  unfold Y weight phase
  fun_prop

theorem lie_regular (m : ℝ) (h : ContDiffAt ℝ (n+1) f z) :
    ContDiffAt ℝ n (lie b m f) z := by
  have hx := ofRealCLM.contDiff.contDiffAt.comp z (X_regular b z n)
  have hy := ofRealCLM.contDiff.contDiffAt.comp z (Y_regular b z n)
  have hp := ofRealCLM.contDiff.contDiffAt.comp z (phase_regular b z n)
  exact ((hx.mul (D_regular _ h le_rfl)).add (hy.mul (D_regular _ h le_rfl))).add
    ((contDiffAt_const.mul hp).mul (h.of_le (by simp)))

theorem edth_lower (m : ℝ) (f : Section) : edth (-1) m f = lower m f := by
  funext z
  simp only [edth,lower,cov,twist,rotation,↓reduceIte,ofReal_neg,ofReal_one,ofReal_mul]
  apply Complex.ext <;> simp [mul_re,mul_im]
  · linear_combination m * (z 0 * (f z).re + z 1 * (f z).im) * weight_scale z
  · linear_combination m * (z 0 * (f z).im - z 1 * (f z).re) * weight_scale z

theorem edth_raise (f : Section) : edth 1 0 f = raiseScalar f := by
  funext z
  simp [edth,raiseScalar]

end Vacuum.Geometry.Spin.Spherical.Round
