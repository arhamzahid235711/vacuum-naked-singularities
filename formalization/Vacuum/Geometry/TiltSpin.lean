module

public import Vacuum.Geometry.Longitudinal
import Mathlib.Tactic.Ring

/-!
Flat screen rotations after translating the front and tilting the
screen orientation. In the convention P₃+i P₂ the slope term is
−conj(z)/R. The slope on a ray is fixed. No angular derivative
of z occurs.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Filter
open scoped Topology ComplexConjugate

def spinNumerator (x : Vec) : ℂ := ⟨-x 2,x 3⟩

def tiltSpin (f : Vec → ℝ) (z : Slopes) (x : Vec) :=
  tiltTrace f x * (conj (slope z x) - spinNumerator x)

def tiltLongitudinal (f : Vec → ℝ) (z : Slopes) (x : Vec) :=
  2 * (slope z x * conj (tiltBoost f z x)) + imaginaryTwice (slope z x * tiltSpin f z x)

def tiltLongCoord (f : Vec → ℝ) (z : Slopes) (j : Slot) (x : Vec) :=
  (↑(axis 1 j) + realTwice (conj (slope z x) * screenCoord (tiltScreen f z) j x)) -
    (slope z x * conj (slope z x) + ↑(D (axis 1) f x)) * ↑(axis 0 j)

def deltaSpin (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes) :=
  screenSpin M E - tiltSpin f z

def deltaLong (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes) :=
  longitudinal M E - tiltLongitudinal f z

def deltaLongCoord (E : Tetrad) (f : Vec → ℝ) (z : Slopes) (j : Slot) :=
  longitudinalCoord E j - tiltLongCoord f z j

variable {M : Lorentz} {E : Tetrad} {x : Vec} {f : Vec → ℝ} {z : Slopes}

theorem spin_polar (x : Vec) : polarSpin x = rho x * spinNumerator x := by
  apply Complex.ext <;> simp [polarSpin,spinNumerator,rho,polar,mul_re,mul_im] <;> ring

theorem spinNumerator_diff (x : Vec) : DifferentiableAt ℝ spinNumerator x :=
  mk_diff (coord_diff x 2).neg (coord_diff x 3)

theorem N_numerator (x : Vec) : D (axis 0) spinNumerator x = 0 := by
  have hn : DifferentiableAt ℝ (fun y : Vec => -y 2) x := (coord_diff x 2).neg
  unfold spinNumerator
  rw [D_mk hn (coord_diff x 3),D_neg_real,D_coord,D_coord]
  apply Complex.ext <;> simp

theorem Steady.slope_diff (h : Steady f z x) : DifferentiableAt ℝ (slope z) x :=
  mk_diff (h.slopes _) (h.slopes _)

theorem Steady.N_slope (h : Steady f z x) : D (axis 0) (slope z) x = 0 := by
  unfold slope
  rw [D_mk (h.slopes _) (h.slopes _),h.slope_fixed,h.slope_fixed]
  rfl

theorem Steady.spin_diff (h : Steady f z x) : DifferentiableAt ℝ (tiltSpin f z) x :=
  (tiltTrace_diff h.diff h.positive).fun_mul
    ((cnj_diff h.slope_diff).fun_sub (spinNumerator_diff _))

theorem Steady.N_spin (h : Steady f z x) :
    D (axis 0) (tiltSpin f z) x = -tiltTrace f x * tiltSpin f z x := by
  unfold tiltSpin
  rw [D_product (tiltTrace_diff h.diff h.positive)
      ((cnj_diff h.slope_diff).fun_sub (spinNumerator_diff _)),
    D_sub _ (cnj_diff h.slope_diff) (spinNumerator_diff _),D_cnj h.slope_diff,
    h.N_trace,h.N_slope,N_numerator,map_zero]
  ring

end Vacuum.Geometry.Spin.Spherical.Round
