module

public import Vacuum.Geometry.FrameClosed
public import Vacuum.Geometry.FrameDensity
import Mathlib.Tactic.Ring

/-! Baseline checks for the tilted frame. The a component compares to
the translated null vector and the v component compares to the exact
clock 1. These checks include the nondynamical v slot of FrameMass. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Shell Complex
open scoped ComplexConjugate

theorem zero_shift_grad (i : Slot) (x : Vec) : D (axis i) (0 : Vec → ℝ) x = 0 := D_const ..

theorem tilt_clock (f : Vec → ℝ) (z : Slopes) (x : Vec) :
    tiltLongCoord f z 1 x = 1 := by
  simp [tiltLongCoord,screenCoord,tiltScreen,realTwice,show (⟨0,0⟩ : ℂ)=0 from rfl]

theorem shift_clock {M : Lorentz} {E : Tetrad} {x : Vec} (h : NormalizedAt M E x)
    (f : Vec → ℝ) (z : Slopes) : deltaLongCoord E f z 1 x = 0 := by
  simp [deltaLongCoord,longitudinalCoord,h.v_coordinates.1,tilt_clock]

theorem delta_flat (j : Slot) :
    deltaCoord field 0 0 j = 0 ∧ deltaLongCoord field 0 0 j = 0 := by
  constructor
  · funext x
    simp [deltaCoord,screenCoord,tiltScreen,field,tiltSpeed,tiltDrift,shifted,speed,zero_shift_grad]
  · funext x
    simp [deltaLongCoord,longitudinalCoord,field,tiltLongCoord,slope,realTwice,zero_shift_grad,
      show (⟨0,0⟩ : ℂ)=0 from rfl]

theorem tilt_vertical (f : Vec → ℝ) (z : Slopes) (x : Vec) :
    tiltLongCoord f z 0 x =
      realTwice (conj (slope z x) * tiltC f z x) -
        (slope z x * conj (slope z x) + ↑(D (axis 1) f x)) := by
  simp [tiltLongCoord,tiltC]

end Vacuum.Geometry.Spin.Spherical.Round
