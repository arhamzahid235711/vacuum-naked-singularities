module

public import Vacuum.Geometry.CollarGaugeLaws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Evaluation of the exact transported polar rotation. These are
the signed tilted backgrounds in the incoming hierarchy. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Round Complex
open scoped Topology ComplexConjugate

variable {f : Vec → ℝ} {z : Slopes} {x : Vec}

@[simp] theorem shifted_radius (f : Vec → ℝ) (x : Vec) :
    radius (shiftMap f x) = shifted f x := by
  simp [radius,shiftMap,shifted]
  ring

@[simp] theorem shifted_two (f : Vec → ℝ) (x : Vec) : shiftMap f x 2 = x 2 := by
  simp [shiftMap]

@[simp] theorem shifted_three (f : Vec → ℝ) (x : Vec) : shiftMap f x 3 = x 3 := by
  simp [shiftMap]

namespace PolarModel

theorem coeffs (hx : x ∈ region) (i : Slot) :
    rot spacetime field i 0 1 x = 0 ∧
    rot spacetime field i 0 2 x = ((polar x).model i).n₁ ∧
    rot spacetime field i 0 3 x = ((polar x).model i).n₂ ∧
    rot spacetime field i 2 3 x = ((polar x).model i).p := by
  have he := (brackets hx).model (Spherical.frame hx).toFrameAt i
  refine ⟨?_,congrArg Coefficients.n₁ he,congrArg Coefficients.n₂ he,
    congrArg Coefficients.p he⟩
  have hh := congrArg Coefficients.h he
  change -rot spacetime field i 0 1 x/2 = _ at hh
  have hz : ((polar x).model i).h = 0 := by fin_cases i <;> rfl
  rw [hz] at hh
  linarith

theorem trace (hx : shiftMap f x ∈ region) :
    incomingTrace spacetime field (shiftMap f x) = tiltTrace f x := by
  simp [incomingTrace,trN,(coeffs hx 2).2.1,(coeffs hx 3).2.2.1,
    tiltTrace,Polar.model,polar]
  ring

theorem line (hx : shiftMap f x ∈ region) (z : Slopes) (i : Slot) :
    along spacetime field f z i 0 1 x = 0 ∧
    along spacetime field f z i 0 2 x = -(mix z i 2 x / shifted f x) ∧
    along spacetime field f z i 0 3 x = -(mix z i 3 x / shifted f x) ∧
    along spacetime field f z i 2 3 x =
      mix z i 2 x * (x 3 / shifted f x) - mix z i 3 x * (x 2 / shifted f x) := by
  simp [along,Fin.sum_univ_four,fun a => (coeffs hx a).1,
    fun a => (coeffs hx a).2.1,fun a => (coeffs hx a).2.2.1,
    fun a => (coeffs hx a).2.2.2,Polar.model,polar]
  exact ⟨by ring,by ring,by ring⟩

theorem boost (hx : shiftMap f x ∈ region) (z : Slopes) :
    (⟨movedBoost spacetime field f z 2 x,movedBoost spacetime field f z 3 x⟩ : ℂ) =
      tiltBoost f z x := by
  apply Complex.ext <;> simp [movedBoost,tiltBoost,fun i => (line hx z i).1,
    fun i => (line hx z i).2.1,fun i => (line hx z i).2.2.1,mix] <;> ring

theorem spin (hx : shiftMap f x ∈ region) (z : Slopes) :
    (⟨movedSpin spacetime field f z 3 x,movedSpin spacetime field f z 2 x⟩ : ℂ) =
      tiltSpin f z x := by
  apply Complex.ext <;> simp [movedSpin,tiltSpin,tiltTrace,Round.slope,spinNumerator,
    fun i => (line hx z i).2.1,fun i => (line hx z i).2.2.1,
    fun i => (line hx z i).2.2.2,mix] <;> ring

theorem long (hx : shiftMap f x ∈ region) (z : Slopes) :
    (⟨movedBoost spacetime field f z 1 x,movedSpin spacetime field f z 1 x⟩ : ℂ) =
      tiltLongitudinal f z x := by
  apply Complex.ext <;>
    simp [movedBoost,movedSpin,tiltLongitudinal,tiltBoost,tiltSpin,tiltTrace,Round.slope,
      spinNumerator,imaginaryTwice,fun i => (line hx z i).1,
      fun i => (line hx z i).2.1,fun i => (line hx z i).2.2.1,
      fun i => (line hx z i).2.2.2,mix] <;> ring

end PolarModel
end Vacuum.Geometry.Spin.Spherical.Launch
