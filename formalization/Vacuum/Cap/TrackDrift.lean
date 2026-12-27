module

public import Vacuum.Cap.TrackFrame

/-! Passage of the normalized frame defects and all nine weighted connection entries. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Set Filter Topology

namespace MovingFrame

variable {M : ℕ → Lorentz} {L : Lorentz} {E : ℕ → Tetrad} {A : Tetrad}
    {k : ℕ} {y : ℕ → Vec} {x : Vec}
    (h : MovingFrame M L E A k y x)

include h

theorem coeffA (i : Slot) :
    Track k y x (fun p z => (Spin.coeff (M p) (E p) z (E p i z)).A)
      (fun z => (Spin.coeff L A z (A i z)).A) :=
  ((h.gain i).over 2).make ((h.rotation i 2 3).neg.over 2)

theorem coeffB (i : Slot) :
    Track k y x (fun p z => (Spin.coeff (M p) (E p) z (E p i z)).B)
      (fun z => (Spin.coeff L A z (A i z)).B) :=
  ((h.rotation i 0 2).over 2).make ((h.rotation i 0 3).over 2)

theorem coeffC (i : Slot) :
    Track k y x (fun p z => (Spin.coeff (M p) (E p) z (E p i z)).C)
      (fun z => (Spin.coeff L A z (A i z)).C) :=
  ((h.rotation i 1 2).over 2).make ((h.rotation i 1 3).neg.over 2)

theorem drift (hx : x ∈ Calc.patch) (hu : x 0 ≠ 0) (i j : Slot) :
    Track k y x (fun p => Calc.velocity (E p) i j) (Calc.velocity A i j) := by
  have hv (l : Slot) :=
    ((h.lower i).sub (Track.fixed h.near (field_regular hx.1 k i))).linear (coord l)
  unfold Calc.velocity
  by_cases hj : j = 0
  · simp only [ite_eq_left hj,div_eq_mul_inv]
    exact (hv 0).mul (Track.fixed h.near ((coord 0).contDiff.contDiffAt.inv hu))
  simp only [ite_eq_right hj]
  exact hv j

theorem coefficient {f : Scalar} (hx : x ∈ Calc.patch) (hf : Calc.coeff f) :
    Track k y x (fun _ => f) f :=
  Track.fixed h.near ((hf x hx).of_le (by simp))

theorem entry (hx : x ∈ Calc.patch) (i : Entry) :
    Track k y x (fun p => connectionField (M p) (E p) i) (connectionField L A i) := by
  cases i
  · exact h.coeffA 1
  · exact h.coeffB 1
  · exact h.coeffC 1
  · exact ((h.coeffA 2).add ((Track.const Complex.I).mul (h.coeffA 3))).sub
      (h.coefficient hx polar_coeff.1)
  · exact h.shear 0
  · exact ((h.coeffC 2).add ((Track.const Complex.I).mul (h.coeffC 3))).sub
      (h.coefficient hx rho_coeff)
  · exact ((h.coeffA 2).sub ((Track.const Complex.I).mul (h.coeffA 3))).sub
      (h.coefficient hx polar_coeff.2)
  · exact ((h.coeffB 2).sub ((Track.const Complex.I).mul (h.coeffB 3))).add
      (h.coefficient hx rho_coeff)
  exact h.upper

theorem weighted (hx : x ∈ Calc.patch) (hu : x 0 ≠ 0) (i : Entry) :
    Track k y x (fun p => scaledField (M p) (E p) i) (scaledField L A i) :=
  (Track.fixed h.near (radial_reg i.exponent hx hu)).mul (h.entry hx i)

end MovingFrame
end Vacuum.Cap
