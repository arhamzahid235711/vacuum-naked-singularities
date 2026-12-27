module

public import Vacuum.Geometry.RoundGlobal

/-!
Global mixed angular estimates on true isometric overlap charts.
Neither a weighted decay at a pole, nor a quantitative bound on
the high coefficients, nor the commuted Codazzi equations are
hypotheses of this theorem.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc

variable {M N : Lorentz} {E F : Tetrad} {a : Slot} {u v : ℝ}
    {J : List Slot} {I : List Direction} {n : ℕ}

theorem atlas_hodge (h : ∀ z, OpticalAt M E (place u v z)) (hv : M.IsVacuum)
    (ha : Normal a) (ht : temporal J) (hi : I.length + J.length ≤ n)
    (hl : ∀ z, Reserve M E (n+1) (place u v z)) (hr : ∀ z, Reserve N F (n+1) (place u v z))
    (hj : joined M N E F u v) :
    let S := lift I 2 (cut J (shapeShear M E a) u v)
    let T := lift I 0 (cut J (shapeScalar M E a) u v)
    let R := lift I 1 (cut J (rawSource M E a) u v)
    finite R ∧
    rotationEnergy 2 S ≤ 4*(rotationEnergy 0 T + mass R) ∧
    rotationEnergy 0 T ≤ 2*(rotationEnergy 2 S + mass R) := by
  have hp := hj.shapes ha ht hl hr (by omega)
  have ht' : I.length + 1 + J.length ≤ n+1+1 := by omega
  apply mixed_hodge h hv ha hl ht hi
  · have hs := hp.1.pole (n:=I.length+1)
      (fun z => (iter_reg J (shape_regular (hl z) a).1 ht').comp z (place_regular u v z _))
      (fun z => (iter_reg J (shape_regular (hr z) a).1 ht').comp z (place_regular u v z _))
    simpa using hs
  · have hs := hp.2.pole (n:=I.length+1)
      (fun z => (iter_reg J (shape_regular (hl z) a).2 ht').comp z (place_regular u v z _))
      (fun z => (iter_reg J (shape_regular (hr z) a).2 ht').comp z (place_regular u v z _))
    simpa using hs

end Vacuum.Geometry.Spin.Spherical.Round
