module

public import Vacuum.Geometry.RoundPatch

/-!
(G10) and (G13), in the physical two-chart gauge, with unweighted
norms on bounded coordinate squares. The constants are independent
of the mixed order, tilt, metric, cut and regularization scale.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc

structure Atlas (M N : Lorentz) (E F : Tetrad) (n : ℕ) (u v : ℝ) : Prop where
  optical₁ : ∀ z, OpticalAt M E (place u v z)
  optical₂ : ∀ z, OpticalAt N F (place u v z)
  vacuum₁ : M.IsVacuum
  vacuum₂ : N.IsVacuum
  regular₁ : ∀ z, Reserve M E (n+1) (place u v z)
  regular₂ : ∀ z, Reserve N F (n+1) (place u v z)
  transition : joined M N E F u v

variable {M N : Lorentz} {E F : Tetrad} {a : Slot} {u v : ℝ}
    {J : List Slot} {I : List Direction} {n : ℕ}

theorem Atlas.compact_hodge (h : Atlas M N E F n u v) (ha : Normal a)
    (ht : temporal J) (hi : I.length + J.length ≤ n) :
    let S₁ := lift I 2 (cut J (shapeShear M E a) u v)
    let T₁ := lift I 0 (cut J (shapeScalar M E a) u v)
    let R₁ := lift I 1 (cut J (rawSource M E a) u v)
    let S₂ := lift (I.map opposite) 2 (cut J (shapeShear N F a) u v)
    let T₂ := lift (I.map opposite) 0 (cut J (shapeScalar N F a) u v)
    let R₂ := lift (I.map opposite) 1 (cut J (rawSource N F a) u v)
    patchRotation 2 S₁ ≤ 36*(patchRotation 0 T₁ + patchRotation 0 T₂ + patch R₁ + patch R₂) ∧
    patchRotation 0 T₁ ≤ 18*(patchRotation 2 S₁ + patchRotation 2 S₂ + patch R₁ + patch R₂) := by
  have he := h.transition.shapes ha ht h.regular₁ h.regular₂ (by omega)
  refine compact_relation he.1 he.2 ?_ ?_ ?_ ?_
    (cut_temporal h.optical₁ h.vacuum₁ ha (fun z => (h.regular₁ z).weaken (by omega)) ht)
    (cut_temporal h.optical₂ h.vacuum₂ ha (fun z => (h.regular₂ z).weaken (by omega)) ht)
    (le_refl I.length)
  · exact fun z => (iter_reg J (shape_regular (h.regular₁ z) a).1
      (by omega)).comp z (place_regular u v z _)
  · exact fun z => (iter_reg J (shape_regular (h.regular₂ z) a).1
      (by omega)).comp z (place_regular u v z _)
  · exact fun z => (iter_reg J (shape_regular (h.regular₁ z) a).2
      (by omega)).comp z (place_regular u v z _)
  · exact fun z => (iter_reg J (shape_regular (h.regular₂ z) a).2
      (by omega)).comp z (place_regular u v z _)

end Vacuum.Geometry.Spin.Spherical.Round
