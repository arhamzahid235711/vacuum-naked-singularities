module

public import Vacuum.Geometry.RoundMixed
import Mathlib.Tactic.Linarith

/-!
(G10) and (G13) after all mixed temporal and rotational words.
Only pointwise finite differentiability and qualitative boundedness
of the spin fields on the punctured sphere enter the estimates.
The error source is the actual unexpanded drift, connection error,
torsion and curvature source of the measured fields.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex

def pole (n : ℕ) (m : ℝ) (f : Section) :=
  ∀ I : List Direction, I.length ≤ n → ∃ B, ∀ z, ‖lift I m f z‖ ≤ B

variable {M : Lorentz} {E : Tetrad} {a : Slot} {u v : ℝ}
    {J : List Slot} {I : List Direction} {n : ℕ} {m : ℝ} {f g r : Section}

theorem place_regular (u v : ℝ) (z : Point) (k : WithTop ℕ∞) :
    ContDiffAt ℝ k (place u v) z := by
  have he : place u v = fun y => place u v 0 + injection y := by
    funext y i
    fin_cases i <;> simp [place]; all_goals rfl
  rw [he]
  exact contDiffAt_const.add injection.contDiff.contDiffAt

theorem cut_regular {q : Scalar} {k : ℕ}
    (h : ∀ z, ContDiffAt ℝ k q (place u v z)) (hj : n+2+J.length ≤ k)
    (hp : pole (n+1) m (cut J q u v)) : regularSphere n m (cut J q u v) :=
  ⟨fun z => (iter_reg J (h z) hj).comp z (place_regular u v z _),hp⟩

theorem gain_relation (hf : regularSphere n 2 f) (hg : regularSphere n 0 g)
    (hi : I.length ≤ n) (h : lower 2 f = raiseScalar g + r) :
    let S := lift I 2 f
    let T := lift I 0 g
    let R := lift I 1 r
    finite R ∧
    rotationEnergy 2 S ≤ 4*(rotationEnergy 0 T + mass R) ∧
    rotationEnergy 0 T ≤ 2*(rotationEnergy 2 S + mass R) := by
  have hs := hf.enough I hi
  have hw := hg.enough I hi
  have he := estimates hs hw (lift_relation h hf.enough hg.enough hi)
  refine ⟨he.1,?_,?_⟩
  · rw [rotationEnergy,rotationEnergy,rotation_sum hs,rotation_sum hw]
    linarith only [he.2.1,energy_nonneg 2 (lift I 2 f)]
  · rw [rotationEnergy,rotationEnergy,rotation_sum hs,rotation_sum hw]
    linarith only [he.2.2,mass_nonneg (lift I 2 f)]

theorem mixed_hodge (h : ∀ z, OpticalAt M E (place u v z)) (hv : M.IsVacuum)
    (ha : Normal a) (hr : ∀ z, Reserve M E (n+1) (place u v z))
    (ht : temporal J) (hi : I.length + J.length ≤ n)
    (hs : pole (I.length+1) 2 (cut J (shapeShear M E a) u v))
    (hq : pole (I.length+1) 0 (cut J (shapeScalar M E a) u v)) :
    let S := lift I 2 (cut J (shapeShear M E a) u v)
    let T := lift I 0 (cut J (shapeScalar M E a) u v)
    let R := lift I 1 (cut J (rawSource M E a) u v)
    finite R ∧
    rotationEnergy 2 S ≤ 4*(rotationEnergy 0 T + mass R) ∧
    rotationEnergy 0 T ≤ 2*(rotationEnergy 2 S + mass R) := by
  apply gain_relation _ _ (le_refl I.length)
  · exact cut_temporal h hv ha (fun z => (hr z).weaken (by omega)) ht
  · exact cut_regular (fun z => (shape_regular (hr z) a).1) (by omega) hs
  · exact cut_regular (fun z => (shape_regular (hr z) a).2) (by omega) hq

end Vacuum.Geometry.Spin.Spherical.Round
