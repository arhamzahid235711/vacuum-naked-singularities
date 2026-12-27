module

public import Vacuum.Geometry.AnnularCurrent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
The list (U1) before taking a one-sided limit. A complex entry
encodes two real components. The time component of the transported
spin connection is included in long, and the outgoing trace and twist
are both retained in outgoing. The incoming shear and W₀,W₁ are absent.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Round Complex Filter
open scoped Topology ComplexConjugate

inductive U1
  | screen (j : Slot)
  | shift (j : Slot)
  | boost
  | long
  | spin
  | trace
  | outgoing
  | shear
  | transverse
  | curvature (i : Fin 3)
  deriving DecidableEq, Fintype

namespace U1

def value (t : U1) (M : Lorentz) (E : Tetrad) : Scalar :=
  match t with
  | .screen j => screenCoord E j
  | .shift j => longitudinalCoord E j
  | .boost => boostPair M E
  | .long => longitudinal M E
  | .spin => screenSpin M E
  | .trace => shapeScalar M E 0
  | .outgoing => shapeScalar M E 1
  | .shear => shapeShear M E 1
  | .transverse => Round.transverse M E
  | .curvature i => second M E i.succ

def reference (t : U1) : Scalar :=
  match t with
  | .screen j => screenCoord field j
  | .shift j => fun _ => ↑(axis 1 j)
  | .spin => polarSpin
  | .trace => fun x => -rho x
  | .outgoing => rho
  | _ => 0

def deviation (t : U1) (M : Lorentz) (E : Tetrad) := t.value M E - t.reference

def shiftPart (E : Tetrad) (j : Slot) (x : Vec) := longitudinalCoord E j x - ↑(axis 1 j)
def outPart (M : Lorentz) (E : Tetrad) (x : Vec) := shapeScalar M E 1 x - rho x

theorem reference_coeff (t : U1) : coeff t.reference := by
  cases t
  · exact polar_coord_coeff _
  · exact coeff.constant _
  · exact coeff.constant _
  · exact coeff.constant _
  · exact polarSpin_coeff
  · exact fun x hx => (rho_coeff x hx).neg
  · exact rho_coeff
  · exact coeff.constant _
  · exact coeff.constant _
  · exact coeff.constant _

theorem recover (t : U1) (M : Lorentz) (E : Tetrad) :
    t.value M E = fun x => t.deviation M E x + t.reference x := by
  funext x
  exact (sub_add_cancel _ _).symm

variable {M : Lorentz} {E : Tetrad} {x : Vec} {n : ℕ}

theorem regular (t : U1) (h : Reserve M E n x) :
    ContDiffAt ℝ (↑(n+1:ℕ)) (t.value M E) x := by
  have hf (i j : Slot) : ContDiffAt ℝ (↑(n+1:ℕ)) (fun y => E i y j) x :=
    (contDiffAt_pi.mp (h.tetrad i) j).of_le (Nat.cast_le.mpr (by omega))
  cases t with
  | screen j => exact mk_regular (hf 2 j) (hf 3 j)
  | shift j => exact ofRealCLM.contDiff.contDiffAt.comp _ (hf 1 j)
  | boost =>
    exact mk_regular ((connection_regular h 2 0 1).neg.div_const 2)
      ((connection_regular h 3 0 1).neg.div_const 2)
  | long => exact longitudinal_regular h
  | spin => exact mk_regular (connection_regular h 3 2 3) (connection_regular h 2 2 3)
  | trace => exact (shape_regular h 0).2
  | outgoing => exact (shape_regular h 1).2
  | shear => exact (shape_regular h 1).1
  | transverse => exact mk_regular (connection_regular h 1 1 2) (connection_regular h 1 1 3)
  | curvature i =>
    have hw := contDiffAt_pi.mp h.W_reg i.succ.succ
    change ContDiffAt ℝ _ (fun y => W M E y i.succ.succ -
      if i.succ = 1 then correction M E y else 0) x
    by_cases hi : i.succ = 1
    · simpa only [hi,↓reduceIte] using hw.sub h.P_reg
    simpa only [hi,↓reduceIte,sub_zero] using hw

theorem deviation_regular (t : U1) (h : Reserve M E n x) :
    ContDiffAt ℝ (↑(n+1:ℕ)) (t.deviation M E) x :=
  (t.regular h).sub ((t.reference_coeff _ h.patch_mem).of_le (by simp))

end U1
end Vacuum.Geometry.Spin.Spherical.Calc
