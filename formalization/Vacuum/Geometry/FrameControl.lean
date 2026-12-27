module

public import Vacuum.Geometry.FrameReserve
import Mathlib.Tactic.NormNum

/-! Normal curvature and frame coefficients needed in the second transport pass. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Round Complex Filter
open scoped Topology ComplexConjugate

variable {Q : Type*} {loc : Q → Vec} {n : ℕ} {g : Q → Scalar} {a : Q → ℝ}

theorem Rated.real_pair (h : Rated loc n g a) :
    Rated loc n (fun q x => realTwice (g q x)) a := h.add h.cnj

theorem Rated.imag_pair (h : Rated loc n g a) :
    Rated loc n (fun q x => imaginaryTwice (g q x)) a := h.sub h.cnj

theorem frame_curvature (n : ℕ) (i : Fin 5) (hi : i ≠ 0) :
    StepTerm (fun s : Site n => s.curvature i) := by
  apply (slot_control n le_rfl i).mono
  intro s
  exact mul_le_mul (mag_anti s.annular (by simp [curvatureExponent,hi]; split_ifs <;> norm_num))
    s.step_curv (s.curv_nonneg n) (mag_nonneg ..)

theorem coord_control (n : ℕ) (j : Slot) :
    CoeffBound (fun s : Site n => coordPart s.E j) 0 := by
  by_cases hj : j = 0
  · subst j
    apply (c_control n).congr
    intro s
    exact Eventually.of_forall fun x => by
      apply Complex.ext <;> simp [coordPart,screenCoord,field]
  have h (i : Slot) :
      CoeffBound (fun s : Site n => fun x => (velocity s.E i j x : ℂ)) 0 := by
    unfold CoeffBound
    simp only [mag_zero,one_mul]
    exact velocity_levels n i j
  apply ((h 2).add ((h 3).scale I)).congr
  intro s
  exact Eventually.of_forall fun x => by
    apply Complex.ext <;> simp [coordPart,screenCoord,velocity,hj]

theorem trace_control (n : ℕ) :
    CoeffBound (fun s : Site n => s.connection .Bbar) (-(1/3)) :=
  entry_geometry n .Bbar (by norm_num [Entry.exponent])

theorem shear_control (n : ℕ) :
    CoeffBound (fun s : Site n => Bm s.M s.E) (-(1/3)) :=
  entry_geometry n .Bm (by norm_num [Entry.exponent])

end Vacuum.Geometry.Spin.Spherical.Calc
