module

public import Vacuum.Geometry.VacuumBulk
import Mathlib.Tactic.Ring

/-!
The nonlinear part of the corrected second row can be reduced further.
Two terms proportional to B_{m̄} P combine with the product rule to give
the corrected slot W₂−P with precisely the flat-model coefficient. The
one remaining cubic term is |Bₘ|² Cₘ. The screen form l need not be
symmetric.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

open Complex
open scoped ComplexConjugate

variable {M : Lorentz} {E : Tetrad} {x : Vec}

/-- Complex decomposition of n·l on two equal m̄ directions. -/
theorem OpticalAt.mixed_split (h : OpticalAt M E x) :
    mixed M E x = 2 * (onBarM M E x Coefficients.B * Cbar M E x +
      conj (Bm M E x) * onM M E x Coefficients.C) := by
  have he := h.rot_symm 3 2
  unfold rot at he
  apply Complex.ext <;>
    simp [mixed,Cbar,Bm,rot,coeff,onBarM,onM,Coefficients.B,Coefficients.C,he] <;> ring

theorem OpticalAt.reduced_source (h : OpticalAt M E x) :
    correctedSource M E x =
      -2 * onBarM M E x Coefficients.A * W M E x 1 -
      3 * onBarM M E x Coefficients.B * corrected M E x +
      ↑(normSq (Bm M E x)) * onM M E x Coefficients.C := by
  rw [correctedSource,h.mixed_split,h.Bbar_entry,corrected,correction,
    ← Complex.mul_conj (Bm M E x)]
  ring

theorem OpticalAt.reduced_pair (h : OpticalAt M E x) (hv : M.IsVacuum)
    (h₃ : ContDiffAt ℝ 3 M.g x) :
    D (E 0 x) (corrected M E) x - barMW M E x 1 =
      -2 * onBarM M E x Coefficients.A * W M E x 1 -
      3 * onBarM M E x Coefficients.B * corrected M E x +
      ↑(normSq (Bm M E x)) * onM M E x Coefficients.C := by
  rw [h.corrected_N hv h₃,h.reduced_source]

end Vacuum.Geometry.Spin
