module

public import Vacuum.Geometry.ReducedPair
public import Vacuum.Geometry.ShellEstimate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Outer-shell row error ledger at order zero. The background angular
rotations need not be small. In the second row of pair 1 the actual
Bₘ-controlled quadratic term is retained as a source of its own.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Shell

open Complex

/-- Deviations from the model polar connection. -/
structure Deviations where
  AL : ℂ
  BL : ℂ
  CL : ℂ
  Am : ℂ
  Bm : ℂ
  Cm : ℂ
  Abar : ℂ
  Bbar : ℂ
  Cbar : ℂ

def deviations (M : Lorentz) (E : Tetrad) (x : Vec) (U : Polar) : Deviations :=
  let c := coeff M E x (E 1 x)
  ⟨c.A,c.B,c.C,onM M E x Coefficients.A - U.Am,Bm M E x,
   onM M E x Coefficients.C - ↑U.ρ,onBarM M E x Coefficients.A - U.Abar,
   onBarM M E x Coefficients.B + ↑U.ρ,Cbar M E x⟩

namespace Deviations

variable (d : Deviations) (Y : Pack)

def L (mP : ℂ) : Slot → ℂ :=
  ![(4*d.AL-d.Cm)*Y 0 + (4*d.BL-2*d.Am)*Y 1 - 3*d.Bm*Y 2,
    d.CL*Y 0 + (2*d.AL-2*d.Cm)*Y 1 + 3*d.BL*Y 2 - 2*d.Bm*Y 3 + mP,
    2*d.CL*Y 1 - 3*d.Cm*Y 2 + (2*d.BL+2*d.Am)*Y 3 - d.Bm*Y 4,
    3*d.CL*Y 2 - (2*d.AL+4*d.Cm)*Y 3 + (d.BL+4*d.Am)*Y 4]

def N (P T : ℂ) : Slot → ℂ :=
  ![-4*d.Abar*Y 0 - 4*d.Bbar*Y 1,
    -2*d.Abar*Y 1 - 3*d.Bbar*(Y 2-P) + T,
    -2*d.Cbar*Y 1 - 2*d.Bbar*Y 3,
    -3*d.Cbar*Y 2 + 2*d.Abar*Y 3 - d.Bbar*Y 4]

end Deviations

variable (M : Lorentz) (E : Tetrad) (x : Vec)

def cubic : ℂ := ↑(normSq (Bm M E x)) * onM M E x Coefficients.C

theorem L_deviation (U : Polar) (i : Slot) :
    physicalL M E x i - U.Lrow i (W M E x i.castSucc)
      (secondSlot (W M E x) (correction M E x) i) =
      (deviations M E x U).L (W M E x) (mD E x (correction M E)) i := by
  fin_cases i <;>
    simp [physicalL,TL,Tm,term,Bm_entry,next,prev,Polar.Lrow,secondSlot,
      deviations,Deviations.L] <;> ring

variable {M E x}

theorem N_deviation (h : OpticalAt M E x) (U : Polar) (i : Slot) :
    physicalN M E x i - U.Nrow i (W M E x i.castSucc)
      (secondSlot (W M E x) (correction M E x) i) =
      (deviations M E x U).N (W M E x) (correction M E x) (cubic M E x) i := by
  fin_cases i <;>
    simp [physicalN,h.reduced_source,corrected,TbarM,term,Cbar_entry,next,prev,
      Polar.Nrow,secondSlot,deviations,Deviations.N,cubic] <;> ring

end Vacuum.Geometry.Spin.Shell
