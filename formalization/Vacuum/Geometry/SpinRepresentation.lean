module

public import Vacuum.Geometry.SpinLie
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
The Lorentz representation on curvature and the exact first-order
contraction identity. These are verified component identities in the
real frame signature −+++.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Lie

open Complex
open scoped ComplexConjugate

variable {A B : Mat}

set_option maxHeartbeats 1800000 in
theorem action_cross (ha : Skew A) (hb : Skew B) (Y : Pack) :
    action (cross A B) Y = action A (action B Y) - action B (action A Y) := by
  rw [← ha,← hb]
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp [cross,Fin.sum_univ_four,project,Coefficients.matrix,action,term,Coefficients.A,
      Coefficients.B,Coefficients.C,next,prev] <;> ring

set_option maxHeartbeats 1800000 in
theorem contraction (ha : Skew A) (T : Jet) :
    symbol (jetAction A T) = primed A (symbol T) := by
  rw [← ha]
  apply Prod.ext <;> funext i <;> fin_cases i <;> apply Complex.ext <;>
    simp [symbol,alongL,alongN,jetAction,indexAction,Fin.sum_univ_four,
      project,Coefficients.matrix,action,term,Coefficients.A,Coefficients.B,Coefficients.C,
      next,prev,primed,cubic,higher,lower] <;> ring

end Vacuum.Geometry.Spin.Lie
