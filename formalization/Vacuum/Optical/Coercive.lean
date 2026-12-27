module

public import Vacuum.Optical.Scalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Coercivity of the shear energy in a round orthonormal frame

In dimension two the loss is at most half the sum of the ratio of
the eigenvalues of the shape metric and its reciprocal. We keep
the exact nonnegative remainder and use no choice of eigenbasis.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace Vacuum.Optical
open Geometry

theorem frobenius_two (S : Screen) :
    ‖S‖ ^ 2 = S 0 0 ^ 2 + S 0 1 ^ 2 + S 1 0 ^ 2 + S 1 1 ^ 2 := by
  have h := Matrix.frobenius_norm_sq_eq_trace S
  norm_num [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at h
  linear_combination h

theorem shear_remainder {G S : Screen}
    (hg : G.transpose = G) (hs : (G*S).transpose = G*S) (ht : S.trace = 0) :
    ‖G‖^2 * (S*S).trace = 2*G.det*‖S‖^2 +
      2*((G 0 0 - G 1 1)*S 0 0 + G 0 1*(S 0 1 + S 1 0))^2 := by
  have ht' : S 1 1 = - S 0 0 := by rw [Matrix.trace_fin_two] at ht; linarith
  have hg' : G 1 0 = G 0 1 := congrArg (fun A : Screen => A 0 1) hg
  have hc : (G*S) 0 1 = (G*S) 1 0 := congrArg (fun A : Screen => A 1 0) hs
  simp only [frobenius_two,Matrix.trace_fin_two,Matrix.det_fin_two,Matrix.mul_apply,
    Fin.sum_univ_two,hg',ht'] at hc ⊢
  linear_combination (2*G 0 0*S 1 0 - 2*G 1 1*S 0 1 - 4*G 0 1*S 0 0) * hc
end Vacuum.Optical
