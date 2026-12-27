module

public import Vacuum.Fixed.Perturbation
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Solving (14) and obtaining (15)

The iteration uses the bounded round inverse. In particular its
contraction factor does not depend on the right hand side.
-/

@[expose] public section
noncomputable section
open scoped NNReal
namespace Vacuum.Fixed.Charts

variable {n : ℕ} {T : Charts} {p t s : ℝ}

/-- One Neumann step at order k. -/
def step (T : Charts) (y : Rows n) (u : Unknown n) : Unknown n :=
  u + (roundIso n).symm (y - T.rows u)

theorem step_fixed (y : Rows n) (u : Unknown n) :
    Function.IsFixedPt (T.step y) u ↔ T.rows u = y := by
  unfold Function.IsFixedPt step
  rw [add_eq_left, map_eq_zero_iff _ (roundIso n).symm.injective, sub_eq_zero, eq_comm]

theorem Near.contracting (H : T.Near n p t) (hs : invBound n * (p+t) ≤ 1/2)
    (y : Rows n) : ContractingWith (1/2) (T.step y) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  have he : T.step y u - T.step y v =
      (roundIso n).symm (roundIso n (u-v) - T.rows (u-v)) := by
    rw [rows_sub, map_sub, ContinuousLinearEquiv.symm_apply_apply, step, step, map_sub, map_sub,
      map_sub]
    abel
  rw [he, roundIso_symm_apply]
  have h := H.rows_bound (u-v)
  rw [norm_sub_rev] at h
  exact (roundSolve_bound _).trans <| (mul_le_mul_of_nonneg_left h
    (invBound_pos n).le).trans <| by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)

/-- Extending the iteration off the parameter set is immaterial.
Each use on that set proves the contraction estimate first. -/
def solve (T : Charts) (y : Rows n) : Unknown n := by
  classical
  exact if H : ContractingWith (1/2) (T.step y) then H.fixedPoint _ else 0

theorem Near.solve_spec (H : T.Near n p t) (hs : invBound n * (p+t) ≤ 1/2)
    (y : Rows n) : T.rows (T.solve y) = y := by
  have hc := H.contracting hs y
  rw [solve, dite_eq_left hc, ← step_fixed]
  exact hc.fixedPoint_isFixedPt

theorem Near.unique (H : T.Near n p t) (hs : invBound n * (p+t) ≤ 1/2)
    {u : Unknown n} {y : Rows n} (he : T.rows u = y) : u = T.solve y := by
  have hc := H.contracting hs y
  rw [solve, dite_eq_left hc]
  exact hc.fixedPoint_unique ((step_fixed _ _).mpr he)

theorem Near.solve_distance (H : T.Near n p t) (hs : invBound n * (p+t) ≤ 1/2)
    (y : Rows n) (u : Unknown n) :
    ‖T.solve y - u‖ ≤ 2 * invBound n * ‖y - T.rows u‖ := by
  have hc := H.contracting hs y
  have h := hc.dist_le_of_fixedPoint u
    ((step_fixed _ _).mpr (H.solve_spec hs y))
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev u (T.solve y), step, sub_add_cancel_left,
    norm_neg, roundIso_symm_apply, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h
  norm_num at h
  linarith [roundSolve_bound (y - T.rows u)]

/-- The full estimate (15) also controls the auxiliary band. -/
theorem Near.solve_bound (H : T.Near n p t) (hs : invBound n * (p+t) ≤ 1/2)
    {z : Coeff} (hz : ‖z‖ ≤ s) (ht : T.TargetBound n z t s) :
    ‖T.solve (T.rhs n z) - roundSeed n z‖ ≤ 6 * invBound n * (p+t) * s := by
  refine (H.solve_distance hs _ _).trans ?_
  have hpos := invBound_pos n
  exact (mul_le_mul_of_nonneg_left (H.seed_error hz ht)
    (by positivity : 0 ≤ 2 * invBound n)).trans (by ring_nf; exact le_rfl)

theorem Near.twist_bound (H : T.Near n p t) (hs : invBound n * (p+t) ≤ 1/2)
    {z : Coeff} (hz : ‖z‖ ≤ s) (ht : T.TargetBound n z t s) :
    ‖(T.solve (T.rhs n z)).1 - z‖ ≤ 6 * invBound n * (p+t) * s :=
  (norm_fst_le _).trans (H.solve_bound hs hz ht)

theorem Near.solves_projections (H : T.Near n p t) (hs : invBound n * (p+t) ≤ 1/2)
    (z : Coeff) : T.Prescribed n z (T.solve (T.rhs n z)).1 :=
  (T.rows_iff _ _).mp ⟨_, H.solve_spec hs _⟩

theorem Near.unique_twist (H : T.Near n p t) (hs : invBound n * (p+t) ≤ 1/2)
    {z x : Coeff} (he : T.Prescribed n z x) : x = (T.solve (T.rhs n z)).1 := by
  obtain ⟨L, hL⟩ := (T.rows_iff _ _).mpr he
  exact congrArg Prod.fst (H.unique hs hL)

end Vacuum.Fixed.Charts
