module

public import Vacuum.Global.GapSystem

/-!
# Maxwell energy algebra, time index zero

The identity is pointwise in the frame. Frame derivatives are not
part of this calculation and enter the ordinary divergence separately.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace Vacuum.Global.Restart
open Geometry

theorem field_balance (V : Fin 4 → Fin 4 → ℝ) (W : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hv : ∀ i j, V i j = -V j i) (hw : ∀ k i j, W k i j = -W k j i) :
    2 * (∑ i, ∑ j, V i j * W 0 i j) +
      ∑ i : Fin 3, (-4) * ∑ j : Fin 3, (V 0 j.succ * W i.succ i.succ j.succ +
        W i.succ 0 j.succ * V i.succ j.succ) =
    4 * (∑ j : Fin 3, V 0 j.succ * (W 0 0 j.succ -
        ∑ i : Fin 3, W i.succ i.succ j.succ)) +
      2 * (∑ i : Fin 3, ∑ j : Fin 3, V i.succ j.succ *
        (W 0 i.succ j.succ + W i.succ j.succ 0 + W j.succ 0 i.succ)) := by
  have h₀ : V 0 0 = 0 := by linarith only [hv 0 0]
  have h₁ (i : Fin 3) :
      V i.succ 0 * W 0 i.succ 0 = V 0 i.succ * W 0 0 i.succ := by
    rw [hv i.succ 0,hw 0 i.succ 0,neg_mul_neg]
  have h₂ : (∑ i : Fin 3, ∑ j : Fin 3, V i.succ j.succ * W i.succ j.succ 0) =
      -(∑ i : Fin 3, ∑ j : Fin 3, W i.succ 0 j.succ * V i.succ j.succ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hw i.succ j.succ 0,mul_neg,mul_comm]
  have h₃ : (∑ i : Fin 3, ∑ j : Fin 3, V i.succ j.succ * W j.succ 0 i.succ) =
      -(∑ i : Fin 3, ∑ j : Fin 3, W i.succ 0 j.succ * V i.succ j.succ) := by
    rw [Finset.sum_comm,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hv j.succ i.succ,neg_mul,mul_comm]
  have h₄ : (∑ j : Fin 3, V 0 j.succ * ∑ i : Fin 3, W i.succ i.succ j.succ) =
      ∑ i : Fin 3, ∑ j : Fin 3, V 0 j.succ * W i.succ i.succ j.succ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  have h₅ : (∑ i, ∑ j, V i j * W 0 i j) =
      (∑ i : Fin 3, V 0 i.succ * W 0 0 i.succ) +
      ((∑ i : Fin 3, V 0 i.succ * W 0 0 i.succ) +
        ∑ i : Fin 3, ∑ j : Fin 3, V i.succ j.succ * W 0 i.succ j.succ) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ (n := 3),h₀,zero_mul,zero_add,h₁,Finset.sum_add_distrib]
  rw [h₅,← Finset.mul_sum]
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [h₂,h₃,h₄]
  ring

end Vacuum.Global.Restart
