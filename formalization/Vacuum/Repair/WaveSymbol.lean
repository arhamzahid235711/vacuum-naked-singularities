module

public import Vacuum.Repair.Decomposition

/-!
# Symmetric principal matrices and the flat signal cone
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave
namespace Hyper

abbrev Tag := Option (Option Beam)
abbrev Node (ι : Type*) := ι × Tag
abbrev fieldSlot : Tag := none
abbrev rateSlot : Tag := some none
abbrev beamSlot (d : Beam) : Tag := some (some d)

def block (B : Shift) (C : Tensor) (k : Index) : Tag → Tag → ℝ
  | some none, some none => 2 * B k
  | some none, some (some d) => multiplier C d * vector d k
  | some (some d), some none => multiplier C d * vector d k
  | _, _ => 0

lemma block_symm (B : Shift) (C : Tensor) (k : Index) (i j : Tag) :
    block B C k i j = block B C k j i := by
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> rfl

lemma flat_moment (k : Index) (u : State Tag) :
    moment (block 0 eye) k u = ∑ d,
      multiplier eye d * vector d k * (2 * u rateSlot * u (beamSlot d)) := by
  simp only [moment,Tag,Fintype.sum_option,block,Pi.zero_apply,mul_zero,zero_mul,
    Finset.sum_const_zero,add_zero,zero_add]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun d _ => by unfold rateSlot beamSlot;ring)

lemma flat_flux (x : Space) (u : State Tag) :
    ∑ k, x k * moment (block 0 eye) k u =
      2 * u rateSlot * ∑ d, (multiplier eye d * project d (fun i => x i)) * u (beamSlot d) := by
  simp_rw [flat_moment,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [project_eq,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma scalar_flux_bound {u a b d : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b)
    (ha : a^2 ≤ d^2 * b) :
    |2*u*a| ≤ d * (u*u+b) := by
  have hh : a^2 ≤ (d * Real.sqrt b)^2 := by rw [mul_pow,Real.sq_sqrt hb]; exact ha
  have he := le_of_sq_le_sq (show |a|^2 ≤ (d * Real.sqrt b)^2 by rwa [sq_abs])
    (mul_nonneg hd (Real.sqrt_nonneg _))
  rw [abs_mul,abs_mul,abs_of_pos zero_lt_two]
  apply (mul_le_mul_of_nonneg_left he (mul_nonneg zero_le_two (abs_nonneg _))).trans
  have hl := sq_nonneg (|u| - Real.sqrt b)
  rw [sub_sq,sq_abs,Real.sq_sqrt hb] at hl
  nlinarith [mul_nonneg hd hl]

theorem flat_signal : Signal 1 (block 0 eye) := by
  intro x u
  rw [flat_flux,one_mul]
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun d => multiplier eye d * project d (fun i => x i)) (fun d => u (beamSlot d))
  rw [flat_energy] at hh
  apply (scalar_flux_bound (u := u rateSlot) (norm_nonneg _)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hh).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [total,Tag,Fintype.sum_option,sq,rateSlot,beamSlot]
  exact le_add_of_nonneg_left (mul_self_nonneg _)

end Hyper
end Vacuum.Repair
