module

public import Vacuum.Repair.GaussianSlice

/-!
# The actual inverse metric splits into time and the three-dimensional inverse
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

variable {M : Lorentz} {A : Data} {s : Set Space} {y : Space}

namespace Slice
variable (h : Slice M s A)
include h

lemma raise_eq (hy : y ∈ s) (i j : Four) :
    ∑ k, invg M (face y) i k * ge M j k (face y) = if i = j then 1 else 0 := by
  change ∑ k, invg M (face y) i k * M.g (face y) (unit4 j) (unit4 k) = _
  rw [raise_index (h.domain _ hy),unit4,Vacuum.Geometry.axis_apply]

lemma inv_time (hy : y ∈ s) : invg M (face y) 0 0 = -1 := by
  have he := h.raise_eq hy 0 0
  rw [split4] at he
  simp [h.lapse _ hy,h.shift _ hy] at he
  exact neg_eq_iff_eq_neg.mp he

lemma inv_mixed (hy : y ∈ s) (i : Index) : invg M (face y) i.succ 0 = 0 := by
  have he := h.raise_eq hy i.succ 0
  rw [split4] at he
  simpa [h.lapse _ hy,h.shift _ hy] using he

lemma inv_mixed' (hy : y ∈ s) (i : Index) : invg M (face y) 0 i.succ = 0 := by
  rw [invg_symm (h.domain _ hy),h.inv_mixed hy]

lemma inv_row (hy : y ∈ s) (i j : Index) :
    ∑ k : Index, invg M (face y) i.succ k.succ * A.g y k j = eucl i j := by
  have he := h.raise_eq hy i.succ j.succ
  rw [split4] at he
  simpa [h.inv_mixed hy,h.spatial _ hy,eucl,fun k => (h.symmetric hy).1 j k] using he

lemma inv_space (hy : y ∈ s) (hd : A.det y ≠ 0) (i j : Index) :
    invg M (face y) i.succ j.succ = A.inv i j y := by
  calc
    _ = ∑ k : Index, invg M (face y) i.succ k.succ * eucl k j := by
      simp [eucl]
    _ = ∑ l, eucl i l * A.inv l j y := by
      simp_rw [← A.inverse_right hd _ j,← h.inv_row hy i,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm
    _ = _ := by simp [eucl]

lemma trace_split (hy : y ∈ s) (hd : A.det y ≠ 0) (f : Four → Four → ℝ) :
    (∑ i, ∑ j, invg M (face y) i j * f i j) =
      -f 0 0 + ∑ i : Index, ∑ j : Index, A.inv i j y * f i.succ j.succ := by
  simp only [split4,h.inv_time hy,h.inv_mixed' hy,h.inv_mixed hy,h.inv_space hy hd,
    zero_mul,zero_add,Finset.sum_const_zero,add_zero,neg_one_mul]

end Slice

end Einstein
end Vacuum.Repair
