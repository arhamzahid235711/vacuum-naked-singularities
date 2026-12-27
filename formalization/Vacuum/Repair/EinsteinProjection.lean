module

public import Vacuum.Repair.GaussCodazzi

/-!
# Projection of spacetime Ricci onto the Hamiltonian and momentum constraints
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

lemma ricci_split (hy : y ∈ s) (hd : A.det y ≠ 0) (a b : Four) :
    ricc M a b (face y) =
      -M.rm (face y) (unit4 0) (unit4 a) (unit4 0) (unit4 b) +
      ∑ k : Index, ∑ l : Index, A.inv k l y *
        M.rm (face y) (unit4 k.succ) (unit4 a) (unit4 l.succ) (unit4 b) := by
  rw [ricc,trace_ricci (h.domain _ hy)]
  exact h.trace_split hy hd (fun k l => M.rm (face y) (unit4 k) (unit4 a) (unit4 l) (unit4 b))

theorem momentum (hy : y ∈ s) (hd : A.det y ≠ 0) (i : Index) :
    ricc M i.succ 0 (face y) = -A.momentum i y := by
  rw [h.ricci_split hy hd]
  have hz : M.rm (face y) (unit4 0) (unit4 i.succ) (unit4 0) (unit4 0) = 0 :=
    M.R_radial_zero (h.domain _ hy) _ _ _
  rw [hz,neg_zero,zero_add,Data.momentum]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [M.rm_skew_last (h.domain _ hy),h.codazzi hy hd,mul_neg]

lemma normal_ricci (hy : y ∈ s) (hd : A.det y ≠ 0) :
    ricc M 0 0 (face y) =
      ∑ i : Index, ∑ j : Index, A.inv i j y *
        M.rm (face y) (unit4 0) (unit4 j.succ) (unit4 0) (unit4 i.succ) := by
  rw [h.ricci_split hy hd]
  have hz : M.rm (face y) (unit4 0) (unit4 0) (unit4 0) (unit4 0) = 0 :=
    M.R_radial_zero (h.domain _ hy) _ _ _
  rw [hz,neg_zero,zero_add]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [M.rm_skew,M.rm_skew_last (h.domain _ hy),neg_neg,M.rm_exchange (h.domain _ hy)]

theorem hamiltonian (hy : y ∈ s) (hd : A.det y ≠ 0) :
    ricc M 0 0 (face y) +
      (∑ i : Index, ∑ j : Index, A.inv i j y * ricc M j.succ i.succ (face y)) =
      A.hamiltonian y := by
  rw [h.normal_ricci hy hd,← h.gauss_traced hy hd]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_add,h.ricci_split hy hd,add_neg_cancel_left]
  simp only [Finset.mul_sum,mul_assoc]

theorem normal_zero (hy : y ∈ s) (hv : A.VacuumAt y)
    (hs : ∀ i j : Index, ricc M i.succ j.succ (face y) = 0) :
    ∀ a, ricc M a 0 (face y) = 0 := by
  intro a
  cases a using Fin.cases with
  | zero =>
    have hz : A.hamiltonian y = 0 := congrArg Prod.fst hv.constraints
    simpa [hs,hz] using h.hamiltonian hy hv.nonsingular
  | succ i =>
    have hz : A.momentum i y = 0 := congrArg (fun z => z.2 i) hv.constraints
    rw [h.momentum hy hv.nonsingular,hz,neg_zero]

end Slice

end Einstein
end Vacuum.Repair
