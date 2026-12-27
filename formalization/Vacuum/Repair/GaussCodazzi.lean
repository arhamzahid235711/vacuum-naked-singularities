module

public import Vacuum.Repair.SliceConnection

/-!
# Gauss and Codazzi with the exact index order of the repaired constraints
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

theorem gauss (hy : y ∈ s) (hd : A.det y ≠ 0) (i j k l : Index) :
    M.rm (face y) (unit4 k.succ) (unit4 j.succ) (unit4 l.succ) (unit4 i.succ) =
      A.blockedR i j k l y + A.fundamentalK j i k l y := by
  rw [curvature_formula (h.domain _ hy),h.trace_split hy hd _,
    h.derivative_space hy,h.derivative_space hy]
  simp only [h.lc_normal hy,h.lc_space hy,Data.blockedR,Data.lowerR,Data.principalR,
    Data.fundamentalK,Pi.sub_apply,Pi.mul_apply,Data.curv,(h.symmetric hy).2 j i]
  ring

theorem codazzi (hy : y ∈ s) (hd : A.det y ≠ 0) (i j k : Index) :
    M.rm (face y) (unit4 j.succ) (unit4 i.succ) (unit4 0) (unit4 k.succ) =
      A.blockedK i j k y := by
  have hs : A.dk i k j y = A.dk i j k y := by
    have he : A.curv k j =ᶠ[𝓝 y] A.curv j k :=
      (h.isOpen.eventually_mem hy).mono fun _ hz => (h.symmetric hz).2 k j
    exact D_congr he _
  have hc (a b c) : A.first a b c y = A.first a c b y := by
    rw [← h.lc_space hy,← h.lc_space hy,lc,lc,M.Γ_symm (h.domain _ hy)]
  rw [curvature_formula (h.domain _ hy),h.trace_split hy hd _,
    h.derivative_normal hy,h.derivative_normal hy,hs]
  simp only [h.lc_orthogonal hy,zero_mul,sub_zero,neg_zero,zero_add,h.lc_tangent hy,
    h.lc_space hy,Data.blockedK,Data.principalK,Pi.sub_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Data.lowerK,Pi.sub_apply,Pi.mul_apply,Pi.mul_apply,Data.curv,Data.curv,
    hc b k i,hc b k j,(h.symmetric hy).2 a j]
  ring

lemma inv_symm (hy : y ∈ s) (hd : A.det y ≠ 0) (i j : Index) :
    A.inv i j y = A.inv j i y := by
  rw [← h.inv_space hy hd,← h.inv_space hy hd,invg_symm (h.domain _ hy)]

lemma gauss_traced (hy : y ∈ s) (hd : A.det y ≠ 0) :
    (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
      A.inv i j y * A.inv k l y *
        M.rm (face y) (unit4 k.succ) (unit4 j.succ) (unit4 l.succ) (unit4 i.succ)) =
      A.hamiltonian y := by
  simp only [h.gauss hy hd,Data.hamiltonian,mul_add,Finset.sum_add_distrib]
  congr 1
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h.inv_symm hy hd j i]

end Slice

end Einstein
end Vacuum.Repair
