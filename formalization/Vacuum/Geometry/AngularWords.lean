module

public import Vacuum.Geometry.ClockClosed
import Mathlib.Tactic.Positivity

/-! Angular words on actual cuts and decomposition of the entire
conormal measurement into angular and time words at the shifted front.
A word with an affine generator vanishes at this regular front. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Shell Set Filter Complex
open scoped Topology

def cutWords (n : ℕ) := (bundle n).filter fun w => 0 ∉ w ∧ 1 ∉ w

def cutSq (n : ℕ) (F : Scalar) (x : Vec) := ∑ w ∈ cutWords n, normSq (iter w F x)

variable {x : Vec} {n : ℕ} {I : List Slot} {F : Scalar} {i : Slot}

theorem cutWords_mem (h : I ∈ cutWords n) : I.length ≤ n ∧ 0 ∉ I ∧ 1 ∉ I :=
  ⟨(mem_bundle ..).mp (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩

theorem cutSq_nonneg (n : ℕ) (F : Scalar) (x : Vec) : 0 ≤ cutSq n F x :=
  Finset.sum_nonneg (fun _ _ => normSq_nonneg _)

theorem cutSq_le (n : ℕ) (F : Scalar) (x : Vec) : cutSq n F x ≤ sumSq n F x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => normSq_nonneg _)

theorem cutSq_cont (hf : ContDiffAt ℝ n F x) : ContinuousAt (cutSq n F) x := by
  unfold cutSq
  apply tendsto_finsetSum (f:=fun I y => normSq (iter I F y))
  intro I hi
  exact continuous_normSq.continuousAt.comp
    (iter_reg I hf (n:=0) (by simpa only [zero_add] using (cutWords_mem hi).1)).continuousAt

theorem iter_outer (hf : ContDiffAt ℝ n F x) (hi : I.length ≤ n) (hm : i ∈ I) :
    ∃ w, w.length + 1 ≤ n ∧ iter I F x = du i (iter w F) x ∧
      iter I F x = iter w (du i F) x := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem hm
  simp only [List.length_append,List.length_cons] at hi
  have ht : iter (i::t) F =ᶠ[𝓝 x] iter t (du i F) := by
    filter_upwards [hf.eventually (Inputs.finite _)] with y hy
    exact iter_du i t (hy.of_le (Nat.cast_le.mpr (by omega)))
  have he : iter (s ++ i :: t) F x = iter (s ++ t) (du i F) x := by
    rw [iter_append,iter_append]
    exact iter_congr ht s
  have hl : (s ++ t).length + 1 ≤ n := by simp; omega
  exact ⟨s ++ t,hl,he.trans (iter_du _ _ (hf.of_le (Nat.cast_le.mpr hl))).symm,he⟩

theorem front_breakdown (hx : x 0 = 0) (hf : ContDiffAt ℝ n F x) :
    sumSq n F x ≤ cutSq n F x + (bundle n).card * sumSq n (du 1 F) x := by
  have h (I : List Slot) (hi : I ∈ bundle n) :
      normSq (iter I F x) ≤
      (if 0 ∉ I ∧ 1 ∉ I then normSq (iter I F x) else 0) + sumSq n (du 1 F) x := by
    have hl := (mem_bundle ..).mp hi
    split
    · exact le_add_of_nonneg_right (sumSq_nonneg ..)
    next he =>
      rw [zero_add]
      by_cases hm : 0 ∈ I
      · obtain ⟨w,_,hw,_⟩ := iter_outer hf hl hm
        rw [hw,du,conormal,ite_eq_left rfl,hx,zero_smul,D,map_zero,normSq_zero]
        exact sumSq_nonneg ..
      obtain ⟨w,hw,_,hw'⟩ := iter_outer hf hl (show (1:Slot) ∈ I from
        by by_contra hn; exact he ⟨hm,hn⟩)
      rw [hw']
      exact sumSq_ge (by omega) _ _
  apply (Finset.sum_le_sum h).trans_eq
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,cutSq,cutWords,Finset.sum_filter]

end Vacuum.Geometry.Spin.Spherical.Calc
