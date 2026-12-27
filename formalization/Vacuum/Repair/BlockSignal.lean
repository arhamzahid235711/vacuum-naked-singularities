module

public import Vacuum.Repair.WaveSymbol

/-!
# Uniform speed below two for all components of the wave system
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave
namespace Hyper

variable {ι : Type*} [Fintype ι]

def blocks (ι : Type*) (A : Principal Tag) : Principal (Node ι) := by
  classical
  exact fun k i j => if i.1 = j.1 then A k i.2 j.2 else 0

lemma blocks_moment (A : Principal Tag) (k : Index) (u : State (Node ι)) :
    moment (blocks ι A) k u = ∑ i, moment A k (fun a => u (i,a)) := by
  classical
  simp only [moment,blocks,Node,Fintype.sum_prod_type,ite_mul,zero_mul,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]

omit [Fintype ι] in
lemma blocks_symm (B : Shift) (C : Tensor) (k : Index) (i j : Node ι) :
    blocks ι (block B C) k i j = blocks ι (block B C) k j i := by
  classical
  by_cases he : i.1 = j.1
  · simp only [blocks,he,↓reduceIte,block_symm B C k i.2 j.2]
  simp [blocks,he,Ne.symm he]

lemma blocks_signal {c : ℝ} {A : Principal Tag} (h : Signal c A) :
    Signal c (blocks ι A) := by
  intro y u
  simp only [blocks_moment,total,Node,Fintype.sum_prod_type,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun i _ => by simpa only [total,Finset.mul_sum] using h y (fun a => u (i,a)))

lemma blocks_act (A : Principal Tag) (i : ι) (a : Tag) (f : Node ι → Index → ℝ) :
    (∑ j, ∑ k, blocks ι A k (i,a) j * f j k) =
      ∑ b, ∑ k, A k a b * f (i,b) k := by
  classical
  simp only [blocks,Node,Fintype.sum_prod_type,ite_mul,zero_mul,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]

lemma regular_block {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E → Shift} {C : E → Tensor} {x : E}
    (hb : ∀ i, ContDiffAt ℝ ∞ (fun y => B y i) x)
    (hc : ∀ i j, ContDiffAt ℝ ∞ (fun y => C y i j) x)
    (ha : Admissible (C x)) (k : Index) (i j : Tag) :
    ContDiffAt ℝ ∞ (fun y => block (B y) (C y) k i j) x := by
  rcases i with _|(_|d) <;> rcases j with _|(_|e)
  all_goals try exact contDiffAt_const
  · exact contDiffAt_const.mul (hb k)
  · exact (multiplier_regular hc ha e).mul contDiffAt_const
  exact (multiplier_regular hc ha d).mul contDiffAt_const

lemma signal_near {E : Type*} [TopologicalSpace E] {x : E} {F : E → Principal Tag}
    (h : ∀ k i j, ContinuousAt (fun y => F y k i j) x)
    (hf : F x = block 0 eye) : ∀ᶠ y in 𝓝 x, Signal 2 (F y) := by
  let e := (3 * (Fintype.card Tag : ℝ) * Fintype.card Tag)⁻¹
  have he : 0 < e := by unfold e; positivity
  have hd : ∀ᶠ y in 𝓝 x, ∀ k i j, |F y k i j - F x k i j| ≤ e :=
    eventually_all.mpr fun k => eventually_all.mpr fun i => eventually_all.mpr fun j => by
      filter_upwards [(h k i j).tendsto.eventually (ball_mem_nhds _ he)] with y hy
      exact (show |F y k i j - F x k i j| < e by simpa [mem_ball,Real.dist_eq] using hy).le
  filter_upwards [hd] with y hy
  rw [hf] at hy
  have hh := flat_signal.close he.le hy
  have hm : matrixCost Tag e = 1 := mul_inv_cancel₀ (by positivity)
  rw [hm,one_add_one_eq_two] at hh
  exact hh

end Hyper
end Vacuum.Repair
