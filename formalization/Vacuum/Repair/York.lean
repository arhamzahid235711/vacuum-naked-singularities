module

public import Vacuum.Repair.Constraints
public import Vacuum.Repair.Differentiation

/-!
# York correction for Cartesian constraints

This file proves both the original trace-reversal formula and its reduced
component representation, with no gauge assumed on the scalar or vector.
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

def trace (U : Tensor) := ∑ i, U i i

def reverseTrace (U : Tensor) : Tensor := fun i j => U i j - 2⁻¹ * trace U * eucl i j

lemma reverseTrace_trace (U : Tensor) : trace (reverseTrace U) = -2⁻¹ * trace U := by
  simp only [trace, reverseTrace, eucl_self, mul_one, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [Index]
  ring

lemma reverseTrace_identity (U : Tensor) (i j : Index) :
    reverseTrace U i j - trace (reverseTrace U) * eucl i j = U i j := by
  rw [reverseTrace_trace]
  unfold reverseTrace
  ring

namespace Potential

def scalar (U : Potential) : Scalar := fun x => (U x).1
def vector (U : Potential) (i : Index) : Scalar := fun x => (U x).2 i

structure Regular (m : ℕ) (U : Potential) : Prop where
  h : ContDiff ℝ m (scalar U)
  X : ∀ i, ContDiff ℝ m (vector U i)

def divergence (U : Potential) : Scalar := fun x => ∑ i, diff i (vector U i) x

def strain (U : Potential) (i j : Index) : Scalar :=
  diff i (vector U j) + diff j (vector U i)

def york (U : Potential) : Data where
  g x i j := (-2⁻¹ * eucl i j) * scalar U x
  K x i j := strain U i j x - (2⁻¹ * eucl i j) * divergence U x

variable {U V : Potential} {m : ℕ}

lemma york_met (U : Potential) (i j : Index) :
    (york U).met i j = (-2⁻¹ * eucl i j) • scalar U := rfl

lemma york_curv (U : Potential) (i j : Index) :
    (york U).curv i j = strain U i j - (2⁻¹ * eucl i j) • divergence U := rfl

theorem york_original_g (U : Potential) (x : Space) :
    (york U).g x = reverseTrace (fun i j => scalar U x * eucl i j) := by
  funext i j
  simp [york, reverseTrace, trace, Index]
  ring

theorem york_original_K (U : Potential) (x : Space) :
    (york U).K x = reverseTrace (fun i j =>
      strain U i j x - divergence U x * eucl i j) := by
  funext i j
  have hh : trace (fun i j => strain U i j x - divergence U x * eucl i j) =
      -divergence U x := by
    simp only [trace, strain, Pi.add_apply, eucl_self, mul_one, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [Index, divergence]
    ring
  rw [reverseTrace, hh]
  simp only [york]
  ring

theorem york_symm (U : Potential) (x : Space) : (york U).SymmAt x := by
  constructor <;> intro i j <;> simp only [york, strain, Pi.add_apply, eucl_symm j i]
  ring

lemma Bound.regular {α d a K : ℝ} (h : Bound m α d a K U) : Regular m U :=
  ⟨h.1.regular,fun i => (h.2 i).regular⟩

lemma Regular.lower {n : ℕ} (h : Regular m U) (hn : n ≤ m) : Regular n U :=
  ⟨h.h.of_le (by exact_mod_cast hn), fun i => (h.X i).of_le (by exact_mod_cast hn)⟩

lemma Regular.div (h : Regular (m+1) U) : ContDiff ℝ m (divergence U) :=
  ContDiff.sum fun i _ => diff_regular (h.X i) i le_rfl

lemma Regular.str (h : Regular (m+1) U) (i j : Index) : ContDiff ℝ m (strain U i j) :=
  (diff_regular (h.X j) i le_rfl).add (diff_regular (h.X i) j le_rfl)

lemma Regular.york_regular (h : Regular (m+2) U) : Data.Regular m (york U) := by
  constructor
  · intro i j
    rw [york_met]
    exact contDiff_const.smul h.h
  intro i j
  rw [york_curv]
  exact (h.str i j).sub (contDiff_const.smul h.div)

lemma Regular.york_ddg (h : Regular 2 U) (p q i j : Index) (x : Space) :
    (york U).ddg p q i j x = (-2⁻¹ * eucl i j) * diff p (diff q (scalar U)) x := by
  have hd := h.h.differentiable (by norm_num)
  have hq := (diff_regular h.h q (n := 1) le_rfl).differentiable (by norm_num)
  rw [Data.ddg, Data.dg, york_met, diff_smul hd, diff_smul hq]
  rfl

lemma Regular.york_dk (h : Regular 2 U) (p i j : Index) (x : Space) :
    (york U).dk p i j x = diff p (diff i (vector U j)) x + diff p (diff j (vector U i)) x -
      (2⁻¹ * eucl i j) * diff p (divergence U) x := by
  have hd (i j : Index) := (diff_regular (h.X j) i (n := 1) le_rfl).differentiable (by norm_num)
  have ht := (Regular.div (m := 1) h).differentiable (by norm_num)
  have hs := (Regular.str (m := 1) h i j).differentiable (by norm_num)
  rw [Data.dk, york_curv, diff_sub hs (ht.const_smul _), diff_smul ht, strain,
    diff_add (hd i j) (hd j i)]
  rfl

lemma Regular.diff_div (h : Regular 2 U) (p : Index) (x : Space) :
    diff p (divergence U) x = ∑ j, diff p (diff j (vector U j)) x := by
  exact congrFun (diff_sum Finset.univ (fun j => diff j (vector U j))
    (fun j _ => (diff_regular (h.X j) j (n := 1) le_rfl).differentiable (by norm_num)) p) x

end Potential
end Vacuum.Repair
