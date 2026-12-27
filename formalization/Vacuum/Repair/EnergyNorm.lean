module

public import Vacuum.Repair.Square

/-!
# Compactly supported square-integral norm estimates in Cartesian coordinates
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

structure L2Bound (A : ℝ) (f : Scalar) : Prop extends Test f where
  nonneg : 0 ≤ A
  bound : square f ≤ A^2

namespace L2Bound

variable {A B C t : ℝ} {f g h : Scalar}

lemma zero : L2Bound 0 0 := ⟨Test.zero,le_rfl,by simp⟩

lemma mono (hf : L2Bound A f) (hle : A ≤ B) : L2Bound B f :=
  ⟨hf.toTest,hf.nonneg.trans hle,hf.bound.trans (pow_le_pow_left₀ hf.nonneg hle _)⟩

theorem cs (hf : L2Bound A f) (hg : L2Bound B g) : |pair f g| ≤ A*B := by
  have ha := hf.nonneg
  have hb := hg.nonneg
  have hh := (hf.toTest.cs hg.toTest).trans
    (mul_le_mul hf.bound hg.bound (square_nonneg _) (sq_nonneg _))
  rw [← mul_pow,← sq_abs] at hh
  exact le_of_sq_le_sq hh (by positivity)

lemma smul (hf : L2Bound A f) (t : ℝ) : L2Bound (|t| * A) (t • f) := by
  refine ⟨hf.toTest.smul t,mul_nonneg (abs_nonneg _) hf.nonneg,?_⟩
  rw [square_smul,mul_pow,sq_abs]
  exact mul_le_mul_of_nonneg_left hf.bound (sq_nonneg _)

lemma add (hf : L2Bound A f) (hg : L2Bound B g) : L2Bound (A+B) (f+g) := by
  refine ⟨hf.toTest.add hg.toTest,add_nonneg hf.nonneg hg.nonneg,?_⟩
  rw [hf.toTest.square_add hg.toTest]
  nlinarith [hf.bound,hg.bound,(le_abs_self _).trans (hf.cs hg)]

lemma sub (hf : L2Bound A f) (hg : L2Bound B g) : L2Bound (A+B) (f-g) := by
  have hh := hf.add (hg.smul (-1))
  simpa [sub_eq_add_neg] using hh

lemma majorize (hf : L2Bound A f) (hg : Test g) (h : ∀ x, |g x| ≤ |f x|) :
    L2Bound A g := by
  refine ⟨hg,hf.nonneg,le_trans ?_ hf.bound⟩
  apply integral_mono hg.sq hf.toTest.sq
  intro x
  exact sq_le_sq.mpr (h x)

lemma mul (hf : L2Bound A f) (hg : ContDiff ℝ ∞ g) (hb : ∀ x, |g x| ≤ B) :
    L2Bound (B*A) (f*g) := by
  have hp := (abs_nonneg _).trans (hb 0)
  have hh := hf.smul B
  rw [abs_of_nonneg hp] at hh
  apply hh.majorize (hf.toTest.mul hg)
  intro x
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hp,Pi.mul_apply,abs_mul,mul_comm B]
  exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

lemma mul_left (hf : L2Bound A f) (hg : ContDiff ℝ ∞ g) (hb : ∀ x, |g x| ≤ B) :
    L2Bound (B*A) (g*f) := by rw [mul_comm g f]; exact hf.mul hg hb

lemma sum {ι : Type*} (s : Finset ι) (f : ι → Scalar) (A : ι → ℝ)
    (h : ∀ i ∈ s, L2Bound (A i) (f i)) :
    L2Bound (∑ i ∈ s, A i) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end L2Bound

lemma Test.bounded {f : Scalar} (hf : Test f) : L2Bound (Real.sqrt (square f)) f :=
  ⟨hf,Real.sqrt_nonneg _,(Real.sq_sqrt (square_nonneg _)).ge⟩

end Wave
end Vacuum.Repair
