module

public import Vacuum.Geometry.CommutedShell
import Mathlib.Tactic.Linarith

/-!
Linear, product and order identities for the ordinary conormal word
norms. All estimates are taken at a single point.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter Complex Shell
open scoped Topology ComplexConjugate

variable {x : Vec} {f g : Scalar} {n k : ℕ} {I : List Slot}

theorem iter_congr (he : f =ᶠ[𝓝 x] g) (I : List Slot) : iter I f x = iter I g x := by
  induction I generalizing x with
  | nil => exact he.self_of_nhds
  | cons i I ih =>
    exact D_congr ((eventually_eventually_nhds.mpr he).mono fun _ hy => ih hy) _

theorem iter_append (I J : List Slot) (f : Scalar) :
    iter (I++J) f = iter I (iter J f) := by
  induction I with
  | nil => rfl
  | cons i I ih => simp only [List.cons_append,iter,ih]

theorem iter_add (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (hi : I.length ≤ n) : iter I (fun y => f y + g y) x = iter I f x + iter I g x := by
  induction I generalizing x with
  | nil => rfl
  | cons i I ih =>
    have ht : I.length < n := hi
    have he : iter I (fun y => f y + g y) =ᶠ[𝓝 x] (fun y => iter I f y + iter I g y) := by
      filter_upwards [hf.eventually (Inputs.finite _),hg.eventually (Inputs.finite _)] with y hf' hg'
      exact ih hf' hg' ht.le
    exact (D_congr he _).trans (D_add _ (iter_diff I hf ht) (iter_diff I hg ht))

theorem iter_linear (L : ℂ →L[ℝ] ℂ) (hf : ContDiffAt ℝ n f x)
    (hi : I.length ≤ n) : iter I (fun y => L (f y)) x = L (iter I f x) := by
  induction I generalizing x with
  | nil => rfl
  | cons i I ih =>
    have ht : I.length < n := hi
    have he : iter I (fun y => L (f y)) =ᶠ[𝓝 x] (L ∘ iter I f) := by
      filter_upwards [hf.eventually (Inputs.finite _)] with y hf'
      exact ih hf' ht.le
    rw [iter,du,D_congr he]
    exact DFunLike.congr_fun (L.hasFDerivAt.comp x (iter_diff I hf ht).hasFDerivAt).fderiv _

theorem sumSq_congr (he : f =ᶠ[𝓝 x] g) (n : ℕ) : sumSq n f x = sumSq n g x :=
  Finset.sum_congr rfl fun i _ => congrArg normSq (iter_congr he i)

theorem sumSq_mono (hk : k ≤ n) (f : Scalar) (x : Vec) : sumSq k f x ≤ sumSq n f x := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact fun i hi => (mem_bundle _ _).mpr (((mem_bundle _ _).mp hi).trans hk)
  · exact fun _ _ _ => normSq_nonneg _

theorem sumSq_add (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    sumSq n (fun y => f y + g y) x ≤ 2 * sumSq n f x + 2 * sumSq n g x := by
  rw [sumSq,sumSq,sumSq,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [iter_add hf hg ((mem_bundle n i).mp hi)]
  exact norm_add .. 

theorem sumSq_cnj (hf : ContDiffAt ℝ n f x) :
    sumSq n (fun y => conj (f y)) x = sumSq n f x := by
  apply Finset.sum_congr rfl
  intro i hi
  have he : iter i (fun y => conj (f y)) x = conj (iter i f x) :=
    iter_linear conjCLE.toContinuousLinearMap hf ((mem_bundle _ _).mp hi)
  rw [he,normSq_conj]

theorem sumSq_const (c : ℂ) (hf : ContDiffAt ℝ n f x) :
    sumSq n (fun y => c * f y) x = normSq c * sumSq n f x := by
  rw [sumSq,sumSq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he : iter i (fun y => c * f y) x = c * iter i f x :=
    iter_linear (c • ContinuousLinearMap.id ℝ ℂ) hf ((mem_bundle _ _).mp hi)
  rw [he,normSq_mul]

end Vacuum.Geometry.Spin.Spherical.Calc
