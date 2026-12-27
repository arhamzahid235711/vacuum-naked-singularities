module

public import Vacuum.Geometry.IterLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A simultaneous high/low estimate. No norm of a top derivative in a
strong topology is required. The explicit constant is only a function
of the word length. Further weights may be inserted after this step.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter Complex Shell
open scoped Topology

variable {x : Vec} {f g : Scalar} {n : ℕ} {I : List Slot} {A : ℝ}

theorem iter_product (hf : ContDiffAt ℝ I.length f x) (hg : ContDiffAt ℝ I.length g x)
    (ha : ∀ J K : List Slot, J.length+K.length ≤ I.length →
      normSq (iter J f x)*normSq (iter K g x) ≤ A) :
    normSq (iter I (fun y => f y * g y) x) ≤ 4^I.length * A := by
  induction I using List.reverseRecOn generalizing f g with
  | nil => simpa [iter] using ha [] [] le_rfl
  | append_singleton I i ih =>
    simp only [List.length_append,List.length_singleton] at hf hg ha ⊢
    have hd := du_reg hf i
    have he := du_reg hg i
    have hj : ContDiffAt ℝ I.length f x := hf.of_le (Nat.cast_le.mpr (by omega))
    have hk : ContDiffAt ℝ I.length g x := hg.of_le (Nat.cast_le.mpr (by omega))
    have hm : du i (fun y => f y * g y) =ᶠ[𝓝 x]
        fun y => du i f y * g y + f y * du i g y := by
      filter_upwards [hf.eventually (Inputs.finite _),hg.eventually (Inputs.finite _)] with y ha hb
      exact D_product (ha.differentiableAt (by simp)) (hb.differentiableAt (by simp)) _
    have hl := ih hd hk (by
      intro J K hh
      simpa only [iter_append,iter] using ha (J++[i]) K (by simp; omega))
    have hr := ih hj he (by
      intro J K hh
      simpa only [iter_append,iter] using ha J (K++[i]) (by simp; omega))
    rw [iter_append,show iter [i] (fun y => f y*g y) = du i (fun y => f y*g y) from rfl,
      iter_congr hm,iter_add (hd.mul hk) (hj.mul he) le_rfl,pow_succ]
    apply (norm_add ..).trans
    linarith only [hl,hr]

def productConstant (n : ℕ) : ℝ := (bundle n).card * (4:ℝ)^n

theorem productConstant_nonneg (n : ℕ) : 0 ≤ productConstant n := by
  unfold productConstant
  positivity

theorem sumSq_product (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (ha : ∀ J K : List Slot, J.length+K.length ≤ n →
      normSq (iter J f x)*normSq (iter K g x) ≤ A) :
    sumSq n (fun y => f y * g y) x ≤ productConstant n * A := by
  have hh : 0 ≤ A := (mul_nonneg (normSq_nonneg _) (normSq_nonneg _)).trans
    (ha [] [] (Nat.zero_le _))
  have h (I : List Slot) (hi : I ∈ bundle n) :
      normSq (iter I (fun y => f y * g y) x) ≤ 4^n * A := by
    have hs := (mem_bundle n I).mp hi
    apply (iter_product (I:=I) (hf.of_le (Nat.cast_le.mpr hs))
      (hg.of_le (Nat.cast_le.mpr hs)) (fun J K h => ha J K (h.trans hs))).trans
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) hh
  apply (Finset.sum_le_sum h).trans_eq
  rw [Finset.sum_const,nsmul_eq_mul,productConstant,mul_assoc]

theorem sumSq_rough (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    sumSq n (fun y => f y * g y) x ≤ productConstant n * (sumSq n f x * sumSq n g x) := by
  apply sumSq_product hf hg
  intro I J hh
  exact mul_le_mul (sumSq_ge (I:=I) (by omega) _ _) (sumSq_ge (I:=J) (by omega) _ _)
    (normSq_nonneg _) (sumSq_nonneg ..)

theorem sumSq_tame (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    sumSq n (fun y => f y * g y) x ≤ productConstant n *
      (sumSq (low n) f x * sumSq n g x + sumSq n f x * sumSq (low n) g x) := by
  apply sumSq_product hf hg
  intro I J hh
  rcases low_split (n:=n) (hh.trans (Nat.le_succ _)) with ha|ha
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (sumSq_nonneg ..) (sumSq_nonneg ..))
    exact mul_le_mul (sumSq_ge ha _ _) (sumSq_ge (I:=J) (by omega) _ _)
      (normSq_nonneg _) (sumSq_nonneg ..)
  · apply le_add_of_nonneg_of_le (mul_nonneg (sumSq_nonneg ..) (sumSq_nonneg ..))
    exact mul_le_mul (sumSq_ge (I:=I) (by omega) _ _) (sumSq_ge ha _ _)
      (normSq_nonneg _) (sumSq_nonneg ..)

end Vacuum.Geometry.Spin.Spherical.Calc
