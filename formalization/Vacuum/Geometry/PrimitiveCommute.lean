module

public import Vacuum.Geometry.ConormalTame
public import Vacuum.Geometry.PrimitiveAverage
import Mathlib.Tactic.Linarith

/-!
Move the affine derivative across each conormal word. Appending a
normal conormal generator contributes one term of lower order. An
explicit bound avoids a coefficient depending on the length of
the angular chart or any distance to the optical front.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter Complex Shell
open scoped Topology

variable {x : Vec} {f : Scalar} {I : List Slot} {n : ℕ} {A : ℝ}

theorem normal_word (hf : ContDiffAt ℝ (↑(I.length+1:ℕ)) f x)
    (ha : ∀ J : List Slot, J.length ≤ I.length → normSq (iter J (normal f) x) ≤ A) :
    normSq (normal (iter I f) x) ≤ 4^I.length * A := by
  induction I using List.reverseRecOn generalizing f A with
  | nil => simpa [iter] using ha [] le_rfl
  | append_singleton I i ih =>
    simp only [List.length_append,List.length_singleton] at hf ha ⊢
    have hn := normal_reg hf (n:=I.length+1) (by omega)
    have hd := du_reg hn i
    have he : normal (du i f) =ᶠ[𝓝 x]
        fun y => du i (normal f) y + if i=0 then normal f y else 0 := by
      filter_upwards [hf.eventually (Inputs.finite _)] with y hy
      exact normal_du (hy.of_le (by exact_mod_cast (show 2 ≤ I.length+1+1 by omega))) i
    have hj (J : List Slot) (hJ : J.length ≤ I.length) :
        normSq (iter J (normal (du i f)) x) ≤ 4 * A := by
      have hv : normSq (iter J (du i (normal f)) x) ≤ A := by
        simpa only [iter_append,iter] using ha (J++[i]) (by simp; omega)
      have ht := ha J (by omega)
      rw [iter_congr he]
      by_cases hi : i=0
      · simp only [ite_eq_left hi]
        rw [iter_add hd (hn.of_le (Nat.cast_le.mpr (Nat.le_succ I.length))) hJ]
        apply (norm_add ..).trans
        linarith only [hv,ht]
      · simp only [ite_eq_right hi,add_zero]
        linarith only [hv,normSq_nonneg (iter J (du i (normal f)) x)]
    rw [iter_append,pow_succ,mul_assoc]
    exact ih (du_reg hf i) hj

theorem normal_word_le (hf : ContDiffAt ℝ (↑(n+1:ℕ)) f x) (hi : I.length ≤ n) :
    normSq (normal (iter I f) x) ≤ 4^n * sumSq n (normal f) x := by
  apply (normal_word (I:=I) (hf.of_le (Nat.cast_le.mpr (by omega)))
    (fun _ hj => sumSq_ge (hj.trans hi) _ _)).trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (sumSq_nonneg ..)

theorem normal_sum_le (hf : ContDiffAt ℝ (↑(n+1:ℕ)) f x) :
    (∑ I ∈ bundle n, normSq (normal (iter I f) x)) ≤
      productConstant n * sumSq n (normal f) x := by
  apply (Finset.sum_le_sum (s:=bundle n) fun I h => normal_word_le hf ((mem_bundle n I).mp h)).trans
  simp [productConstant,mul_assoc]

end Vacuum.Geometry.Spin.Spherical.Calc
