module

public import Vacuum.Geometry.ShellRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Quadratic bounds for the finite linear combinations in the Bianchi
error rows. Constants are kept explicit and avoid assumptions on
phase alignment.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Shell

open Complex

theorem norm_add (a b : ℂ) : normSq (a+b) ≤ 2*normSq a+2*normSq b := by
  simp only [normSq_apply,add_re,add_im]
  nlinarith [sq_nonneg (a.re-b.re),sq_nonneg (a.im-b.im)]

theorem norm_sub (a b : ℂ) : normSq (a-b) ≤ 2*normSq a+2*normSq b := by
  simp only [normSq_apply,sub_re,sub_im]
  nlinarith [sq_nonneg (a.re+b.re),sq_nonneg (a.im+b.im)]

theorem norm_three (a b c : ℂ) :
    normSq (a+b-c) ≤ 4*(normSq a+normSq b+normSq c) := by
  linarith only [norm_sub (a+b) c,norm_add a b,normSq_nonneg c]

theorem norm_four (a b c d : ℂ) :
    normSq (a-b+c-d) ≤ 4*(normSq a+normSq b+normSq c+normSq d) := by
  rw [show a-b+c-d = (a-b)+(c-d) by ring]
  linarith only [norm_add (a-b) (c-d),norm_sub a b,norm_sub c d]

theorem norm_five (a b c d e : ℂ) :
    normSq (a+b+c-d+e) ≤ 8*(normSq a+normSq b+normSq c+normSq d+normSq e) := by
  rw [show a+b+c-d+e = (a+b)+(c-d)+e by ring]
  linarith only [norm_add ((a+b)+(c-d)) e,norm_add (a+b) (c-d),norm_add a b,
    norm_sub c d,normSq_nonneg e]

theorem norm_three' (a b c : ℂ) :
    normSq (a-b+c) ≤ 4*(normSq a+normSq b+normSq c) := by
  linarith only [norm_add (a-b) c,norm_sub a b,normSq_nonneg c]

theorem norm_two_mul (a : ℂ) : normSq (2*a) = 4 * normSq a := by
  simp [normSq_apply]; ring

theorem norm_neg_two_mul (a : ℂ) : normSq (-2*a) = 4 * normSq a := by
  simp [normSq_apply]; ring

theorem norm_three_mul (a : ℂ) : normSq (3*a) = 9 * normSq a := by
  simp [normSq_apply]; ring

theorem norm_neg_three_mul (a : ℂ) : normSq (-3*a) = 9 * normSq a := by
  simp [normSq_apply]; ring

theorem norm_four_mul (a : ℂ) : normSq (4*a) = 16 * normSq a := by
  simp [normSq_apply]; ring

theorem norm_neg_four_mul (a : ℂ) : normSq (-4*a) = 16 * normSq a := by
  simp [normSq_apply]; ring

theorem norm_linear (a b : ℂ) {A : ℝ} (ha : normSq a ≤ A) (hb : normSq b ≤ A) :
    normSq (4*a-b) ≤ 64*A ∧ normSq (4*a-2*b) ≤ 64*A ∧
    normSq (2*a-2*b) ≤ 64*A ∧ normSq (2*a+2*b) ≤ 64*A ∧
    normSq (2*a+4*b) ≤ 64*A ∧ normSq (a+4*b) ≤ 64*A := by
  have ht := norm_sub (4*a) b
  have ht' := norm_sub (4*a) (2*b)
  have hh := norm_sub (2*a) (2*b)
  have hh' := norm_add (2*a) (2*b)
  have hl := norm_add (2*a) (4*b)
  have hl' := norm_add a (4*b)
  simp only [norm_two_mul,norm_four_mul] at ht ht' hh hh' hl hl'
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith [normSq_nonneg a]

end Vacuum.Geometry.Spin.Shell
