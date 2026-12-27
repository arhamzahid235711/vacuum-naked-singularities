module

public import Vacuum.Geometry.Lorentz

/-! Ordered partial derivatives in the physical four-coordinate chart.
Direction zero is the affine derivative. A word is ordered from outermost
differentiation to innermost. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry

def jet : List (Fin 4) → (Vec → ℝ) → Vec → ℝ
  | [], f => f
  | i :: w, f => D (axis i) (jet w f)

@[simp] theorem jet_nil (f : Vec → ℝ) : jet [] f = f := rfl

@[simp] theorem jet_cons (i : Fin 4) (w : List (Fin 4)) (f : Vec → ℝ) :
    jet (i :: w) f = D (axis i) (jet w f) := rfl

theorem jet_regular {f : Vec → ℝ} {x : Vec} {k m : ℕ}
    (w : List (Fin 4)) (hf : ContDiffAt ℝ k f x) (hlt : m + w.length ≤ k) :
    ContDiffAt ℝ m (jet w f) x := by
  induction w generalizing m with
  | nil => exact hf.of_le (by exact_mod_cast (show m ≤ k by simpa using hlt))
  | cons i w ih =>
    rw [jet_cons]
    refine D_regular _ (ih (m := m + 1) ?_) ?_
    · simp only [List.length_cons] at hlt
      omega
    · simp

end Vacuum.Cap
