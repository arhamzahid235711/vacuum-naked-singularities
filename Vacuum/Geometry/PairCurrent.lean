module

public import Vacuum.Geometry.FrameDivergence
public import Vacuum.Geometry.SpinCorrected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The pairwise current of MS-2b. The two entries need not be adjacent
components of the same field. This permits the correction on pair 1.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

open Complex
open scoped ComplexConjugate

/-- The real and opposite imaginary parts of −2 ā b. -/
def side₁ (a b : ℂ) : ℝ := -2 * (conj a * b).re

def side₂ (a b : ℂ) : ℝ := 2 * (conj a * b).im

def pairCurrent (E : Tetrad) (f g : Vec → ℂ) (x : Vec) : Vec :=
  normSq (f x) • E 1 x + normSq (g x) • E 0 x +
    side₁ (f x) (g x) • E 2 x + side₂ (f x) (g x) • E 3 x

theorem side_square (a b : ℂ) : side₁ a b ^ 2 + side₂ a b ^ 2 = 4 * normSq a * normSq b := by
  simp [side₁,side₂,normSq_apply]
  ring

variable {M : Lorentz} {E : Tetrad} {x : Vec} (f g : Vec → ℂ)

theorem NullAt.current_pairings (h : NullAt M E x) :
    M.g x (pairCurrent E f g x) (E 0 x) = -2 * normSq (f x) ∧
    M.g x (pairCurrent E f g x) (E 1 x) = -2 * normSq (g x) ∧
    M.g x (pairCurrent E f g x) (E 2 x) = side₁ (f x) (g x) ∧
    M.g x (pairCurrent E f g x) (E 3 x) = side₂ (f x) (g x) := by
  simp [pairCurrent,h.gram,normalGram,mul_comm]

theorem NullAt.current_null (h : NullAt M E x) :
    M.g x (pairCurrent E f g x) (pairCurrent E f g x) = 0 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h.current_pairings f g
  conv_lhs => rhs; unfold pairCurrent
  simp only [map_add,map_smul,smul_eq_mul,h₀,h₁,h₂,h₃]
  linear_combination side_square (f x) (g x)

theorem NullAt.current_future (h : NullAt M E x) :
    M.g x (pairCurrent E f g x) (E 0 x + E 1 x) = -2 * (normSq (f x) + normSq (g x)) := by
  obtain ⟨h₀,h₁,-⟩ := h.current_pairings f g
  rw [map_add,h₀,h₁,mul_add]

theorem NullAt.current_zero (h : NullAt M E x) :
    pairCurrent E f g x = 0 ↔ f x = 0 ∧ g x = 0 := by
  constructor
  · intro he
    obtain ⟨h₀,h₁,-⟩ := h.current_pairings f g
    rw [he,map_zero,zero_apply] at h₀ h₁
    exact ⟨normSq_eq_zero.mp (by linarith),normSq_eq_zero.mp (by linarith)⟩
  · rintro ⟨hf,hg⟩
    simp [pairCurrent,side₁,side₂,hf,hg]

/-- Positivity of the null dual cone pairing in components. -/
theorem current_cone {u v s t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : s^2+t^2 ≤ u*v) (a b : ℂ) :
    0 ≤ normSq a*v + normSq b*u + side₁ a b*s + side₂ a b*t := by
  let p := side₁ a b
  let q := side₂ a b
  have hp : p^2+q^2 = 4 * normSq a * normSq b := side_square a b
  have hc' := mul_le_mul_of_nonneg_left hc (show 0 ≤ p^2+q^2 by positivity)
  have hs : (p*s+q*t)^2 ≤ (normSq a*v+normSq b*u)^2 := by
    calc
      _ ≤ (p^2+q^2)*(s^2+t^2) := by nlinarith [sq_nonneg (p*t-q*s)]
      _ ≤ (p^2+q^2)*(u*v) := hc'
      _ ≤ _ := by rw [hp]; nlinarith [sq_nonneg (normSq a*v-normSq b*u)]
  have hn := add_nonneg (mul_nonneg (normSq_nonneg a) hv) (mul_nonneg (normSq_nonneg b) hu)
  have ht : -(normSq a*v+normSq b*u) ≤ p*s + q*t := by nlinarith
  change 0 ≤ normSq a*v + normSq b*u + p*s + q*t
  linarith

/-- A possibly tilted time function controls both entries. The condition
on the covector is a quantitative timelike inequality in the null frame. -/
theorem current_lower (E : Tetrad) (x : Vec) (τ : Covec) (c : ℝ)
    (hn : c ≤ τ (E 0 x)) (hl : c ≤ τ (E 1 x))
    (hc : τ (E 2 x)^2 + τ (E 3 x)^2 ≤ (τ (E 0 x)-c) * (τ (E 1 x)-c)) :
    c * (normSq (f x)+normSq (g x)) ≤ τ (pairCurrent E f g x) := by
  simp only [pairCurrent,map_add,map_smul,smul_eq_mul]
  linarith only [current_cone (sub_nonneg.mpr hn) (sub_nonneg.mpr hl) hc (f x) (g x)]

theorem current_upper (E : Tetrad) (x : Vec) (τ : Covec) (C : ℝ)
    (hn : τ (E 0 x) ≤ C) (hl : τ (E 1 x) ≤ C)
    (hc : τ (E 2 x)^2 + τ (E 3 x)^2 ≤ (C-τ (E 0 x)) * (C-τ (E 1 x))) :
    τ (pairCurrent E f g x) ≤ C * (normSq (f x)+normSq (g x)) := by
  have hs : (-τ (E 2 x))^2 + (-τ (E 3 x))^2 ≤ (C-τ (E 0 x)) * (C-τ (E 1 x)) := by
    simpa only [neg_sq] using hc
  simp only [pairCurrent,map_add,map_smul,smul_eq_mul]
  linarith only [current_cone (sub_nonneg.mpr hn) (sub_nonneg.mpr hl) hs (f x) (g x)]

end Vacuum.Geometry.Spin
