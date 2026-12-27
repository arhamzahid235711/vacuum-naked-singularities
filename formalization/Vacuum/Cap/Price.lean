module

public import Vacuum.Cap.AngularCorrection

/-! Separation of the mixed extreme curvature from integrable
pointwise costs. The singular envelope has exponent −5/6. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex

def extreme (Z : Vec → Pack) (x : Vec) (s : ℝ) :=
  power s * (normSq (Z x 0) + conormalSquare (fun y => Z y 0) x)

theorem extreme_nonneg (Z : Vec → Pack) (x : Vec) (s : ℝ) : 0 ≤ extreme Z x s :=
  mul_nonneg (Band.pow_nonneg _) (add_nonneg (normSq_nonneg _) (conormal_nonneg _ _))

theorem extreme_value (Z : Vec → Pack) (x : Vec) (s : ℝ) :
    power s * normSq (Z x 0) ≤ extreme Z x s :=
  mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (conormal_nonneg _ _)) (Band.pow_nonneg _)

structure Light (Z : Vec → Pack) (x : Vec) (s ε : ℝ) : Prop where
  value : ∀ i, i ≠ 0 → normSq (Z x i) ≤ ε^2 * weak s
  derivative : ∀ i, i ≠ 0 → conormalSquare (fun y => Z y i) x ≤ ε^2 * weak s

variable {M N : Lorentz} {E F : Tetrad} {x : Vec} {A B s ε : ℝ}
    {Z : Vec → Pack}

theorem Light.principal (h : Light Z x s ε) (hs : Band s) :
    principalNorm s Z x ≤ extreme Z x s + 4*ε^2*envelope s := by
  have h' (i : Fin 5) (hi : i ≠ 0) :=
    (h.derivative i hi).trans (mul_le_mul_of_nonneg_left (weak_env hs) (sq_nonneg _))
  unfold principalNorm extreme
  dsimp only
  linarith only [h' 1 (by decide),h' 2 (by decide),h' 3 (by decide),h' 4 (by decide),
    mul_nonneg (Band.pow_nonneg s) (normSq_nonneg (Z x 0))]

theorem Light.weyl (h : Light Z x s ε) (hs : Band s) :
    density s (Z x) ≤ extreme Z x s + 4*ε^2*envelope s := by
  have h' (i : Fin 5) (hi : i ≠ 0) :
      singular s * normSq (Z x i) ≤ ε^2*envelope s := by
    rw [← weak_envelope hs,mul_left_comm (ε^2)]
    exact mul_le_mul_of_nonneg_left (h.value i hi) (zero_le_one.trans hs.strong)
  have h₁ := (h.value 1 (by decide)).trans
    (mul_le_mul_of_nonneg_left (weak_env hs) (sq_nonneg _))
  unfold density
  linarith only [h₁,h' 2 (by decide),h' 3 (by decide),h' 4 (by decide),extreme_value Z x s]

theorem light_buffer (hs : Band s) (h : Light (W M E) x s ε)
    (g : Shape M E x s ε) (he : ε^2 ≤ 1) :
    buffer s (W M E x) (correction M E x) ≤ extreme (W M E) x s + 5*ε^2*envelope s := by
  have hc := mul_le_mul_of_nonneg_left (correction_small g he) (zero_le_one.trans hs.strong)
  rw [mul_left_comm,weak_envelope hs] at hc
  unfold buffer
  linarith only [h.weyl hs,hc]

/-- The squared quantities to be integrated in the annular energy.
The only non-pointwise coefficient is extreme Z x s. -/
def price (M N : Lorentz) (E F : Tetrad) (x : Vec) (s ε A B : ℝ) :=
  ε^2*density s (W M E x-W N F x) + ε^2*shapeCost M N E F x s +
    (A+B^2)*(ε^2*envelope s + extreme (W N F) x s)

theorem price_bounds (M N : Lorentz) (E F : Tetrad) (x : Vec) (s ε B : ℝ)
    (ha : 0 ≤ A) :
    let R := price M N E F x s ε A B
    0 ≤ R ∧ ε^2*density s (W M E x-W N F x) ≤ R ∧
    ε^2*shapeCost M N E F x s ≤ R ∧
    ε^2*A*envelope s ≤ R ∧ A*power s*normSq (W N F x 0) ≤ R ∧
    A*(extreme (W N F) x s + 5*ε^2*envelope s) ≤ 5*R ∧
    B^2*(extreme (W N F) x s + 4*ε^2*envelope s) ≤ 4*R := by
  have h₁ := mul_nonneg (sq_nonneg ε) (density_nonnegative s (W M E x-W N F x))
  have h₂ := mul_nonneg (sq_nonneg ε) (shapeCost_nonneg M N E F x s)
  have h₃ := mul_nonneg ha (mul_nonneg (sq_nonneg ε) (envelope_nonneg s))
  have h₄ := mul_nonneg ha (extreme_nonneg (W N F) x s)
  have h₅ := mul_nonneg (sq_nonneg B) (mul_nonneg (sq_nonneg ε) (envelope_nonneg s))
  have h₆ := mul_nonneg (sq_nonneg B) (extreme_nonneg (W N F) x s)
  have h₇ := mul_le_mul_of_nonneg_left (extreme_value (W N F) x s) ha
  dsimp only [price]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇]

end Vacuum.Cap.Comparison
