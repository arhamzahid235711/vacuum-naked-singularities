module

public import Vacuum.Geometry.ShellClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The frame and shift errors in the physical divergence. The incoming
divergence may lose the full factor |s|^(−1/2), which is larger than
the |s|^(−1/6) allowed by the connection bootstrap.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Shell

open Complex

/-- Closeness only of the coefficients which occur in the weight and
frame derivatives. The errors in the two Bianchi rows are kept separate. -/
structure Close (M : Lorentz) (E : Tetrad) (u v : Vec → ℝ) (x : Vec) (U : Polar)
    (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  L : |D (E 1 x) u x| ≤ ε * |ratio u v x|
  first : |D (E 2 x) u x| ≤ ε * |ratio u v x|
  second : |D (E 3 x) u x| ≤ ε * |ratio u v x|
  divL : |v x * (M.divergence (E 1) x - 2*U.ρ)| ≤ ε
  divN : |v x * (M.divergence (E 0) x + 2*U.ρ)| ≤ ε * singular (ratio u v x)
  div₁ : |v x * (M.divergence (E 2) x - U.q)| ≤ ε
  div₂ : |v x * (M.divergence (E 3) x + U.p)| ≤ ε

def pairDensity (s : ℝ) (a b : ℂ) := normSq a + singular s * normSq b

theorem side_bound (a b : ℂ) :
    |side₁ a b| ≤ normSq a + normSq b ∧ |side₂ a b| ≤ normSq a + normSq b := by
  have he := side_square a b
  have hn := add_nonneg (normSq_nonneg a) (normSq_nonneg b)
  have hm := sq_nonneg (normSq a-normSq b)
  constructor
  · nlinarith [sq_abs (side₁ a b),sq_nonneg (side₂ a b)]
  · nlinarith [sq_abs (side₂ a b),sq_nonneg (side₁ a b)]

variable {M : Lorentz} {E : Tetrad} {u v : Vec → ℝ} {x : Vec} {U : Polar} {ε s : ℝ}

theorem Band.density_lower (h : Band s) (a b : ℂ) :
    normSq a + normSq b ≤ pairDensity s a b :=
  add_le_add le_rfl (le_mul_of_one_le_left (normSq_nonneg b) h.strong)

theorem density_nonneg (s : ℝ) (a b : ℂ) : 0 ≤ pairDensity s a b :=
  add_nonneg (normSq_nonneg _) (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (normSq_nonneg _))

theorem Close.shift (e : Close M E u v x U ε) (h : ChartAt M E u v x)
    (C : Cutoff) (i : Slot) (a b : ℂ) :
    |C.shiftTerm E u x (ratio u v x) i a b| ≤
      12*ε*C.k (ratio u v x) i * pairDensity (ratio u v x) a b := by
  let s := ratio u v x
  have hl := h.band.density_lower a b
  have he : |D (E 1 x) u x * normSq a + D (E 2 x) u x * side₁ a b +
      D (E 3 x) u x * side₂ a b| ≤ 3 * (ε * |s|) * pairDensity s a b := by
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (normSq_nonneg a)]
    have hn := mul_nonneg e.nonneg (abs_nonneg (ratio u v x))
    have e₁ := mul_le_mul e.L
      ((le_add_of_nonneg_right (normSq_nonneg b)).trans hl) (normSq_nonneg a) hn
    have e₂ := mul_le_mul e.first ((side_bound a b).1.trans hl) (abs_nonneg _) hn
    have e₃ := mul_le_mul e.second ((side_bound a b).2.trans hl) (abs_nonneg _) hn
    dsimp only [s]
    linarith only [e₁,e₂,e₃]
  unfold Cutoff.shiftTerm
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans
  have hd := mul_le_mul_of_nonneg_right (C.dF_bound h.band i)
    (mul_nonneg e.nonneg (density_nonneg s a b))
  dsimp only [s] at *
  linarith only [hd]

theorem Close.frame (e : Close M E u v x U ε) (h : ChartAt M E u v x) (a b : ℂ) :
    |v x * frameError M E x U a b| ≤ 4 * ε * pairDensity (ratio u v x) a b := by
  have hl := h.band.density_lower a b
  have e₁ := mul_le_mul ((le_add_of_nonneg_right (normSq_nonneg b)).trans hl)
    e.divL (abs_nonneg _) (density_nonneg _ _ _)
  have e₂ := mul_le_mul_of_nonneg_left e.divN (normSq_nonneg b)
  have e₃ := mul_le_mul ((side_bound a b).1.trans hl)
    e.div₁ (abs_nonneg _) (density_nonneg _ _ _)
  have e₄ := mul_le_mul ((side_bound a b).2.trans hl)
    e.div₂ (abs_nonneg _) (density_nonneg _ _ _)
  have et : normSq b * (ε * singular (ratio u v x)) ≤
      pairDensity (ratio u v x) a b * ε := by
    unfold pairDensity
    nlinarith [mul_nonneg e.nonneg (normSq_nonneg a)]
  unfold frameError
  rw [mul_add,mul_add,mul_add]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  apply (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans
  simp only [abs_mul,abs_of_nonneg (normSq_nonneg _)] at e₁ e₂ e₃ e₄ ⊢
  linarith only [e₁,e₂,e₃,e₄,et]

theorem Close.frame_term (e : Close M E u v x U ε) (h : ChartAt M E u v x)
    (C : Cutoff) (i : Slot) (a b : ℂ) :
    C.weights u v x i * frameError M E x U a b ≤
      8*ε*C.k (ratio u v x) i * pairDensity (ratio u v x) a b := by
  rw [Cutoff.weights,mul_comm (v x),mul_assoc]
  have hf := e.frame h a b
  have he := mul_le_mul (C.F_upper h.band i) hf (abs_nonneg _)
    (mul_nonneg (by norm_num) (C.k_nonneg _ _))
  apply (mul_le_mul_of_nonneg_left (le_abs_self _) (C.F_nonneg h.band i)).trans
  apply he.trans_eq
  ring

end Vacuum.Geometry.Spin.Shell
