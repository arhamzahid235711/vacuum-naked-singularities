module

public import Vacuum.Geometry.AlgebraicCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Pointwise nonlinear shell inequality in terms of the actual fields
from (7)–(10). The coefficient low sum is used quadratically against
full curvature. The full coefficient sum is used only against low
curvature and low coefficients. The final three sums are exactly (10).
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Shell

def productInput (n : ℕ) (M : Lorentz) (E : Tetrad) (x : Vec) :=
  geometrySum (low n) M E x * curvatureSum n (W M E) x +
  geometrySum n M E x * curvatureSum (low n) (W M E) x +
  mag (-(5/6)) x * (geometrySum n M E x * geometrySum (low n) M E x)

def derivativeInput (n : ℕ) (M : Lorentz) (E : Tetrad) (x : Vec) :=
  sumSq n (du 0 (correction M E)) x + sumSq n (du 2 (correction M E)) x +
  sumSq n (du 3 (correction M E)) x

def shellInput (n : ℕ) (B : ℝ) (M : Lorentz) (E : Tetrad) (x : Vec) :=
  (1+B^2) * productInput n M E x + B^2 * derivativeInput n M E x

variable {K : Set Vec} {x : Vec} {n : ℕ}

theorem derivativeInput_nonneg (n : ℕ) (M : Lorentz) (E : Tetrad) (x : Vec) :
    0 ≤ derivativeInput n M E x :=
  add_nonneg (add_nonneg (sumSq_nonneg ..) (sumSq_nonneg ..)) (sumSq_nonneg ..)

theorem derivative_cost (n : ℕ) (M : Lorentz) (E : Tetrad) (x : Vec) :
    Repair.derivativeCost n (correction M E) x =
      sumSq n (correction M E) x + derivativeInput n M E x := by
  unfold Repair.derivativeCost derivativeInput
  ring

theorem physical_estimate (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s : Site n, s.x ∈ K → ∀ B : ℝ,
      physicalCost n B s.M s.E s.x ≤ D * shellInput n B s.M s.E s.x := by
  obtain ⟨A,hA,ha⟩ := source_estimate n hc hk
  obtain ⟨C,hC,he⟩ := scalar_cost n hc hk
  refine ⟨A+1+C,by positivity,fun s hs B => ?_⟩
  have hh := he s hs
  have hp := mul_le_mul_of_nonneg_left
    ((Repair.scalarCost_lower n (correction s.M s.E) s.annular).trans hh) (sq_nonneg B)
  have hn := mul_nonneg (sq_nonneg B) s.products_nonneg
  have hd := mul_nonneg (sq_nonneg B) (derivativeInput_nonneg n s.M s.E s.x)
  unfold physicalCost correctionCost shellInput
  rw [derivative_cost,show productInput n s.M s.E s.x = s.products from rfl]
  linarith only [ha s hs,s.defect,hh,hp,hn,mul_nonneg hA hn,mul_nonneg hA hd,mul_nonneg hC hd]

/-- Arbitrary commutation order at a true vacuum point. The implicit
constant is fixed before the spacetime, frame and angular bound. -/
theorem nonlinear_shell (J : List Mode) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {M : Lorentz} {E : Tetrad} {x : Vec} {δ B : ℝ},
      x ∈ K → ClassicalAt M E J.length x →
      SmallGeometry M E (coord 0) (coord 1) x (polar x) δ →
      δ ≤ 1/16384 → δ ≤ B → AngularBound E x B →
      geometrySum (low J.length) M E x ≤ 1 →
      ∀ C : Cutoff,
      M.divergence (wordCurrent J C M E) x + C.μ/256 * wordDensity J M E x ≤
        D * shellInput J.length B M E x := by
  obtain ⟨A,hA,ha⟩ := commuted_shell J hc hk
  obtain ⟨R,hR,hr⟩ := physical_estimate J.length hc hk
  refine ⟨A*R,mul_nonneg hA hR,?_⟩
  intro M E x δ B hx h he hh hb hf hg C
  rw [mul_assoc]
  exact (ha hx h he hh hb hf C).trans
    (mul_le_mul_of_nonneg_left (hr ⟨M,E,x,h,hg⟩ hx B) hA)

end Vacuum.Geometry.Spin.Spherical.Calc
