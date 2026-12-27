module

public import Vacuum.Instability.Normal
public import Vacuum.Band.Marked
public import Vacuum.Rough.Separation

/-!
# Optical data taken from the physical exponential map

For an affine scalar or tensor the origin is the common vertex.
The weighted distance is written with uniform inequalities, with the
direction quantifier outside the integral. The scalar constraint and
the derivative of the shear are also tested across an exceptional cut.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Instability
open Geometry Global

open Optical
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Cone
variable (M : Cone)

def cut (ξ : Sky) (s : ℝ) := M.data ξ s 0
def radius (ξ : Sky) : ℝ → ℝ := area ∘ M.cut ξ
def S (ξ : Sky) := cutShear (M.cut ξ)
def tidal (p : ℝ × Sky) := markedCurvature (M.cut p.2) p.1
def slope (ξ : Sky) (s : ℝ) := if s = 0 then 1 else deriv (M.radius ξ) s

def constrained : Prop :=
  (∀ ξ, M.cut ξ 0 = 0 ∧ HasDerivWithinAt (M.radius ξ) 1 (Ici 0) 0 ∧
    Tendsto (fun s : ℝ => (s^2)⁻¹ • M.cut ξ s) (𝓝[>] 0) (𝓝 1)) ∧
  (∀ ξ s, 0 < s → (M.cut ξ s).PosDef ∧ DifferentiableAt ℝ (M.radius ξ) s ∧
    let f := fun t => (M.S ξ t * M.S ξ t).trace * M.radius ξ t
    IntegrableOn f (Ioc 0 s) ∧ deriv (M.radius ξ) s = 1 - (∫ t in Ioc 0 s, f t)/2) ∧
  ∃ m B : ℝ, 0 < m ∧ ∀ ξ s, 0 < s → M.radius ξ s ∈ Icc (m*s) (B*s)

/-- Absolute continuity of the derivative of shear as a measure,
including at the moving rough cut. -/
def noTidalImpulse : Prop :=
  ∀ ξ i j, ∀ a b : ℝ, 0 < a → a < b →
    let f := fun t => -(M.tidal (t,ξ) i j) -
      2*(M.slope ξ t / M.radius ξ t)*M.S ξ t i j
    IntegrableOn f (Icc a b) ∧ M.S ξ b i j - M.S ξ a i j = ∫ t in Icc a b, f t

def tail (A : Sky → ℝ) : Prop :=
  (∃ R > (0 : ℝ), ∀ ξ, 0 < A ξ ∧ ∃ (b : ℝ) (c : Screen), ∀ s ≥ R,
    M.radius ξ s = A ξ * s + b ∧ conformal (M.cut ξ s) = c) ∧
  ∀ ξ, Tendsto (M.slope ξ) atTop (𝓝 (A ξ))

end Cone

def small := 𝓝[>] (0:ℝ)

variable (M : Cone) (P : ℝ → Cone)

def opticalLimit : Prop :=
  ∀ δ > (0:ℝ), ∀ᶠ a in small, ∀ ξ,
    (∀ s : ℝ, 0 < s →
      ‖conformal ((P a).cut ξ s) - conformal (M.cut ξ s)‖ < δ ∧
      ‖(s^2)⁻¹ • ((P a).cut ξ s - M.cut ξ s)‖ < δ ∧
      |(P a).slope ξ s - M.slope ξ s| < δ) ∧
    let f := fun s => s*‖(P a).S ξ s - M.S ξ s‖^2
    IntegrableOn f (Ioi 0) ∧ (∫ s in Ioi 0, f s) < δ^2

def tidalLimit : Prop :=
  ∀ δ > (0:ℝ), ∀ᶠ a in small, ∀ ξ,
    let f := fun s => s*‖(P a).tidal (s,ξ) - M.tidal (s,ξ)‖
    IntegrableOn f (Ioi 0) ∧ (∫ s in Ioi 0, f s) < δ

end Vacuum.Instability
