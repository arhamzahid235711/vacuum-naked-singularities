module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
The angular metric is written in a basis orthonormal for the fixed direction
metric q. Its matrix is generally not the identity. A change of that basis
along one generator is independent of the affine parameter.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

/-- Two-dimensional matrices, without imposing a choice of matrix norm. -/
abbrev Screen := Matrix (Fin 2) (Fin 2) ℝ

/-- Fourth root of the ratio of area-form determinants. -/
def area (γ : Screen) : ℝ := Real.sqrt (Real.sqrt γ.det)

/-- Cut metric with determinant one, where the cut is spacelike. -/
def conformal (γ : Screen) : Screen := (area γ ^ 2)⁻¹ • γ

/-- Raise the first slot of the second fundamental form. -/
def mixed (γ H : Screen) : Screen := γ⁻¹ * H

/-- Mixed shear from the conformal metric and its affine derivative. -/
def shear (c c' : Screen) : Screen := (1/2 : ℝ) • (c⁻¹ * c')

/-- The endomorphism of tidal accelerations in the transported labels. -/
def tidal (γ A : Screen) : Screen := γ⁻¹ * A

/-- Entrywise derivatives in a fixed screen basis. -/
def sdiff (c : ℝ → Screen) (s : ℝ) : Screen := fun i j => deriv (fun t => c t i j) s

/-- A norm-independent formulation of the derivative of a matrix curve. -/
def HasScreenDerivAt (c : ℝ → Screen) (B : Screen) (s : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun t => c t i j) (B i j) s

theorem HasScreenDerivAt.sdiff_eq {c : ℝ → Screen} {B : Screen} {s : ℝ}
    (h : HasScreenDerivAt c B s) : sdiff c s = B := by
  ext i j
  exact (h i j).deriv

/-- The shear curve attached to a marked metric, independent of the area. -/
def cutShear (γ : ℝ → Screen) (s : ℝ) : Screen :=
  shear (conformal (γ s)) (sdiff (conformal ∘ γ) s)

end Vacuum.Geometry
