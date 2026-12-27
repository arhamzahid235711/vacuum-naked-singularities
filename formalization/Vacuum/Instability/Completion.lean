module

public import Vacuum.Instability.Data

/-!
# Regular completions of the retained sheet

The regularity tests use affine parameter and the same direction
labels as the convergence statement. The scalar constraint starts
with the actual two initial values on the retained interval.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Instability
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

def cnOn {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (R : ℝ) (f : X → E) (U : Set X) :=
  ∀ p ∈ U, ContDiffAt ℝ n f p ∧ ∀ k ≤ n, ‖iteratedFDeriv ℝ k f p‖ ≤ R

namespace Design
variable (D : Design)

def outgoingConstraint (s₀ : ℝ) :=
  ∀ o y,
    let G := fun t => D.G o t y
    let φ := area ∘ G
    ∀ s ≥ s₀, DifferentiableAt ℝ φ s ∧ 0 < deriv φ s ∧
      let S := cutShear G s
      HasDerivAt (deriv φ) (-1/2 * (S*S).trace * φ s) s

def regularTail (L : ℝ) :=
  ∀ o y, ∃ A B d : ℝ, 0 < A ∧ ∀ s ≥ L,
    D.c o (s,y) = D.c o (L,y) ∧ D.ρ o (s,y) = A*s+B ∧
    D.V s (skyChart o y) = s - d

def completion (L s₀ bound : ℝ) (n : ℕ) :=
  D.outgoingConstraint s₀ ∧ D.regularTail L ∧ 0 < s₀ ∧ s₀ < L ∧
  (∀ ξ, D.Λ ξ < s₀ ∧ s₀ < D.clock 1 ξ ∧
    ∀ t ≥ s₀, 0 < deriv (fun s => D.V s ξ) t) ∧
  ∀ j, let o := pole j
       let K := Icc s₀ (L+2) ×ˢ disk
       cnOn n bound (fun p : Pars => D.c o p - 1) K ∧
       cnOn (n-1) bound (fun p : Pars => D.ρ o p - p.1) K ∧
       cnOn n bound (fun p : Pars => D.V p.1 (skyChart o p.2) - p.1 + 1) K

def retained (I : InteriorInput) (W : Auxiliary) (a L bound : ℝ) (n : ℕ) :=
  D.valid ∧ D.earlier I W a ∧ ∃ s₀, D.completion L s₀ bound n ∧
    ∀ ξ, D.clock (a/rStar a) ξ < L

end Design
end Vacuum.Instability
