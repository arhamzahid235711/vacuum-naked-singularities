module

public import Vacuum.Instability.Product

/-!
# Mixed regularity through the incoming cone

The angular and U derivatives are taken at fixed signed affine
distance, before taking the one transverse derivative. The metric
is obtained by pullback from the attached spacetime on a whole
relative neighborhood of the seam.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Instability
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

def pin (z : ℝ) (x : Vec) := pair (x 0) z (ang x)
def tangentJet (g : Vec → Bilinear) (k : ℕ) (z : ℝ) (x : Vec) :=
  iteratedFDeriv ℝ k (g ∘ pin z) x
def transverse (g : Vec → Bilinear) (k : ℕ) (p : Vec) :=
  deriv (fun z => tangentJet g k z p) (p 1)

def mixed (g : Vec → Bilinear) (W : Set Vec) (α : ℝ) (n : ℕ) :=
  (∀ x ∈ W, ContDiffAt ℝ n (g ∘ pin (x 1)) x) ∧
  ∀ k ≤ n,
    ContinuousOn (fun x => tangentJet g k (x 1) x) W ∧
    (∀ x ∈ W, DifferentiableAt ℝ (fun z => tangentJet g k z x) (x 1)) ∧
    ContinuousOn (transverse g k) W ∧
    ∃ C ≥ (0:ℝ), ∀ x ∈ W, ∀ z : ℝ, pin z x ∈ W →
      ‖transverse g k (pin z x) - transverse g k x‖ ≤ C * |z - x 1|^α

namespace Product
variable {M : Cone} (P : Product M)

def signedClock (u : ℝ) (ξ : Sky) (v : ℝ) := P.clock u v ξ - P.seam u ξ
def V (u z : ℝ) (ξ : Sky) := Function.invFunOn (P.signedClock u ξ) (Ici u) z
def fromAffine (o : Sky) (x : Vec) :=
  P.site (x 0) (P.V (x 0) (x 1) (dir o x)) (dir o x)

/-- The regular sides near the seam have high local order, but the
second transverse derivative is not asserted bounded as z tends to zero. -/
def joined (n : ℕ) : Prop :=
  (∀ o, ContDiff ℝ n (P.Λ ∘ skyChart o)) ∧
    ∃ α > (0:ℝ), ∀ u ∈ Uset, ∀ o y,
      ∃ (g : Vec → Bilinear) (W : Set Vec), IsOpen W ∧ pair u 0 y ∈ W ∧
        mixed g W α n ∧
        (∀ x ∈ W, x 1 ≠ 0 → ContDiffAt ℝ n g x) ∧
        ∀ x ∈ W, x 0 ∈ Uset →
          (x 1 ∈ P.signedClock (x 0) (dir o x) '' Ioi (x 0)) ∧
          realizes (P.fromAffine o) {p | p 0 ∈ Uset} (fun z v w => g z v w) 2 x ∧
          ∀ v, g x (axis 1) v = -2 * v 0

end Product
end Vacuum.Instability
