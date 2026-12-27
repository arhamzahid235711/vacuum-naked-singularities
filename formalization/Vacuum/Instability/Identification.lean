module

public import Vacuum.Instability.ExteriorComparison
public import Vacuum.Instability.Shifted
public import Vacuum.Exterior.Equations

/-!
# Identification with the chosen homogeneous interior and wedge

These tests concern the original charts after returning from the
power gauge and the shifted labels. They retain the whole designated
overlap on U = −1. The fixed-gauge comparison has its own quantifier
over the weak angular Sobolev class.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Instability
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

open Exterior

def agreeAt (A B : Fields) (u v : ℝ) :=
  ∀ o y, let x := pair u v y
         (A o).m x = (B o).m x ∧ (A o).g x = (B o).g x ∧ (A o).b x = (B o).b x

def dilated (A : Fields) (r : ℝ) : Fields :=
  fun o =>
    { g := fun x => (r^2)⁻¹ • (A o).g (pair (r*x 0) (r*x 1) (ang x))
      m := fun x => (A o).m (pair (r*x 0) (r*x 1) (ang x))
      b := fun x => r • (A o).b (pair (r*x 0) (r*x 1) (ang x)) }

namespace Product
variable {M N : Cone} (P : Product M) (Q : Product N)

def prescribed (I : InteriorInput) (W : Auxiliary) (D : Design) (a : ℝ) :=
  D.realized M P ∧ P.Λ = D.Λ ∧
    (∀ u ∈ Uset, ∀ v ∈ Ioo u 0, agreeAt P.A I.A u v) ∧
    (∀ u ∈ Uset, ∀ v > (0:ℝ),
      Sheet.wedge a (rStar a*u) (rStar a*v) →
      agreeAt P.A (dilated W.A (rStar a)) u v)

def identify : M.B → N.B := Q.place ∘ P.place.symm

def sameGauges (A : Fields) :=
  regularExterior A ∧ (∀ u ∈ Uset, ∀ v > (0:ℝ), geometrical A u v) ∧
    (∀ u ∈ Uset, ∀ v ∈ Ioc 0 (-u), agreeAt A P.A u v) ∧
    ∀ v > (0:ℝ), ∀ o y,
      let x := pair (-1) v y
      (A o).g x = (P.A o).g x ∧ (A o).m x = (P.A o).m x

def fixedGauge : Prop :=
  (∀ A : Fields, P.sameGauges A → ∀ u ∈ Uset, ∀ v > (0:ℝ), agreeAt A P.A u v) ∧
  ∀ (L : Cone) (T : Product L), P.SamePast (N := L) (P.identify T) →
    T.marked → (∀ v ≥ (-1:ℝ), T.clock (-1) v = P.clock (-1) v) →
    P.sameGauges T.A →
    (∀ o x, x ∈ positiveRegion →
      realizes (T.fromDN o) positiveRegion (T.A o).value 2 x) →
    M.embedding L.toAttached (P.identify T) ∧ Function.Surjective (P.identify T)

end Product
end Vacuum.Instability
