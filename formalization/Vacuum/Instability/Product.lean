module

public import Vacuum.Instability.OpticalChart

/-!
# The full optical product and its two clocks

The topological radial coordinate in the model cone is V−U. No
affine range at U > −1 is built into this parametrization. The
claimed infinite affine range is a separate conclusion.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Instability
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

def Uset : Set ℝ := Ico (-1) 0
def times : Set Vec := {x | x 0 ∈ Uset ∧ x 0 < x 1}

abbrev ProductDomain := ↥Uset × NullCone

structure Product (M : Cone) where
  place : ProductDomain ≃ₜ M.B
  Λ : Sky → ℝ
  clock : ℝ → ℝ → Sky → ℝ
  A : Sky → NullFields

namespace Product
open scoped Classical
variable {M : Cone} (P : Product M)

def site (u v : ℝ) (ξ : Sky) : M.B :=
  if h : u ∈ Uset ∧ u ≤ v then
    P.place (⟨u,h.1⟩,NullCone.radial (sub_nonneg.mpr h.2) ξ)
  else M.vertex

def axisLine (u : ℝ) := P.site u u north
def fromDN (o : Sky) (x : Vec) := P.site (x 0) (x 1) (dir o x)
def seam (u : ℝ) (ξ : Sky) := -u * P.Λ ξ
def lapse (u v : ℝ) (ξ : Sky) := (P.A ξ).m (pair u v 0)

def clockLaw : Prop :=
  (∀ ξ, 0 < P.Λ ξ ∧ Tendsto (fun v => P.clock (-1) v ξ) atTop atTop) ∧
  ∀ u ∈ Uset, ∀ ξ,
    P.clock u u ξ = 0 ∧ P.clock u 0 ξ = P.seam u ξ ∧
    ContinuousOn (fun v => P.clock u v ξ) (Ici u) ∧
    StrictMonoOn (fun v => P.clock u v ξ) (Ici u) ∧
    (∀ v > u, v ≠ 0 → HasDerivAt (fun s => P.clock u s ξ) (P.lapse u v ξ) v) ∧
    ∀ v ≥ u, IntegrableOn (fun w => P.lapse u w ξ) (Icc u v) ∧
      P.clock u v ξ = ∫ w in Icc u v, P.lapse u w ξ

def marked : Prop :=
  ∀ v ≥ (-1:ℝ), ∀ ξ, P.site (-1) v ξ = M.point (P.clock (-1) v ξ) ξ

def fields (n : ℕ) : Prop :=
  ∀ o x, x ∈ times → x 1 ≠ 0 →
    (P.A o).positive x ∧ (P.A o).regularAt n x ∧
    realizes (P.fromDN o) times (P.A o).value 2 x

def homogeneous : Prop :=
  ∀ u ∈ Uset, ∀ v ∈ Ioo u 0, ∀ d > (0:ℝ), d*u ∈ Uset →
    (∀ ξ, P.clock (d*u) (d*v) ξ = d * P.clock u v ξ) ∧
    ∀ o y,
      let A := P.A o
      A.m (pair (d*u) (d*v) y) = A.m (pair u v y) ∧
      A.g (pair (d*u) (d*v) y) = d^2 • A.g (pair u v y) ∧
      d • A.b (pair (d*u) (d*v) y) = A.b (pair u v y)

def fullRange : Prop :=
  ∀ u ∈ Uset, ∀ ξ, (fun v => P.clock u v ξ - P.seam u ξ) '' Ici 0 = Ici 0 ∧
    Tendsto (fun v => P.clock u v ξ - P.seam u ξ) atTop atTop

end Product
end Vacuum.Instability
