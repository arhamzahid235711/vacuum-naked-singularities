module

public import Vacuum.Exterior.Angular

/-!
# Homogeneous equations on the incoming cut

We work in a single stereographic chart. Symmetrization averages
the two permutations. The source of the frozen equation and the
corner shear equation use the identical angular expression.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

open Angular

def sym (h : Screen) := (1/2 : ℝ) • (h + h.transpose)

def hat (g h : Screen) :=
  h + h.transpose - ((g⁻¹ * h).trace) • g

structure Front where
  g : Two
  b : One
  η : One
  C : Scalar
  h : Two

namespace Front

variable (A : Front)

def S := deformation A.g A.b
def δ := divV A.g A.b

def shearSource (x : Label) :=
  hat (A.g x) (cov A.g A.η x) +
    hat (A.g x) (fun i j => A.η x i * A.η x j) - (A.C x / 4) • A.S x

def transport (H : Two) (κ : ℝ) (x : Label) :=
  lie A.b H x - sym (A.S x * (A.g x)⁻¹ * H x) - (A.δ x / 2 + 2*κ) • H x

def scalarEquation (g : Two) (b : One) (κ : ℝ) (x : Label) :=
  let δ := divV g b
  let S := deformation g b
  δ x - act b δ x = (δ x)^2 / 2 + contract g S S x / 4 + κ*(2*δ x - 4)

def scalar (κ : ℝ) := scalarEquation A.g A.b κ

def compatible (κ : ℝ) :=
  ∀ x, A.scalar κ x ∧
    ((2 - A.δ x) • A.η x - lieOne A.b A.η x =
       (1/2 : ℝ) • (divergence A.g A.S x - (fun i => d i A.δ x))) ∧
    (2*(gauss A.g x - tr A.g (cov A.g A.η) x - Angular.inner A.g A.η A.η x) =
      (1 - A.δ x + 2*κ)*A.C x - act A.b A.C x) ∧
    A.transport A.h κ x = A.shearSource x ∧
    (A.h x).transpose = A.h x ∧ tr A.g A.h x = 0

def frozen (a κ : ℝ) (H : ℝ → Two) :=
  H a = 0 ∧ ∀ y,
    Tendsto (fun v => H v y) (𝓝[>] 0) (𝓝 (A.h y)) ∧
    ∀ v ∈ Ioc 0 a, (H v y).transpose = H v y ∧ tr A.g (H v) y = 0 ∧
      HasDerivWithinAt (fun t => H t y)
        (v⁻¹ • (A.shearSource y - A.transport (H v) κ y)) (Ioc 0 a) v

end Front
end Vacuum.Exterior
