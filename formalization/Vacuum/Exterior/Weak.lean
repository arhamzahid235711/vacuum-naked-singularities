module

public import Vacuum.Exterior.DoubleNull

/-!
# Weak equations on a regular optical rectangle

Angular differentiations in H⁷ are distributional. The actual
component functions are represented on each regular angular disk,
and required to admit C² angular representatives on almost all
slices. This makes every angular expression in the scalar weak
equations literal.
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
open scoped ContDiff

abbrev Time := ℝ × ℝ
abbrev Point := Time × Label
abbrev Quantity := Time → Scalar
abbrev State := Time → Slice

def patch : Set Label := Metric.ball 0 3

structure Rectangle where
  u : ℝ
  v : ℝ
  w : ℝ
  times : -1 < u ∧ u < 0 ∧ 0 < v ∧ v < w

namespace Rectangle
variable (R : Rectangle)

def slab : Set Time := Ioo (-1) R.u ×ˢ Ioo R.v R.w
def closed : Set Time := Icc (-1) R.u ×ˢ Icc R.v R.w
def box : Set Point := R.slab ×ˢ patch

def diff (h : Time) (F G : Quantity) : Prop :=
  LocallyIntegrableOn (Function.uncurry F) R.box ∧
  LocallyIntegrableOn (Function.uncurry G) R.box ∧
  ∀ ψ : Point → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ R.box →
    (∫ p in R.box, G p.1 p.2 * ψ p) =
      -(∫ p in R.box, F p.1 p.2 * Geometry.D (h,0) ψ p)

def V := R.diff (0,1)
def U := R.diff (1,0)

def H7 (f : Quantity) : Prop :=
  AEStronglyMeasurable (Function.uncurry f) (volume.restrict R.box) ∧
  ∃ C : ℝ, ∀ᵐ t ∂volume.restrict R.slab,
    ContDiffOn ℝ 2 (f t) patch ∧
    ∃ F : ℕ → ℕ → Scalar, F 0 0 = f t ∧
    (∀ a b, a + b ≤ 7 → MemLp (F a b) 2 (volume.restrict patch) ∧
      (∫ y in patch, F a b y ^ 2) ≤ C) ∧
    ∀ a b, a + b < 7 → ∀ ψ : Label → ℝ, ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ patch →
      (∫ y in patch, F (a+1) b y * ψ y) = -(∫ y in patch, F a b y * d 0 ψ y) ∧
      (∫ y in patch, F a (b+1) y * ψ y) = -(∫ y in patch, F a b y * d 1 ψ y)

def regular (S : State) :=
  (∀ i j, R.H7 (fun t y => (S t).g y i j) ∧
    R.H7 (fun t y => (S t).L y i j / Real.exp ((S t).l y)) ∧
    R.H7 (fun t y => (S t).N y i j / Real.exp ((S t).l y))) ∧
  (∀ i, R.H7 (fun t y => (S t).b y i) ∧ R.H7 (fun t y => (S t).η y i) ∧
    R.H7 (fun t y => (S t).ν y i)) ∧ R.H7 (fun t => (S t).l) ∧
  R.H7 (fun t y => -(S t).a y / (2*Real.exp ((S t).l y))) ∧
  R.H7 (fun t y => -(S t).c y / (2*Real.exp ((S t).l y)))

end Rectangle
end Vacuum.Exterior
