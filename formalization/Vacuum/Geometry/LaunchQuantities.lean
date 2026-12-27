module

public import Vacuum.Cap.Jet
public import Vacuum.Geometry.SphericalFrame
public import Vacuum.Geometry.OpticalFront
public import Vacuum.Geometry.RoundDelta
public import Vacuum.Geometry.RayBand

/-!
Coordinate interface for the smooth collar and the first scaled
annulus of UE-001. These are ordinary jets of the metric and tetrad,
before any conormal commutations. On later collars the coordinate
is the original affine y and the screen is untilted. No front is
assumed to have been constructed there.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Set Filter Round
open scoped Topology ContDiff

def JetSize (n : ℕ) (S : Set Vec) (f : Vec → ℝ) (e : ℝ) : Prop :=
  ∀ x ∈ S, ∀ w : List Slot, w.length ≤ n → |Cap.jet w f x| ≤ e

def metricError (M : Lorentz) (i j : Slot) (x : Vec) :=
  M.g x (axis i) (axis j) - form x (axis i) (axis j)

def frameError (E : Tetrad) (i j : Slot) (x : Vec) := E i x j - field i x j

structure Chart (M : Lorentz) (E : Tetrad) (S : Set Vec) : Prop where
  vacuum : M.IsVacuum
  metric : ∀ x ∈ S, ContDiffAt ℝ ∞ M.g x
  frame : ∀ x ∈ S, ∀ i, ContDiffAt ℝ ∞ (E i) x
  regular : ∀ x ∈ S, OpticalAt M E x
  fixed : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, E 0 y = axis 0
  dual : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, ∀ a, M.g y (E 0 y) a = -2*a 1

structure Near (n : ℕ) (M : Lorentz) (E : Tetrad) (S : Set Vec) (e : ℝ) : Prop
    extends Chart M E S where
  nonneg : 0 ≤ e
  metric_size : ∀ i j, JetSize n S (metricError M i j) e
  frame_size : ∀ i j, JetSize n S (frameError E i j) e

def collar (δ : ℝ) := Calc.RatioBand.strip (-1-δ) (-1+δ)

def first (c : ℝ) := Calc.RatioBand.strip (-c) (1/5)

structure Collar (k : ℕ) (M : Lorentz) (E : Tetrad) (δ e : ℝ) : Prop
    extends Near (k+3) M E (collar δ) e where
  width : 0 < δ
  narrow : δ ≤ 1/4
  initial : ∀ x ∈ collar δ, x 0 = -x 1 → ∀ i, Horizontal i → E i x 0 = 0

structure First (k : ℕ) (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes)
    (c e : ℝ) : Prop extends Near (k+3) M E (first c) e where
  inside : 3/4 ≤ c
  outside : c < 1
  front : ∀ x ∈ first c, x 0 = 0 → FrontAt M E x
  fixed_tilt : ∀ x ∈ first c, ∀ᶠ y in 𝓝 x, Steady f z y
  shift_smooth : ∀ x ∈ first c, ContDiffAt ℝ ∞ f x
  slope_smooth : ∀ x ∈ first c, ∀ i, ContDiffAt ℝ ∞ (z i) x
  shift_size : JetSize (k+2) (first c) f e
  slope_size : ∀ i, Horizontal i → JetSize (k+2) (first c) (z i) e

end Vacuum.Geometry.Spin.Spherical.Launch
