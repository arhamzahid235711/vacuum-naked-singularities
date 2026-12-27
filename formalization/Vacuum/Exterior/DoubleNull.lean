module

public import Vacuum.Exterior.Front

/-!
# The double-null system in Lie coordinates

We absorb one lapse into each second form. At fixed (u,v)
L = Ωχ, N = Ωχ̄, m = Ω² and l = log Ω. The scalars a and c
denote ∂v l and (∂u + b) l. The right hand sides use only
angular derivatives. Their two null derivatives will be
imposed distributionally.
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

structure Slice where
  g : Two
  b : One
  l : Scalar
  L : Two
  N : Two
  η : One
  a : Scalar
  c : Scalar

namespace Slice
variable (A : Slice)

def m (x : Label) := Real.exp (2 * A.l x)
def p := tr A.g A.L
def q := tr A.g A.N
def X (x : Label) := A.L x - (A.p x/2) • A.g x
def Y (x : Label) := A.N x - (A.q x/2) • A.g x
def ζ (x : Label) : Label := fun i => A.η x i - d i A.l x
def ν (x : Label) := A.η x - (2:ℝ) • A.ζ x
def ρ (x : Label) := -gauss A.g x - A.p x * A.q x / (4*A.m x) +
  contract A.g A.X A.Y x / (2*A.m x)

def bV (x : Label) : Label :=
  fun i => -4*A.m x * (∑ j, (A.g x)⁻¹ i j * A.ζ x j)
def aU (x : Label) :=
  -A.m x * (A.ρ x + Angular.inner A.g A.ν A.ν x - 2 * Angular.inner A.g A.η A.ν x)
def cV (x : Label) :=
  -A.m x * (A.ρ x + Angular.inner A.g A.η A.η x - 2 * Angular.inner A.g A.η A.ν x)
def ηV (x : Label) : Label :=
  fun i => divergence A.g A.X x i - d i A.p x / 2 + A.p x * A.ν x i
def νU (x : Label) : Label :=
  fun i => divergence A.g A.Y x i - d i A.q x / 2 + A.q x * A.η x i

def pV (x : Label) := 2*A.a x * A.p x - contract A.g A.L A.L x
def qU (x : Label) := 2*A.c x * A.q x - contract A.g A.N A.N x

def cross (τ : One) (x : Label) :=
  2*A.m x * (-gauss A.g x + tr A.g (cov A.g τ) x + Angular.inner A.g τ τ x) -
    A.p x * A.q x

def shear (τ : One) (x : Label) :=
  A.m x • (hat (A.g x) (cov A.g τ x) +
    hat (A.g x) (fun i j => τ x i * τ x j)) -
      (A.q x/2) • A.X x - (A.p x/2) • A.Y x

def XU (x : Label) :=
  A.shear A.η x + (2:ℝ) • sym (A.N x * (A.g x)⁻¹ * A.X x)
def YV (x : Label) :=
  A.shear A.ν x + (2:ℝ) • sym (A.L x * (A.g x)⁻¹ * A.Y x)

end Slice
end Vacuum.Exterior
