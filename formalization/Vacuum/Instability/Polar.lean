module

public import Vacuum.Instability.Directions

/-!
# Projection in the actual round marking

The meridian variable t equals −cos θ. Longitude is φ. We test all
azimuths including when only rotational invariance is supplied.
The Legendre coefficient uses the full round area. No degree-one
condition is included in the definition of the projected target.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Instability
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

open Fixed

def longitude (t φ : ℝ) : Label :=
  let r := 2 * Real.sqrt ((1+t)/(1-t))
  ![r*Real.cos φ, r*Real.sin φ]

def Cut.represents (A : Cut) (q : Zonal.Sky) (X : Zonal.Axial) : Prop :=
  ∀ t ∈ Zonal.strip, ∀ φ,
    let y := longitude t φ
    let e := (Meridian.R t)⁻¹ • y
    let h := rotate y
    let g := A.g north y
    q.E t = form g e e ∧ q.H t = form g e h ∧ q.G t = form g h h ∧
      A.b north y = X.P t • e + X.b t • h

def Cut.curls (A : Cut) (Y Z : ℝ → ℝ) :=
  ∃ q X, A.represents q X ∧ q.Curls X Y Z

/-- Uniform bounds for the squared spectral Sobolev norm.
Finite initial sums avoid the totalized infinite sum of
a nonsummable sequence. -/
def boundedModes (k : ℕ) (b : ℝ) (z : ℕ → ℝ) :=
  0 ≤ b ∧ ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 + Zonal.level i)^k * (z i)^2 ≤ b^2

def projected (l : ℕ) (Y Z : ℝ → ℝ) (i : ℕ) :=
  if i < 2 then 0 else if i ≤ l then Zonal.moment Y i else Zonal.moment Z i

structure Seed where
  a : ℝ → ℝ
  γ : ℝ
  d : ℝ
  l : ℕ
  angle : 0 < γ ∧ γ < Real.pi/4
  cutoff : Zonal.Cutoff a
  cap : ∀ θ ∈ Icc 0 γ, a (-Real.cos θ) = 0
  middle : ∀ θ ∈ Icc (2*γ) (Real.pi/2), a (-Real.cos θ) = 1
  rising : MonotoneOn (fun θ => a (-Real.cos θ)) (Icc 0 (Real.pi/2))
  amplitude : 0 < d ∧ d ≤ 1
  low : 2 ≤ l

namespace Seed
variable (S : Seed)

def raw (i : ℕ) := S.d * projected S.l (Zonal.seed S.a).A (Zonal.seed S.a).B i
def allowed (N : ℕ) := boundedModes (N-3) 1 S.raw

def inMarking (A : Cut) (εSR : ℝ) :=
  ∃ Y Z, A.curls Y Z ∧ ∀ i, projected S.l Y Z i = εSR * S.raw i

def induced (A : Cut) (N : ℕ) (εSR : ℝ) :=
  ∃ Y Z, A.curls Y Z ∧ Zonal.moment Y 1 = 0 ∧
    boundedModes (N-3) 1 (fun i => projected S.l Y Z i / εSR)

end Seed
end Vacuum.Instability
