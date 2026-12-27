module

public import Vacuum.Instability.Convergence

/-!
# Double-null coordinates on the actual spacetime

The order of coordinate slots is U, V, y₁, y₂. Components in the
two angular slots are in the coordinate basis, not the normalized
orthonormal frame used for the marked norms. The shift belongs to
∂U + b, while ∂V transports labels.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Instability
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

def pair (u v : ℝ) (y : Label) : Vec := ![u,v,y 0,y 1]
def ang (x : Vec) : Label := ![x 2,x 3]
def dir (o : Sky) (x : Vec) := skyChart o (ang x)
def inject (v : Label) := pair 0 0 v
def form (g : Screen) (v w : Label) : ℝ :=
  ∑ i, ∑ j, g i j * v i * w j
def shift (b : Label) (v : Vec) := ang v - v 0 • b

structure NullFields where
  g : Vec → Screen
  b : Vec → Label
  m : Vec → ℝ

namespace NullFields
variable (A : NullFields)

def value (x v w : Vec) :=
  -2 * A.m x * (v 0*w 1 + v 1*w 0) +
    form (A.g x) (shift (A.b x) v) (shift (A.b x) w)

def positive (x : Vec) := 0 < A.m x ∧ (A.g x).PosDef

def regularAt (n : ℕ) (x : Vec) :=
  ContDiffAt ℝ n A.m x ∧ ContDiffAt ℝ n A.g x ∧ ContDiffAt ℝ n A.b x

end NullFields

/-- A physical coordinate observation of any point, including those on
the initial face. The attached chart may also be used on the interior. -/
inductive Observation (M : Cone)
  | inner (i : M.I)
  | face (j : M.J)

namespace Observation
variable {M : Cone}

def coord : Observation M → CoordinateData
  | .inner i => M.atlas.data i
  | .face j => (M.face j).coord

def domain : Observation M → Set M.B
  | .inner i => M.a '' (M.atlas.base i).source
  | .face j => (M.face j).U

def read : Observation M → M.B → Vec
  | .inner i => M.atlas.base i ∘ Function.invFun M.a
  | .face j => (M.face j).f

end Observation

/-- The map in physical coordinates agrees with the parametrization
on its whole relative germ, including at U = -1. Its differential
has full rank. Only the pullback on that germ is prescribed. -/
def realizes {M : Cone} (F : Vec → M.B) (S : Set Vec)
    (g : Vec → Vec → Vec → ℝ) (n : ℕ) (x : Vec) : Prop :=
  ∃ (C : Observation M) (f : Vec → Vec), F x ∈ C.domain ∧
    (∀ᶠ t in 𝓝[S] x, F t ∈ C.domain ∧ C.read (F t) = f t) ∧
    ContDiffAt ℝ n f x ∧ Function.Bijective (fderiv ℝ f x) ∧
    (∀ v w, C.coord.g (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) = g x v w) ∧
    C.coord.null (f x) (fderiv ℝ f x (axis 1))

end Vacuum.Instability
