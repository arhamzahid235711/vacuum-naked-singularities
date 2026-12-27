module

public import Vacuum.Instability.Bounds
public import Vacuum.Instability.Product

/-!
# Trace of a genuine double-null field and the auxiliary outgoing data

Here m = Ω². Differentiation with respect to v uses the old optical
coordinate. The affine second fundamental form is (2m)⁻¹ ∂v γ.
Both sides of the incoming characteristic use these same signs.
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

namespace Sheet
variable (A : Fields)

def metric (o : Sky) (u v : ℝ) := (values A u v).g o
def shiftAt (o : Sky) (u v : ℝ) := (values A u v).b o

def X (o : Sky) (u v : ℝ) (y : Label) :=
  (2*lapseSq A u v o y)⁻¹ • dvAt (metric A o u) v y

def expansion (o : Sky) (u v : ℝ) :=
  Angular.tr (metric A o u v) (X A o u v)

def H (o : Sky) (u v : ℝ) (y : Label) :=
  X A o u v y - (expansion A o u v y / 2) • metric A o u v y

def torsion (o : Sky) (u v : ℝ) (y : Label) : Label :=
  fun i => Angular.d i (fun z => Real.log (lapseSq A u v o z)/2) y -
    form (metric A o u v y) (dvAt (shiftAt A o u) v y) (FlatCone.basis i) /
      (4 * lapseSq A u v o y)

def traceAt (T : Sky → Front) (o : Sky) (u : ℝ) (l : Filter ℝ) :=
  ∀ y,
    Tendsto (fun v => metric A o u v y) l (𝓝 ((-u)^2 • (T o).g y)) ∧
    Tendsto (fun v => shiftAt A o u v y) l (𝓝 ((-u)⁻¹ • (T o).b y)) ∧
    Tendsto (fun v => expansion A o u v y) l (𝓝 ((T o).C y / (-u))) ∧
    Tendsto (fun v => H A o u v y) l (𝓝 ((-u) • (T o).h y)) ∧
    Tendsto (fun v => torsion A o u v y) l (𝓝 ((T o).η y))

def wedge (a u v : ℝ) := -1 ≤ u ∧ u < 0 ∧ 0 < v ∧ v ≤ a ∧ v ≤ -u/a
def wedgeOpen (a : ℝ) : Set Vec :=
  {x | -1 < x 0 ∧ x 0 < 0 ∧ 0 < x 1 ∧ x 1 < a ∧ x 1 < -x 0/a}

end Sheet
structure Auxiliary where
  A : Fields
  T : Sky → Front
  frozen : Sky → ℝ → Angular.Two

namespace Auxiliary
variable (W : Auxiliary)

/-- Geometric data of the auxiliary (old u = −1) outgoing sheet. -/
def outgoing (a κ : ℝ) :=
  ∀ o, (W.T o).compatible κ ∧ (W.T o).frozen a κ (W.frozen o) ∧
    ∀ v ∈ Ioc 0 a, ∀ y,
      lapseSq W.A (-1) v o y = v^(-2*κ) ∧
      Sheet.H W.A o (-1) v y =
        sym (W.frozen o v y * ((W.T o).g y)⁻¹ * Sheet.metric W.A o (-1) v y)

def incoming (I : InteriorInput) :=
  ∀ o, (W.T o).g = I.trace.g o ∧ (W.T o).b = I.trace.b o ∧
    ∀ u ∈ Uset, Sheet.traceAt I.A W.T o u (𝓝[<] 0) ∧
      Sheet.traceAt W.A W.T o u (𝓝[>] 0) ∧
      ∀ y, Tendsto (fun v => (v / (-u))^(2*I.κ) * lapseSq W.A u v o y)
        (𝓝[>] 0) (𝓝 1)

def realization (I : InteriorInput) (a : ℝ) (n : ℕ) :=
  W.incoming I ∧ W.outgoing a I.κ ∧
  (∀ o, vacuumPatch (W.A o) (Sheet.wedgeOpen a)) ∧
  ∀ u v, Sheet.wedge a u v → geometrical W.A u v ∧
    ∀ o y, (W.A o).positive (pair u v y) ∧ (W.A o).regularAt n (pair u v y)

end Auxiliary
end Vacuum.Instability
