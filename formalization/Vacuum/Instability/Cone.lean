module

public import Vacuum.Instability.Attachment
public import Vacuum.Optical.Scalar

/-!
# Geometry of the affinely marked cone

The normalization is fixed by one orthonormal frame at the common
vertex. At every positive radius the radial curves are required to
satisfy the geodesic equation, in the boundary metric. The cuts are
pulled back into stereographic frames of the round sky.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Instability
open Geometry Global

def skyChart (o : Sky) (y : Label) : Sky :=
  ⟨o.sky y,o.sky_time y,o.sky_light y⟩

namespace Attached.Chart
variable {M : Attached} (C : M.Chart)

def launch (ξ : Sky) (s : ℝ) := C.f (M.point s ξ)
def trace (o : Sky) (p : Pars) := C.launch (skyChart o p.2) p.1
def speed (s : ℝ) (ξ : Sky) := deriv (C.launch ξ) s

/-- The round metric in these coordinates is (4/den)² times the
Euclidean metric. The constant rotation or reflection preserves it. -/
def screen (o : Sky) (t : ℝ) (y : Label) (i : Fin 2) : Vec :=
  (FlatCone.den y / 4) • D (angular (FlatCone.basis i)) (C.trace o) (t,y)

def metric (o : Sky) (t : ℝ) (y : Label) : Screen :=
  fun i j => C.coord.g (C.trace o (t,y)) (C.screen o t y i) (C.screen o t y j)

def affine : Prop :=
  ∀ s : ℝ, 0 < s → ∀ o y, M.point s (skyChart o y) ∈ C.U →
    let ξ := skyChart o y
    let x := C.launch ξ s
    let v := C.speed s ξ
    ContDiffAt ℝ 1 (C.trace o) (s,y) ∧
    HasDerivAt (C.launch ξ) v s ∧ HasDerivAt (deriv (C.launch ξ)) (C.coord.acceleration x v) s ∧
    C.coord.null x v ∧ (∀ i, C.coord.g x v (C.screen o s y i) = 0) ∧
    (C.metric o s y).PosDef

/-- The timelike rays and the radial null rays are launched in the
same extended chart. An entire relative future neighborhood is present. -/
def vertexPatch : Prop :=
  M.vertex ∈ C.U ∧ ContDiffAt ℝ 2 C.coord.g (C.f M.vertex) ∧
  ∃ E : Vec ≃L[ℝ] Vec,
    (∀ a b, C.coord.g (C.f M.vertex) (E a) (E b) = minkowski a b) ∧
    C.coord.timelike (C.f M.vertex) (E timeAxis) ∧
    (∀ ξ : Sky, HasDerivWithinAt (C.launch ξ) (E ξ.val) (Ici 0) 0) ∧
    ∀ᶠ v in 𝓝 (0 : Vec), minkowski v v < 0 → 0 < v 0 →
      ∃ x : ℝ → Vec, x 0 = C.f M.vertex ∧ deriv x 0 = E v ∧
        (∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ x t ∧
          HasDerivAt (deriv x) (C.coord.acceleration (x t) (deriv x t)) t) ∧
        MapsTo x (Ioc 0 1) (C.f '' (C.U ∩ range M.a))

end Attached.Chart

structure Cone extends Attached where
  J : Type
  face : J → toAttached.Chart
  cover : ∀ k, ∃ j, e k ∈ (face j).U
  changes : ∀ i j, toAttached.chartsCompatible (face i) (face j) 2
  genuine : ∃ j, (face j).vertexPatch
  geodesic : ∀ j, (face j).affine
  vacuum : toInterior.vacuum

/-- The attached geometry alone does not assume global hyperbolicity.
In comparison problems this must be required only of the developments. -/
def Cone.development (M : Cone) := M.globallyHyperbolic ∧ M.past

end Vacuum.Instability
