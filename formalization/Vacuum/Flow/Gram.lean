module

public import Vacuum.Flow.Scale
public import Vacuum.Geometry.Lorentz

/-!
# The bilinear pullback to an angular frame

The last input is the fixed frame in angular coordinates and may
vary with the marking. The first input is the physical metric at
the moving point, and the second is the angular variation there.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric

open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Vacuum.Flow.Optical
open Geometry

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def matrix : (Fin 2 → Fin 2 → ℝ) →L[ℝ] Screen :=
  LinearMap.toContinuousLinearMap {
    toFun := Matrix.of
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

abbrev GramInput (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  (Bilinear × (X →L[ℝ] Vec)) × (Fin 2 → X)

def gram (p : GramInput X) : Screen :=
  fun i j => p.1.1 (p.1.2 (p.2 i)) (p.1.2 (p.2 j))

theorem gram_smooth : ContDiff ℝ 2 (gram (X := X)) := by
  refine matrix.contDiff.comp (f := fun p : GramInput X => fun i j =>
    p.1.1 (p.1.2 (p.2 i)) (p.1.2 (p.2 j))) ?_
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  fun_prop

end Vacuum.Flow.Optical
