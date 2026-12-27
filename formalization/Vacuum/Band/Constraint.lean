module

public import Vacuum.Band.Marked
public import Vacuum.Optical.Scalar

/-!
# Marked optics from the scalar constraint

In a one-sided vacuum development the regular parts of the cone
satisfy (MS.1). The reference metric is positive by normalization of
the profile. No vacuum extension of the ambient metric through the
cone and no pointwise curvature trace at the crossing are needed.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Vacuum.Band
open Geometry Optical

variable {J X ι : Type*} [TopologicalSpace J] [DiscreteTopology J] [Finite J] [Nonempty J]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [ν.IsAddHaarMeasure] [SFinite ν]
  {l : Filter ι} [NeBot l] {K : Set X} [CompactSpace ↥K] [Nonempty ↥K]
  {A L σ : ℝ} {d : ι → J → X → ℝ} {c : J → X → ℝ}
  {G : ι → J → ℝ × X → Profile} {g : J → ℝ × X → Profile}

/-- All joint and affine conclusions of marked_optics remain true
with only the null Raychaudhuri ODE on the regular intervals. -/
theorem marked_constraint (h : Cover l K A L σ d c G g)
    (he : ∀ ξ, ∃ t : ℝ, ∀ s, 0 < s → s ≠ t → (rays K g ξ).ConstraintAt s) :
    (∀ j, ChartConclusions l ν K σ (fun i => G i j) (g j)) ∧
    AffineConclusions l (fun i => rays K (G i)) (rays K g) h.families h.family := by
  have hc : Convergence l (fun i => rays K (G i)) (rays K g) :=
    ⟨Eventually.of_forall h.families,h.family,h.uniform⟩
  have hp (ξ : J × ↥K) (s : ℝ) (hs : 0 < s) : ((rays K g ξ).G s).PosDef :=
    (h ξ.1).normalized.metric_pos ξ.2.property hs
  refine ⟨fun j => (h j).chart,?_,fun _ he => hc.quadratic he,fun _ => hc.powers,
    hc.slopes.1,fun i ξ => ((h.families i).regular ξ).slopeAtTop ((h.families i).cont ξ),
    hc.slopes.2.2,hc.lower_constraint hp he,
    fun _ hr => hc.tidal h.tube (Eventually.of_forall h.second) hr⟩
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [Data.dist_mark]
  exact hc.distance_limit.2

end Vacuum.Band
