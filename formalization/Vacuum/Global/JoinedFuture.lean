module

public import Vacuum.Global.JoinedCut
public import Vacuum.Global.CylinderPast
public import Vacuum.Global.NormalLength
public import Vacuum.Global.GlobalExit

/-!
# The joined completeness and extension assertions of MS-5g–h

There are two regular lower portions, a spacelike cut and an optical
join below it, and the retained future of the conformal cylinder. The
analytic input upstairs concerns only the positive local Cauchy problem.
Neither all-direction completeness, completeness at the marked end,
nor maximality is a hypothesis.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.PhysicalAtlas
open Cylinder

variable {X P I : Type*} [TopologicalSpace X] [TopologicalSpace P]
    (A : PhysicalAtlas X P I)

/-- Geometric inputs of the joined construction. The three coverage
inclusions concern points of the whole open spacetime. Each regular
portion also identifies *all* positive points of its compactified
patches with events of that same spacetime by Portion.Patch.active.
The analogous assertion above the ball is Reduced.Patch.active. -/
structure Joined (Y Z W : Type*) [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] where
  inner : Portion X Y
  outer : Portion X Z
  regular_inner : inner.Regular A
  regular_outer : outer.Regular A
  reduced : Reduced W
  genuine : Set (ℝ × W)
  local_comparison : reduced.LocalComparison genuine
  identification : Reduced.Marking X W
  attached : identification.δ = 1
  regular_future : reduced.Charts A identification
  upper : Set X
  beyond : Set X
  spacelike : A.JoinCut univ upper
  optical : A.JoinCut (univ \ upper) beyond
  future_cover : upper ⊆ identification.send '' reduced.positive
  inner_cover : (univ \ upper) \ beyond ⊆ inner.send '' inner.events
  outer_cover : (univ \ upper) ∩ beyond ⊆ outer.send '' outer.events

namespace Joined
variable {Y Z W : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    [T2Space P] [T2Space Y] [T2Space Z] [T2Space W] [RegularSpace W]
    {A} (J : A.Joined Y Z W)
include J

omit [T2Space Y] [T2Space Z] in
theorem above : A.NoTailExit J.upper := by
  obtain ⟨L,hL⟩ := J.local_comparison.slab J.regular_future
  apply L.no_tail_exit
  intro x hx
  obtain ⟨z,hz,rfl⟩ := J.future_cover hx
  have hpos : 0 < z.1 + J.identification.δ := by
    rw [J.attached]
    exact add_pos_of_nonneg_of_pos hz.1.1.1 zero_lt_one
  exact hL _ ⟨hz,hpos⟩

omit [T2Space W] [RegularSpace W] in
theorem below : A.NoTailExit (univ \ J.upper) :=
  J.optical.no_tail_exit
    (J.regular_outer.no_tail_exit J.outer_cover)
    (J.regular_inner.no_tail_exit J.inner_cover)

/-- Every null geodesic with arbitrary future initial velocity exists
on the whole affine future. In particular this quantifies over starting
events on the open joins and over curves staying on an optical join. -/
theorem nc : A.NC := by
  have he : A.NoTailExit (univ : Set X) :=
    J.spacelike.no_tail_exit (J.above.mono inter_subset_right) J.below
  exact nc_of_no_finite_escape fun b hb f hn hg =>
    he b hb f hn hg (Eventually.of_forall fun _ => mem_univ _)

theorem all_lengths {Dir : Type*} (C : CutFamily A Dir) :
    AllNormalsInfinite (normalLengths C) := J.nc.all_normals_infinite C

theorem end_complete {Dir : Type*} (C : CutFamily A Dir) :
    CompleteEnd (normalLengths C) := J.nc.complete_end C

/-- This is surjectivity in the collared comparison class, without a
uniqueness or regularity hypothesis on geodesics in the extension. -/
theorem maximal {D K B : Type*} [TopologicalSpace D] [T2Space D]
    [SecondCountableTopology D] [TopologicalSpace B] {N : Ambient D K}
    {φ : OpenPartialHomeomorph X D} (he : A.IsometricImage N φ)
    {attach : D → B} {mark : Set B} (hp : N.PastEndpoints attach mark)
    (hc : Ambient.Collared attach mark φ.target) : Function.Surjective φ :=
  he.surjective J.nc hp hc

end Joined
end Vacuum.Global.PhysicalAtlas
