module

public import Vacuum.Band.Constraint
public import Vacuum.Optical.AffineTrace

/-!
# The affine trace intrinsic to the marked cuts

Classical differentiability of the shear on each regular side is a
consequence of the compactified profile estimates. Combining it with
the raywise integral leaves no jump in the weak shear equation. This
is a statement on the marked cone. The spacetime junction uses the
separate strong limit of the full Riemann tensor.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Vacuum.Band

open Geometry Optical
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {g : ℝ × X → Profile} {c : X → ℝ}

theorem Section.shear_at (h : Section K c g) (x : ↥K)
    {s : ℝ} (hs : 0 < s) (hn : s ≠ affine (c x.val)) :
    (chartRays K g x).ShearAt s := by
  have hne : compact s ≠ c x.val := fun he => hn ((affine_compact hs).symm.trans
    (congrArg affine he))
  have hd := h.second x.property (compact_mem hs) hne
  apply (h.regular x).shear_at hs
  unfold chartRays
  rwa [hd.sdiff_eq]

variable {J ι : Type*} [TopologicalSpace J] [DiscreteTopology J] [Finite J] [Nonempty J]
  {l : Filter ι} [NeBot l] [CompactSpace ↥K]
  {A L σ : ℝ} {d : ι → J → X → ℝ} {e : J → X → ℝ}
  {G : ι → J → ℝ × X → Profile} {F : J → ℝ × X → Profile}

def meeting (K : Set X) (e : J → X → ℝ) (ξ : J × ↥K) := affine (e ξ.1 ξ.2.val)

omit [TopologicalSpace J] [DiscreteTopology J] [Finite J] [Nonempty J]
  [NeBot l] [CompactSpace ↥K] in
theorem Cover.shear_at (h : Cover l K A L σ d e G F)
    (ξ : J × ↥K) (s : ℝ) (hs : 0 < s) (hn : s ≠ meeting K e ξ) :
    (rays K F ξ).ShearAt s :=
  (h ξ.1).ref.shear_at ξ.2 hs hn

theorem Cover.intrinsic (h : Cover l K A L σ d e G F) (ξ : J × ↥K) :
    IntegrableOn (fun s => s*‖markedCurvature (rays K F ξ).G s‖) (Ioi 0) ∧
    ∀ (a b : ℝ), 0 < a → meeting K e ξ ∈ Ioo a b → ∀ i j,
      Junction.NoImpulse a b (meeting K e ξ) (fun s => cutShear (rays K F ξ).G s i j)
        (fun s => -(markedCurvature (rays K F ξ).G s i j + (rays K F ξ).drift s i j)) :=
  h.tube.affine_trace_of_shear h.family (Eventually.of_forall h.second) h.shear_at ξ

end Vacuum.Band
