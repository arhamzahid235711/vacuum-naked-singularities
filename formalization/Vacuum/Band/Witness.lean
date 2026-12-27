module

public import Vacuum.Clock.Calibration

/-!
# Simultaneous realization of the clock and optical hypotheses

The normalized profiles are those of a Minkowski cone, measured in
the orthonormal frames of FlatPatch. The moving graph is a designated
regular cut. Its location changes with the index and the direction.
The construction illustrates consistency and does not model a
nonzero limiting singularity.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix
namespace Vacuum.Band.Witness
open Geometry Optical Clock Clock.Calibration

def flat : ℝ × Label → Profile := fun _ => (1,1,1)

theorem realized (x : Label) {s : ℝ} (hs : 0 < s) : (ray flat x).VacuumAt s := by
  have hT : 0 < s+1 := by linarith
  refine Ray.vacuum_of_launch (FlatCone.launch (s+1) hT) Lorentz.flat_vacuum
    (y := x) (a := FlatCone.frame x) ⟨hs,by change s < s+1; linarith⟩ (mem_univ _) ?_ ?_
  · rw [FlatCone.metric_frame,Matrix.det_smul,Fintype.card_fin,Matrix.det_one]
    positivity
  exact Eventually.of_forall fun t => (FlatCone.metric_frame hT x t).symm

theorem smooth : SmoothSection patch flat := by
  refine ⟨⟨fun _ _ => zero_lt_one,fun _ _ => Matrix.PosDef.one,fun _ _ => Matrix.det_one,
    ?_⟩,fun _ _ => contDiffAt_const,?_⟩
  · intro z _
    simp [flat]
  intro z _
  rw [show fderiv ℝ flat = 0 from fderiv_const _]
  exact contDiffAt_const

private theorem same {D W : Type*} [PseudoMetricSpace W] (f : D → W) (S : Set D) :
    TendstoUniformlyOn (fun _ : ℕ => f) f atTop S :=
  tendstoUniformlyOn_iff.mpr (fun _ he => Eventually.of_forall fun _ _ _ => by simpa)

theorem source {σ : ℝ} (hs : 0 < σ) (ht : σ ≤ 1) :
    TwoJets atTop patch 0 0 σ (fun _ : ℕ => middle) middle (fun _ => flat) flat := by
  have hb : PowerBound patch 0 0 σ middle (fderiv ℝ flat) := by
    rw [show fderiv ℝ flat = 0 from fderiv_const _]
    refine ⟨convex_patch,le_rfl,le_rfl,hs,ht,?_,continuousOn_const,
      fun _ _ _ => differentiableAt_const _,?_⟩
    · intro x _ y _
      simp [middle]
    intro z _ _
    rw [show fderiv ℝ (0 : ℝ × Label → (ℝ × Label →L[ℝ] Profile)) = 0 from fderiv_const _]
    simp
  have hmid : InRange patch middle := by intro _ _; norm_num [middle]
  refine ⟨hmid,Eventually.of_forall (fun _ => hmid),fun _ _ => differentiableAt_const _,
    Eventually.of_forall (fun _ => smooth.first),fun _ _ => same _ _,compact_patch,hb,
    Eventually.of_forall (fun _ => hb),Eventually.of_forall (fun _ => smooth.second),
    same _ _,fun _ _ => same _ _,fun _ _ => same _ _⟩

def pos (i : ℕ) (_ : Unit) := imageCut (clock (amplitude i)) middle
def ref (_ : Unit) := imageCut (clock 0) middle

theorem cover {σ : ℝ} (hs : 0 < σ) (ht : σ ≤ 1) :
    ∃ A, Cover atTop patch A (3 * max 0 1) σ pos ref (fun _ _ => flat) (fun _ => flat) := by
  have hh (x : Label) (_ : x ∈ patch) : imageCut (clock 0) middle x ∈ Ioo (0:ℝ) 1 := by
    rw [moving_front]
    norm_num
  obtain ⟨A,ha⟩ := stable.moving (source hs ht) hh
  exact ⟨A,fun _ => ⟨ha,smooth.normalized,fun _ => smooth⟩⟩

local instance : CompactSpace ↥patch := isCompact_iff_compactSpace.mp compact_patch
local instance : Nonempty ↥patch := ⟨⟨0,zero_mem⟩⟩

def sky (_ : Unit) := flat

/-- A single positive-area angular patch with all joint and affine
conclusions and an open geometric vacuum witness on every generator. -/
theorem example_convergence {σ : ℝ} (hs : 0 < σ) (ht : σ ≤ 1) :
    ∃ A, ∃ h : Cover atTop patch A (3 * max 0 1) σ pos ref (fun _ => sky) sky,
      (∀ j, ChartConclusions (atTop : Filter ℕ) volume patch σ (fun _ => sky j) (sky j)) ∧
      AffineConclusions atTop (fun _ => rays patch sky) (rays patch sky) h.families h.family := by
  obtain ⟨A,h⟩ := cover hs ht
  refine ⟨A,h,marked_optics (ν := volume) h ?_⟩
  exact fun ξ => ⟨1,fun _ ht _ => realized ξ.2.val ht⟩

end Vacuum.Band.Witness
