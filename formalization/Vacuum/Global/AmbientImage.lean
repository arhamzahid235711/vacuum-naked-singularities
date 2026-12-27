module

public import Vacuum.Global.TimelikeArc
public import Vacuum.Global.TimelikeSteps

/-!
# Open images between two C¹ Lorentzian atlases

The source may now be a rough reference. C¹ symbol regularity and global
geodesic flow in the source are not prerequisites. The base map is an
open embedding with C² isometric and time-oriented chart germs.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global.Ambient

variable {X I Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (A : Ambient X I) (N : Ambient Y J) (φ : OpenPartialHomeomorph X Y)

def chartEmbedding (i : I) (j : J) : OpenPartialHomeomorph R4 R4 :=
  (A.base i).symm.trans (φ.trans (N.base j))

structure IsometricImage : Prop where
  full : φ.source = univ
  jets : ∀ i j x, x ∈ (A.base i).source → φ x ∈ (N.base j).source →
    IsometryJet (A.data i) (N.data j) (A.chartEmbedding N φ i j) (A.base i x)

/-- A regular endpoint on the ambient arc. The chart need only cover a
germ of the endpoint, and timelikeness is required here at the endpoint
itself. -/
def ArcEndpoint (N : Ambient Y J) (σ : ℝ → Y) (b : ℝ) : Prop :=
  ContinuousAt σ b ∧ ∃ j, σ b ∈ (N.base j).source ∧
    ContDiffAt ℝ 2 (N.base j ∘ σ) b ∧
    (N.data j).timelike (N.base j (σ b)) (deriv (N.base j ∘ σ) b)

variable {A N φ} {σ : ℝ → Y} {x : X} {t b η B : ℝ} {i : I} {j : J}

theorem Straight.endpoint (h : N.Straight σ) (ht : b ∈ Icc (-1 : ℝ) 0) :
    N.ArcEndpoint σ b := by
  obtain ⟨j,p,u,rfl,hL⟩ := h
  obtain ⟨htg,hu⟩ := hL _ ht
  let y (s : ℝ) := p + s • u
  let z := (N.base j).symm ∘ y
  have hy : ContDiffAt ℝ 2 y b :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hd : HasDerivAt y u b := by simpa [y] using ((hasDerivAt_id' b).smul_const u).const_add p
  have he : N.base j ∘ z =ᶠ[𝓝 b] y := by
    filter_upwards [hy.continuousAt.preimage_mem_nhds ((N.base j).open_target.mem_nhds htg)]
      with s hs
    exact (N.base j).right_inv hs
  refine ⟨((N.base j).symm.continuousAt htg).comp (f := y) hy.continuousAt,
    j,(N.base j).map_target htg,hy.congr_of_eventuallyEq he,?_⟩
  change (N.data j).timelike ((N.base j ∘ z) b) (deriv (N.base j ∘ z) b)
  rw [he.self_of_nhds,he.deriv_eq,hd.deriv]
  exact hu

namespace IsometricImage
variable (H : A.IsometricImage N φ)
include H

theorem src (x : X) : x ∈ φ.source := by rw [H.full]; exact mem_univ _

theorem source_embedding (hi : x ∈ (A.base i).source) (hj : φ x ∈ (N.base j).source) :
    A.base i x ∈ (A.chartEmbedding N φ i j).source := by
  rw [chartEmbedding,OpenPartialHomeomorph.trans_source]
  refine ⟨(A.base i).map_source hi,?_⟩
  rw [mem_preimage,(A.base i).left_inv hi]
  exact ⟨H.src _,hj⟩

/-- A pulled-back arc is C² wherever it lies in the source and preserves
the timelike acceleration test. The source chart can be chosen anew
for each event. -/
theorem arc (hc : ContinuousAt σ t) (hy : ContDiffAt ℝ 2 (N.base j ∘ σ) t)
    (hs : σ t ∈ φ.target) (hi : φ.symm (σ t) ∈ (A.base i).source)
    (hj : σ t ∈ (N.base j).source)
    (ht : ArcTest (N.data j) (N.base j ∘ σ) η B t) :
    ContDiffAt ℝ 2 (A.base i ∘ φ.symm ∘ σ) t ∧
      ArcTest (A.data i) (A.base i ∘ φ.symm ∘ σ) η B t := by
  let z := A.base i ∘ φ.symm ∘ σ
  have hj' : φ (φ.symm (σ t)) ∈ (N.base j).source := (φ.right_inv hs).symm ▸ hj
  have hf := (φ.symm.continuousAt hs).comp hc
  have hz : ContinuousAt z t := ((A.base i).continuousAt hi).comp (f := φ.symm ∘ σ) hf
  have he : N.base j ∘ σ =ᶠ[𝓝 t] A.chartEmbedding N φ i j ∘ z := by
    filter_upwards [hf.preimage_mem_nhds ((A.base i).open_source.mem_nhds hi),
      hc.preimage_mem_nhds (φ.open_target.mem_nhds hs)] with s hsi hss
    change φ.symm (σ s) ∈ (A.base i).source at hsi
    change N.base j (σ s) = N.base j (φ ((A.base i).symm (A.base i (φ.symm (σ s)))))
    rw [(A.base i).left_inv hsi,φ.right_inv hss]
  have hjt := H.jets _ _ _ hi hj'
  have hd := hjt.inverse_germ (z := z) (H.source_embedding hi hj') hz he hy
  exact ⟨hd,hjt.arc_pull hd he ht⟩

end IsometricImage
end Vacuum.Global.Ambient
