module

public import Vacuum.Global.CentreScaling
public import Vacuum.Global.FrameCurvature

/-!
# Centre obstruction to an extension (MS-R2)

If an image centre has an endpoint, every smooth point of the
homothetic region has zero curvature. A single nonflat cell excludes
an endpoint in every oriented C² isometric image in a C¹ atlas.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace Vacuum.Global

theorem ScalingPatch.frame_ball {Y : Type*} [TopologicalSpace Y]
    {A D : CoordinateData} {e : OpenPartialHomeomorph Y R4} {z q : R4} {r R M : ℝ}
    (P : ScalingPatch A D e (closedBall z r) q R (2*r) M) (hr : 0 < r) :
    FrameBall A.Γ z r M := by
  refine ⟨hr,P.bound,P.source,?_⟩
  linarith only [P.short,mul_nonneg hr.le P.bound]

namespace Ambient
variable {X I Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  (A : Ambient X I)

/-- One smooth point of nonzero curvature. -/
def Nonflat (U : Set X) : Prop :=
  ∃ x ∈ U, ∃ i, x ∈ (A.base i).source ∧
    ContDiffAt ℝ 1 (A.data i).Γ (A.base i x) ∧
      ∃ u v w, symbolCurvature (A.data i).Γ (A.base i x) u v w ≠ 0

namespace CentreScaling
variable {A} {N : Ambient Y J} {U : Set X} {H : ℝ → X → X}
  {o x : X} {p : ℝ → X} {i : I} {y : Y} {φ : OpenPartialHomeomorph X Y}
  (C : A.CentreScaling U H o p) (E : A.IsometricImage N φ)
include C E

theorem frame (hlim : Tendsto (φ ∘ p) (𝓝[>] (0 : ℝ)) (𝓝 y))
    (hx : x ∈ U) (hi : x ∈ (A.base i).source) :
    ∃ Q, ParallelFrame (A.data i).Γ (A.base i x) Q := by
  obtain ⟨j,hj⟩ := N.cover y
  have hq := (N.base j).map_source hj
  have hf := C.scales.image E
  obtain ⟨r,R,M,hr,-,hp,hm⟩ := hf.patch hx hi hq univ_mem
  have hs := (hf.smallAt_iff hx hi).mp (C.propagate E hlim hj hx)
  obtain ⟨δ,hd,ht⟩ := hp.approx hm (mem_closedBall_self hr.le) hs
    (A.regular i _ ((A.base i).map_source hi)).toRegularAt (N.regular j _ hq).toRegularAt
  exact (hp.frame_ball hr).exact_frame hd ht

theorem flat (hlim : Tendsto (φ ∘ p) (𝓝[>] (0 : ℝ)) (𝓝 y))
    (hx : x ∈ U) (hi : x ∈ (A.base i).source)
    (hg : ContDiffAt ℝ 1 (A.data i).Γ (A.base i x)) (u v w : R4) :
    symbolCurvature (A.data i).Γ (A.base i x) u v w = 0 := by
  obtain ⟨Q,hQ⟩ := C.frame E hlim hx hi
  exact hQ.flat hg u v w

/-- **MS-R2.** The centre has no interior endpoint, even in an
extension without a causal order hypothesis. -/
theorem no_endpoint (h : A.Nonflat U) :
    ¬ ∃ y, Tendsto (φ ∘ p) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
  obtain ⟨x,hx,i,hi,hg,u,v,w,hn⟩ := h
  rintro ⟨y,hlim⟩
  exact hn (C.flat E hlim hx hi hg u v w)

end CentreScaling
end Ambient
end Vacuum.Global
