module

public import Vacuum.Global.AmbientImage

/-!
# Causal segments transported by C² isometries

Finite concatenations of chartwise C¹ causal pieces suffice to place
points in a prescribed causal diamond. This only needs inclusion in the
ambient relation. We do not identify that relation with a piecewise C¹
approximation to every Lipschitz causal curve.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

namespace IsometryJet
variable {A D : CoordinateData} {Φ : R4 → R4} {x v : R4} (h : IsometryJet A D Φ x)
include h

theorem null_push (hv : A.null x v) : D.null (Φ x) (fderiv ℝ Φ x v) := by
  let T := fderiv ℝ Φ x (A.T x)
  have ht : D.g (Φ x) T T < 0 := (h.metric_at _ _).symm.trans_lt h.src.orient
  have hD : FutureTimelike (D.g (Φ x)) T (D.T (Φ x)) :=
    ⟨h.tgt.orient,(h.tgt.signature.symm _ _).trans_lt h.future⟩
  have hN : FutureNull (D.g (Φ x)) T (fderiv ℝ Φ x v) :=
    ⟨(h.metric_at _ _).symm.trans hv.1,(h.metric_at _ _).symm.trans_lt hv.2⟩
  exact ⟨hN.1,h.tgt.signature.future_pair ht hD hN⟩

theorem timelike_push (hv : A.timelike x v) : D.timelike (Φ x) (fderiv ℝ Φ x v) := by
  let T := fderiv ℝ Φ x (A.T x)
  have ht : D.g (Φ x) T T < 0 := (h.metric_at _ _).symm.trans_lt h.src.orient
  have hD : FutureTimelike (D.g (Φ x)) T (D.T (Φ x)) :=
    ⟨h.tgt.orient,(h.tgt.signature.symm _ _).trans_lt h.future⟩
  have hV : FutureTimelike (D.g (Φ x)) T (fderiv ℝ Φ x v) :=
    ⟨(h.metric_at _ _).symm.trans_lt hv.1,(h.metric_at _ _).symm.trans_lt hv.2⟩
  exact ⟨hV.1,h.tgt.signature.timelike_pair ht hD hV⟩

end IsometryJet

namespace Ambient
variable {X I Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (A : Ambient X I)

/-- One witness in a chart for a nonzero causal derivative, continuous
in the parameter. The chart may depend on the individual point. -/
def CausalAt (γ : ℝ → X) (t : ℝ) : Prop :=
  ContinuousAt γ t ∧ ∃ i v, γ t ∈ (A.base i).source ∧
    ContDiffAt ℝ 1 (A.base i ∘ γ) t ∧ HasDerivAt (A.base i ∘ γ) v t ∧
    ((A.data i).null (A.base i (γ t)) v ∨ (A.data i).timelike (A.base i (γ t)) v)

/-- A witnessed causal link. We include equality and allow finitely many
pieces with different parametrizations and chart domains. -/
inductive Link : X → X → Prop
  | refl (x) : Link x x
  | segment {γ : ℝ → X} {s t : ℝ} (hst : s ≤ t)
      (arc : ∀ r ∈ Icc s t, A.CausalAt γ r) : Link (γ s) (γ t)
  | trans {x y z} : Link x y → Link y z → Link x z

variable {A} {N : Ambient Y J} {φ : OpenPartialHomeomorph X Y} {γ : ℝ → X}
  {s t : ℝ} {x y : X}

theorem ArcEndpoint.causal (h : A.ArcEndpoint γ t) : A.CausalAt γ t := by
  obtain ⟨hc,i,hi,hd,ht⟩ := h
  exact ⟨hc,i,_,hi,hd.of_le (by norm_num),(hd.differentiableAt (by norm_num)).hasDerivAt,
    Or.inr ht⟩

theorem Straight.link (h : A.Straight γ) (hs : -1 ≤ s) (hst : s ≤ t) (ht : t ≤ 0) :
    A.Link (γ s) (γ t) :=
  .segment hst fun _ hr => (h.endpoint ⟨hs.trans hr.1,hr.2.trans ht⟩).causal

namespace IsometricImage
variable (H : A.IsometricImage N φ)
include H

theorem continuous : Continuous φ :=
  continuous_iff_continuousAt.mpr fun x => φ.continuousAt (H.src x)

theorem causal (h : A.CausalAt γ t) : N.CausalAt (φ ∘ γ) t := by
  obtain ⟨hc,i,v,hi,hd,hv,hor⟩ := h
  obtain ⟨j,hj⟩ := N.cover (φ (γ t))
  have hjt := H.jets i j _ hi hj
  have he : N.base j ∘ φ ∘ γ =ᶠ[𝓝 t] A.chartEmbedding N φ i j ∘ (A.base i ∘ γ) := by
    filter_upwards [hc.preimage_mem_nhds ((A.base i).open_source.mem_nhds hi)] with s hs
    change N.base j (φ (γ s)) = N.base j (φ ((A.base i).symm (A.base i (γ s))))
    rw [(A.base i).left_inv hs]
  have hr : ContDiffAt ℝ 1 (A.chartEmbedding N φ i j) ((A.base i ∘ γ) t) :=
    hjt.reg.of_le (by norm_num)
  refine ⟨H.continuous.continuousAt.comp hc,j,_,hj,(hr.comp t hd).congr_of_eventuallyEq he,
    (hjt.deriv.comp_hasDerivAt t hv).congr_of_eventuallyEq he,?_⟩
  have hval : N.base j ((φ ∘ γ) t) = A.chartEmbedding N φ i j (A.base i (γ t)) :=
    he.self_of_nhds
  rw [hval]
  exact hor.imp hjt.null_push hjt.timelike_push

theorem link (h : A.Link x y) : N.Link (φ x) (φ y) := by
  induction h with
  | refl => exact .refl _
  | @segment γ s t hst arc =>
    exact .segment (γ := φ ∘ γ) hst fun r hr => H.causal (arc r hr)
  | trans _ _ h₁ h₂ => exact .trans h₁ h₂

end IsometricImage
end Ambient
end Vacuum.Global
