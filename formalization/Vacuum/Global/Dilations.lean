module

public import Vacuum.Global.CentreScaling
public import Vacuum.Global.AxisMetric

/-!
# From homogeneous coordinate data to geometric dilations (MS-R2)

Each point only needs one dilation chart, which may differ from
point to point. The scale homothety law is checked from the equality
of the metric coefficients on the corresponding chart germ.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

namespace IsometryJet
variable {A D : CoordinateData} {Φ : R4 → R4} {x : R4} {t : ℝ}

theorem scale_both (h : IsometryJet A D Φ x) (ht : 0 < t) :
    IsometryJet (A.scaled t) (D.scaled t) Φ x := by
  refine ⟨h.src.scaled ht,h.tgt.scaled ht,h.reg,?_,?_⟩
  · filter_upwards [h.metric] with y hy
    intro v w
    rw [CoordinateData.scaled_g,CoordinateData.scaled_g,hy]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos ht) h.future

theorem dilation_derivative (he : Φ =ᶠ[𝓝 x] (fun y => t • y)) :
    fderiv ℝ Φ x = t • ContinuousLinearMap.id ℝ R4 :=
  (((hasFDerivAt_id (𝕜 := ℝ) x).const_smul t).congr_of_eventuallyEq he).fderiv

theorem of_dilation (ht : 0 < t) (h : A.LeviAt x) (h' : A.LeviAt (t • x))
    (he : Φ =ᶠ[𝓝 x] (fun y => t • y))
    (hg : ∀ᶠ y in 𝓝 x, A.g (t • y) = A.g y)
    (ho : A.g (t • x) (A.T (t • x)) (A.T x) < 0) :
    IsometryJet (A.scaled t) A Φ x := by
  have heq : Φ x = t • x := he.self_of_nhds
  refine ⟨h.scaled ht,by rwa [heq],(contDiffAt_id.const_smul t).congr_of_eventuallyEq he,?_,?_⟩
  · filter_upwards [he.eventually_nhds,hg] with y hy hy'
    intro v w
    rw [CoordinateData.scaled_g,dilation_derivative hy,hy.self_of_nhds,hy']
    change t ^ 2 * A.g y v w = A.g y (t • v) (t • w)
    simp only [map_smul,smul_eq_mul]
    change t ^ 2 * A.g y v w = t * (t * A.g y v w)
    ring
  rw [heq,dilation_derivative he]
  change A.g (t • x) (A.T (t • x)) (t • A.T x) < 0
  rw [map_smul,smul_eq_mul]
  exact mul_neg_of_pos_of_neg ht ho

end IsometryJet

namespace Ambient
variable {X I Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Ambient X I} {N : Ambient Y J} {f : X → Y} {x : X} {i : I} {j : J} {t : ℝ}

theorem ScaleAt.of_chart (ht : 0 < t) (hx : x ∈ (A.base i).source)
    (hy : f x ∈ (N.base j).source) (hc : ContinuousAt f x)
    (h : IsometryJet ((A.data i).scaled t) (N.data j)
      (N.base j ∘ f ∘ (A.base i).symm) (A.base i x)) :
    A.ScaleAt N f t x := by
  refine ⟨hc,?_⟩
  intro k l hk hl
  have h₁ := (A.change k i _ hk hx).scale_both ht
  have h₂ : IsometryJet ((A.data k).scaled t) (N.data j)
      (N.base j ∘ f ∘ (A.base k).symm) (A.base k x) := by
    apply h₁.comp_jet
    · simp only [Function.comp_apply,(A.base k).left_inv hk]
      exact h
    have hs := (A.base k).symm.continuousAt ((A.base k).map_source hk)
    filter_upwards [hs.preimage_mem_nhds ((A.base i).open_source.mem_nhds
      (show (A.base k).symm (A.base k x) ∈ (A.base i).source by
        rwa [(A.base k).left_inv hk]))] with y hy'
    change (A.base k).symm y ∈ (A.base i).source at hy'
    simp only [Function.comp_apply,(A.base i).left_inv hy']
  apply h₂.comp_jet
  · simp only [Function.comp_apply,(A.base k).left_inv hk]
    exact N.change j l _ hy hl
  have hs := (A.base k).symm.continuousAt ((A.base k).map_source hk)
  have hm : ContinuousAt (f ∘ (A.base k).symm) (A.base k x) :=
    (show ContinuousAt f ((A.base k).symm (A.base k x)) by
      rwa [(A.base k).left_inv hk]).comp hs
  filter_upwards [hm.preimage_mem_nhds ((N.base j).open_source.mem_nhds
    (show (f ∘ (A.base k).symm) (A.base k x) ∈ (N.base j).source by
      simpa only [Function.comp_apply,(A.base k).left_inv hk] using hy))] with y hy'
  change f ((A.base k).symm y) ∈ (N.base j).source at hy'
  simp only [Function.comp_apply,(N.base j).left_inv hy']

/-- Component-level homogeneity on a single chart germ. -/
structure DilatesAt (A : Ambient X I) (f : X → X) (t : ℝ) (i : I) (x : X) : Prop where
  src : x ∈ (A.base i).source
  rule : ∀ᶠ y in 𝓝 x, f y ∈ (A.base i).source ∧ A.base i (f y) = t • A.base i y
  metric : ∀ᶠ z in 𝓝 (A.base i x), (A.data i).g (t • z) = (A.data i).g z
  orient : (A.data i).g (t • A.base i x) ((A.data i).T (t • A.base i x))
    ((A.data i).T (A.base i x)) < 0

namespace DilatesAt
variable {f : X → X} (h : A.DilatesAt f t i x)
include h

theorem coordinates : A.base i ∘ f ∘ (A.base i).symm =ᶠ[𝓝 (A.base i x)]
    (fun z => t • z) := by
  have hx := (A.base i).map_source h.src
  have he : Tendsto (A.base i).symm (𝓝 (A.base i x)) (𝓝 x) := by
    simpa only [(A.base i).left_inv h.src] using ((A.base i).symm.continuousAt hx).tendsto
  filter_upwards [he.eventually h.rule,(A.base i).open_target.mem_nhds hx] with z hz ht
  simp only [Function.comp_apply,hz.2,(A.base i).right_inv ht]

theorem cont : ContinuousAt f x := by
  have he : f =ᶠ[𝓝 x] (fun y => (A.base i).symm (t • A.base i y)) := by
    filter_upwards [h.rule] with y hy
    rw [← hy.2,(A.base i).left_inv hy.1]
  have hs : t • A.base i x ∈ (A.base i).target := by
    rw [← h.rule.self_of_nhds.2]
    exact (A.base i).map_source h.rule.self_of_nhds.1
  exact (((A.base i).symm.continuousAt hs).comp (f := fun y => t • A.base i y)
    ((A.base i).continuousAt h.src |>.const_smul t)).congr_of_eventuallyEq he

theorem scale (ht : 0 < t) : A.ScaleAt A f t x := by
  apply ScaleAt.of_chart ht h.src h.rule.self_of_nhds.1 h.cont
  refine IsometryJet.of_dilation ht (A.regular i _ ((A.base i).map_source h.src))
    (A.regular i _ ?_) h.coordinates h.metric h.orient
  rw [← h.rule.self_of_nhds.2]
  exact (A.base i).map_source h.rule.self_of_nhds.1

end DilatesAt
end Ambient
end Vacuum.Global
