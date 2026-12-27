module

public import Vacuum.Global.MetricRegularity

/-!
# First-order metric maps in the regular atlases
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient
open Geometry CoordinateData

variable {X I Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {M : Ambient X I} {N : Ambient Y J} {i : I} {j : J}
  {φ : OpenPartialHomeomorph X Y} {x : X} {z : Vec}

theorem SymbolsC3.normal (H : M.SymbolsC3) (hz : z ∈ (M.base i).target) :
    Nonempty (Normal (H.one.chart i) (M.data i).T z) := by
  have hΓ : ContDiffAt ℝ 3 (orientedData (H.one.chart i) (M.data i).T).Γ z :=
    (H i z hz).congr_of_eventuallyEq (((M.base i).open_target.eventually_mem hz).mono
      fun _ hy => H.one.coefficients hy)
  obtain ⟨G⟩ := fan_exists hΓ
  exact Normal.exists_of_fan G (H.one.oriented i) hz

theorem SymbolsC3.smooth (H : M.SymbolsC3) (K : N.SymbolsC3)
    {F : OpenPartialHomeomorph Vec Vec} (hs : z ∈ F.source)
    (hz : z ∈ (M.base i).target) (hw : F z ∈ (N.base j).target)
    (hf : ∀ᶠ y in 𝓝 z, MetricJet (M.data i) (N.data j) F y) :
    ContDiffAt ℝ 3 F z := by
  obtain ⟨A⟩ := H.normal hz
  obtain ⟨B⟩ := K.normal hw
  refine A.regular B rfl hs ?_
  filter_upwards [hf,(M.base i).open_target.eventually_mem hz,
    (F.continuousAt hs).eventually ((N.base j).open_target.eventually_mem hw)] with y hy hx hw'
  exact ⟨((H.one.oriented i).regular hx).1.toRegularAt,
    ((K.one.oriented j).regular hw').1.toRegularAt,hy.diff,hy.metric,hy.future⟩

/-- First derivatives in all charts and no C² assumption. -/
def FirstImage (M : Ambient X I) (N : Ambient Y J) (φ : OpenPartialHomeomorph X Y) :=
  ∀ i j x, x ∈ φ.source → x ∈ (M.base i).source → φ x ∈ (N.base j).source →
    MetricJet (M.data i) (N.data j) (M.chartEmbedding N φ i j) (M.base i x)

theorem FirstImage.near (h : M.FirstImage N φ) (hx : x ∈ φ.source)
    (hi : x ∈ (M.base i).source) (hj : φ x ∈ (N.base j).source) :
    ∀ᶠ y in 𝓝 (M.base i x), MetricJet (M.data i) (N.data j) (M.chartEmbedding N φ i j) y := by
  have hl := (M.base i).map_source hi
  have ht : Tendsto (M.base i).symm (𝓝 (M.base i x)) (𝓝 x) := by
    simpa only [(M.base i).left_inv hi] using ((M.base i).symm.continuousAt hl).tendsto
  filter_upwards [(M.base i).open_target.mem_nhds hl, ht (φ.open_source.mem_nhds hx),
    ((φ.continuousAt hx).tendsto.comp ht) ((N.base j).open_source.mem_nhds hj)]
      with y hy hyφ hyj
  have he := h i j _ hyφ ((M.base i).map_target hy) hyj
  rwa [(M.base i).right_inv hy] at he

theorem FirstImage.upgrade (h : M.FirstImage N φ) (H : M.SymbolsC3) (K : N.SymbolsC3) :
    M.LocalImage N φ := by
  intro i j x hx hi hj
  have hf := h.near hx hi hj
  have hs : M.base i x ∈ (M.chartEmbedding N φ i j).source := by
    refine ⟨(M.base i).map_source hi,?_⟩
    change (M.base i).symm (M.base i x) ∈ (φ.trans (N.base j)).source
    rw [(M.base i).left_inv hi]
    exact ⟨hx,hj⟩
  have hy := (M.base i).map_source hi
  have hw : M.chartEmbedding N φ i j (M.base i x) ∈ (N.base j).target := by
    rw [chartEmbedding_eval hi]
    exact (N.base j).map_source hj
  exact ⟨M.regular _ _ hy,N.regular _ _ hw,(H.smooth K hs hy hw hf).of_le (by norm_num),
    hf.mono fun _ he => he.metric,hf.self_of_nhds.future⟩

theorem LocalImage.first (h : M.LocalImage N φ) : M.FirstImage N φ := by
  intro i j x hx hi hj
  have hh := h i j x hx hi hj
  exact ⟨hh.src.toRegularAt,hh.tgt.toRegularAt,hh.deriv.differentiableAt,hh.metric_at,hh.future⟩

end Vacuum.Global.Ambient
