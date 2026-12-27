module

public import Vacuum.Global.OverlapInverse
public import Vacuum.Global.IsometryFlow

/-!
# Unique continuation of a chartwise open isometry

The equality of germs is both open and relatively closed in the
common domain. We do not assume uniqueness of embeddings.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient

variable {X I Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (M : Ambient X I) (N : Ambient Y J) (φ : OpenPartialHomeomorph X Y)

def LocalImage : Prop :=
  ∀ i j x, x ∈ φ.source → x ∈ (M.base i).source → φ x ∈ (N.base j).source →
    IsometryJet (M.data i) (N.data j) (M.chartEmbedding N φ i j) (M.base i x)

def SymbolsC1 : Prop :=
  ∀ i z, z ∈ (M.base i).target → ContDiffAt ℝ 1 (M.data i).Γ z

variable {M N φ} {ψ : OpenPartialHomeomorph X Y} {x : X} {i : I} {j : J}

theorem IsometricImage.localImage (h : M.IsometricImage N φ) : M.LocalImage N φ :=
  fun i j x _ => h.jets i j x

theorem chartEmbedding_eval (hi : x ∈ (M.base i).source) :
    M.chartEmbedding N φ i j (M.base i x) = N.base j (φ x) := by
  change N.base j (φ ((M.base i).symm (M.base i x))) = _
  rw [(M.base i).left_inv hi]

theorem LocalImage.symm (h : M.LocalImage N φ) : N.LocalImage M φ.symm := by
  intro j i y hy hj hi
  have hj' : φ (φ.symm y) ∈ (N.base j).source := by rwa [φ.right_inv hy]
  have hx : M.base i (φ.symm y) ∈ (M.chartEmbedding N φ i j).source := by
    refine ⟨(M.base i).map_source hi,?_⟩
    change (M.base i).symm (M.base i (φ.symm y)) ∈ (φ.trans (N.base j)).source
    rw [(M.base i).left_inv hi]
    exact ⟨φ.map_target hy,hj'⟩
  have hrev := (h i j _ (φ.map_target hy) hi hj').inverse hx
  rw [chartEmbedding_eval hi,φ.right_inv hy] at hrev
  exact hrev

theorem LocalImage.jets_near (h : M.LocalImage N φ) (hx : x ∈ φ.source)
    (hi : x ∈ (M.base i).source) (hj : φ x ∈ (N.base j).source) :
    ∀ᶠ z in 𝓝 (M.base i x), IsometryJet (M.data i) (N.data j) (M.chartEmbedding N φ i j) z := by
  have hl := (M.base i).map_source hi
  have ht : Tendsto (M.base i).symm (𝓝 (M.base i x)) (𝓝 x) := by
    simpa only [(M.base i).left_inv hi] using ((M.base i).symm.continuousAt hl).tendsto
  filter_upwards [(M.base i).open_target.mem_nhds hl, ht (φ.open_source.mem_nhds hx),
    ((φ.continuousAt hx).tendsto.comp ht) ((N.base j).open_source.mem_nhds hj)]
      with z hz hzφ hzj
  have he := h i j _ hzφ ((M.base i).map_target hz) hzj
  rwa [(M.base i).right_inv hz] at he

theorem chartEmbedding_congr (hi : x ∈ (M.base i).source) (he : φ =ᶠ[𝓝 x] ψ) :
    M.chartEmbedding N φ i j =ᶠ[𝓝 (M.base i x)] M.chartEmbedding N ψ i j := by
  have ht : Tendsto (M.base i).symm (𝓝 (M.base i x)) (𝓝 x) := by
    simpa only [(M.base i).left_inv hi] using
      ((M.base i).symm.continuousAt ((M.base i).map_source hi)).tendsto
  exact (ht.eventually he).mono fun _ h => congrArg (N.base j) h

theorem LocalImage.germ_closed [T2Space Y] (hD : N.SymbolsC1)
    (hf : M.LocalImage N φ) (hg : M.LocalImage N ψ)
    (hφ : x ∈ φ.source) (hψ : x ∈ ψ.source)
    (h : ∃ᶠ y in 𝓝 x, φ =ᶠ[𝓝 y] ψ) : φ =ᶠ[𝓝 x] ψ := by
  have he : φ x = ψ x := tendsto_nhds_unique_of_frequently_eq
    (φ.continuousAt hφ).tendsto (ψ.continuousAt hψ).tendsto
    (h.mono fun _ hy => hy.self_of_nhds)
  obtain ⟨i,hi⟩ := M.cover x
  obtain ⟨j,hj⟩ := N.cover (φ x)
  have hj' : ψ x ∈ (N.base j).source := he ▸ hj
  have hu := hf.jets_near hφ hi hj
  have hv := hg.jets_near hψ hi hj'
  let f := M.chartEmbedding N φ i j
  let g := M.chartEmbedding N ψ i j
  have hc := (M.base i).continuousAt hi
  have hs : IsometryJet.first f (M.base i x) = IsometryJet.first g (M.base i x) := by
    apply tendsto_nhds_unique_of_frequently_eq
      (hu.self_of_nhds.first_continuous.tendsto.comp hc.tendsto)
      (hv.self_of_nhds.first_continuous.tendsto.comp hc.tendsto)
    apply (h.and_eventually ((M.base i).open_source.eventually_mem hi)).mono
    rintro y ⟨hy,hyi⟩
    have hfg : f =ᶠ[𝓝 (M.base i y)] g := chartEmbedding_congr hyi hy
    exact Prod.ext hfg.self_of_nhds hfg.fderiv_eq
  have hreg : ContDiffAt ℝ 1 (N.data j).Γ (f (M.base i x)) := by
    dsimp only [f]
    rw [chartEmbedding_eval hi]
    exact hD j _ ((N.base j).map_source hj)
  have hnear := IsometryJet.germ_eq hu hv hreg hs
  filter_upwards [(M.base i).open_source.mem_nhds hi,
    (φ.continuousAt hφ).preimage_mem_nhds ((N.base j).open_source.mem_nhds hj),
    (ψ.continuousAt hψ).preimage_mem_nhds ((N.base j).open_source.mem_nhds hj'),
    hc.tendsto.eventually hnear] with y hy h1 h2 heq
  rw [chartEmbedding_eval hy,chartEmbedding_eval hy] at heq
  exact (N.base j).injOn h1 h2 heq

end Vacuum.Global.Ambient
