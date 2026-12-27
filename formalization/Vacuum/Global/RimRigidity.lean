module

public import Vacuum.Global.RimDerivative

/-!
# Pointwise markings determine isometries of a connected interior

A single entering arc from a regular null face is enough. The
comparison maps are not required to agree on any initial open germ.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global
open Ambient IsometryJet

variable {X I Y J B C : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace C] {a : X → B} {b : Y → C}
  {M : Ambient X I} {N : Ambient Y J} {p : B} {q : C} {P : Rim M a p} {Q : Rim N b q}
  {F G : B → C} {φ ψ : OpenPartialHomeomorph X Y}

namespace Ambient

theorem IsometricImage.equal_from_jet [PreconnectedSpace X] [T2Space Y]
    (hN : N.SymbolsC1) (hφ : M.IsometricImage N φ) (hψ : M.IsometricImage N ψ)
    {x : X} {i : I} {j : J} (hi : x ∈ (M.base i).source)
    (hj : φ x ∈ (N.base j).source) (hk : ψ x ∈ (N.base j).source)
    (he : first (M.chartEmbedding N φ i j) (M.base i x) =
      first (M.chartEmbedding N ψ i j) (M.base i x)) : (φ : X → Y) = ψ := by
  have hr : ContDiffAt ℝ 1 (N.data j).Γ (M.chartEmbedding N φ i j (M.base i x)) := by
    rw [chartEmbedding_eval hi]
    exact hN j _ ((N.base j).map_source hj)
  have hl := germ_eq (hφ.localImage.jets_near (hφ.src _) hi hj)
    (hψ.localImage.jets_near (hψ.src _) hi hk) hr he
  have h : φ =ᶠ[𝓝 x] ψ := by
    filter_upwards [(M.base i).open_source.mem_nhds hi,
      hφ.continuous.continuousAt.preimage_mem_nhds ((N.base j).open_source.mem_nhds hj),
      hψ.continuous.continuousAt.preimage_mem_nhds ((N.base j).open_source.mem_nhds hk),
      (M.base i).continuousAt hi |>.tendsto.eventually hl] with z hz h₁ h₂ he'
    rw [chartEmbedding_eval hz,chartEmbedding_eval hz] at he'
    exact (N.base j).injOn h₁ h₂ he'
  funext y
  exact (LocalImage.germ_along hN hφ.localImage hψ.localImage isPreconnected_univ
    (fun z _ => ⟨hφ.src z,hψ.src z⟩) (mem_univ x) (mem_univ y) h).self_of_nhds

end Ambient

namespace Rim

theorem Entry.parameters (A : P.Entry) :
    Tendsto (fun t => ((M.data P.i).Γ (M.base P.i (A.curve t)), A.velocity t))
      (𝓝[>] 0) (𝓝 (P.Γ (P.coord p), A.start)) := by
  have ht := P.approaches A.approaches
  have hc := P.regular.continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)
  exact (hc.congr' ((P.symbol.comp_tendsto ht).symm)).prodMk_nhds A.limit

theorem Trace.unique [PreconnectedSpace X] [T2Space Y] {m : Set B}
    (H : P.Trace Q F) (K : P.Trace Q G)
    (ha : Continuous a) (hN : N.SymbolsC1) (hm : P.NullFace m)
    (A : P.Entry) (h : EqOn F G m)
    (hφ : M.IsometricImage N φ) (hf : ∀ x, F (a x) = b (φ x))
    (hψ : M.IsometricImage N ψ) (hg : ∀ x, G (a x) = b (ψ x)) :
    (φ : X → Y) = ψ := by
  have hj := H.equal K hm h (H.metric ha hf hφ A) (K.metric ha hg hψ A)
  have h₁ := H.first_limit ha hf A
  have h₂ := K.first_limit ha hg A
  rw [← hj] at h₂
  have hv := H.aligned hf hφ A
  have hw := K.aligned hg hψ A
  have he : first (M.chartEmbedding N φ P.i Q.i) ∘ (M.base P.i ∘ A.curve)
      =ᶠ[𝓝[>] 0] first (M.chartEmbedding N ψ P.i Q.i) ∘ (M.base P.i ∘ A.curve) := by
    apply from_boundary (A := M.data P.i) (D := N.data Q.i) (G := Q.Γ)
      (u := A.velocity) Q.regular A.parameters h₁ h₂
    filter_upwards [A.smooth,hv,hw] with t ht h₃ h₄
    exact ⟨ht,h₃.2.2.1,h₃.2.2.2,h₄.2.2⟩
  obtain ⟨t,ht,h₃,h₄⟩ := (he.and (hv.and hw)).exists
  exact hφ.equal_from_jet hN hψ h₃.1 h₃.2.1 h₄.2.1 ht

end Rim
end Vacuum.Global
