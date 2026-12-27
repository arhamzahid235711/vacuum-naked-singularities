module

public import Vacuum.Global.CommonCoordinates

/-!
# A common isometric germ from the spatial metric comparison
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Cone.Marked.Synchronous
open Ambient

variable {I J X Y B C E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace C] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Ambient X I} {N : Ambient Y J} {a : X → B} {b : Y → C}
  {P : Marked a E} {Q : Marked b E}
  (H : P.Synchronous M) (K : Q.Synchronous N)

def Agree := ∀ x : E, ∀ᶠ z in 𝓝 (toCone x), H.G (P.chart z) = K.G (Q.chart z)

variable [Nonempty X] [Nonempty Y]

def good := {x : X | x ∈ (P.lift Q).source ∧ a x ∈ P.chart '' H.W ∧
    b (P.lift Q x) ∈ Q.chart '' K.W ∧ H.G (a x) = K.G (b (P.lift Q x))}

variable {H K}

theorem Agree.collared (h : H.Agree K) : Collared a P.mark (H.good K) := by
  rintro _ ⟨x,rfl⟩
  have he := (H.opened.eventually_mem (H.initial x)).and
    ((K.opened.eventually_mem (K.initial x)).and (h x))
  have ht : Tendsto P.chart.symm (𝓝 (P.chart (toCone x))) (𝓝 (toCone x)) := by
    simpa only [P.chart.left_inv (P.cone x)] using
      (P.chart.symm.continuousAt (P.chart.map_source (P.cone x))).tendsto
  refine ⟨_,inter_mem (P.chart.open_target.mem_nhds (P.chart.map_source (P.cone x)))
    (ht.eventually he),?_⟩
  intro y hy
  obtain ⟨hy,h₁,h₂,hh⟩ := hy
  have hs : y ∈ (P.lift Q).source := P.lift_source Q ⟨hy,K.inside h₂⟩
  have he' : Q.chart (P.chart.symm (a y)) = b (P.lift Q y) := (P.lifted Q hs).symm
  exact ⟨hs,⟨_,h₁,P.chart.right_inv hy⟩,⟨_,h₂,he'⟩,by
    rw [← he',← (show H.G (P.chart (P.chart.symm (a y))) = K.G (Q.chart (P.chart.symm (a y)))
      from hh),P.chart.right_inv hy]⟩

variable [ProperSpace E]

theorem jet {x : X} (hx : x ∈ H.good K) {i : I} {j : J}
    (hi : x ∈ (M.base i).source) (hj : P.lift Q x ∈ (N.base j).source) :
    MetricJet (M.data i) (N.data j)
      (M.chartEmbedding N (P.lift Q) i j) (M.base i x) := by
  obtain ⟨hs,hx,hy,he⟩ := hx
  obtain ⟨U,hU,hu⟩ := H.clock hx hi
  obtain ⟨V,hV,hv⟩ := K.clock hy hj
  let φ := M.chartEmbedding N (P.lift Q) i j
  have hf : φ (M.base i x) = N.base j (P.lift Q x) := chartEmbedding_eval hi
  have hφ : M.base i x ∈ φ.source := by
    refine ⟨(M.base i).map_source hi,?_⟩
    change (M.base i).symm (M.base i x) ∈ ((P.lift Q).trans (N.base j)).source
    rw [(M.base i).left_inv hi]
    exact ⟨hs,hj⟩
  rw [← hf] at hV hv
  rw [← he] at hv
  exact hu.compare hv hU hV (φ.continuousAt hφ) (P.coordinates Q M N hs hi hj)

theorem first : M.FirstImage N ((P.lift Q).restr (H.good K)) := by
  intro i j x hx hi hj
  rw [OpenPartialHomeomorph.restr_source] at hx
  exact jet (interior_subset hx.2) hi hj

theorem Agree.isometry (h : H.Agree K) (hM : M.SymbolsC3) (hN : N.SymbolsC3) :
    Attachment.IsometricNear M N a b P.mark (P.identify Q) := by
  let e := (P.lift Q).restr (H.good K)
  have hf : M.LocalImage N e := (first (H := H) (K := K)).upgrade hM hN
  refine (h.collared.toInterior P.incl.continuous).mono ?_
  intro x hx
  have hs : x ∈ (P.lift Q).source := (interior_subset hx).1
  exact ⟨e,by rw [show e = _ from rfl,OpenPartialHomeomorph.restr_source]; exact ⟨hs,hx⟩,hf,
    ((P.lift Q).open_source.eventually_mem hs).mono fun _ hy => P.lifted Q hy⟩

end Vacuum.Global.Cone.Marked.Synchronous
