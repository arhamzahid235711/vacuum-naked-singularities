module

public import Vacuum.Global.CrossingRay

/-!
# The image null segment crosses the terminal parameter

The source map is only local and need not be defined at the terminal
event. Its image is an affine null geodesic on the preceding interval.
Full null completeness on the smooth target continues the *same*
affinely parametrized image through the unknown event.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

variable {X I Y J P : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]

namespace Ambient.LocalMapOn

variable {M : Ambient X I} {N : Ambient Y J} {V : Set X} {f : X → Y}
    {γ : ℝ → X} {S : Set ℝ} {i : I} {j : J} {t : ℝ}
    (H : M.LocalMapOn N f V)
include H

theorem velocity (h : M.OpenGeodesic S γ) (ht : t ∈ S) (hv : γ t ∈ V)
    (hi : γ t ∈ (M.base i).source) (hj : f (γ t) ∈ (N.base j).source) :
    HasDerivAt (N.base j ∘ f ∘ γ)
      (fderiv ℝ (N.base j ∘ f ∘ (M.base i).symm) (M.base i (γ t))
        (deriv (M.base i ∘ γ) t)) t := by
  have hjet := H.jets hv hi hj
  apply (hjet.deriv.comp_hasDerivAt t (h.diff i _ ht hi).hasDerivAt).congr_of_eventuallyEq
  filter_upwards [(h.cont t ht).preimage_mem_nhds
    ((M.base i).open_source.mem_nhds hi)] with s hs
  change γ s ∈ (M.base i).source at hs
  simp only [Function.comp_apply,(M.base i).left_inv hs]

theorem open_geodesic (h : M.OpenGeodesic S γ) (ho : IsOpen S)
    (hv : MapsTo γ S V) : N.OpenGeodesic S (f ∘ γ) := by
  have hc (s : ℝ) (hs : s ∈ S) : ContinuousAt (f ∘ γ) s :=
    (H.continuousAt (hv hs)).comp (h.cont _ hs)
  refine ⟨hc,?_,?_⟩
  · intro j t ht hj
    obtain ⟨i,hi⟩ := M.cover (γ t)
    exact (H.velocity h ht (hv ht) hi hj).differentiableAt
  intro j t ht hj
  obtain ⟨i,hi⟩ := M.cover (γ t)
  let Φ := N.base j ∘ f ∘ (M.base i).symm
  let z := M.base i ∘ γ
  let v := deriv z
  have hjet : IsometryJet (M.data i) (N.data j) Φ (z t) := H.jets (hv ht) hi hj
  have he : N.base j ((f ∘ γ) t) = Φ (z t) := by
    simp only [Φ,z,Function.comp_apply,(M.base i).left_inv hi]
  rw [he,(H.velocity h ht (hv ht) hi hj).deriv]
  have hvel := (hjet.phase (z := z) (v := v) (h.diff _ _ ht hi).hasDerivAt
    (h.vel _ _ ht hi)).2
  apply hvel.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds ht,
    (h.cont t ht).preimage_mem_nhds ((M.base i).open_source.mem_nhds hi),
    (hc t ht).preimage_mem_nhds ((N.base j).open_source.mem_nhds hj)] with s hs hsi hsj
  exact (H.velocity h hs (hv hs) hsi hsj).deriv

theorem null (h : M.OpenGeodesic S γ) (ht : t ∈ S) (hv : γ t ∈ V)
    (hn : M.NullAt γ t) : N.NullAt (f ∘ γ) t := by
  obtain ⟨i,hi,hnull⟩ := hn
  obtain ⟨j,hj⟩ := N.cover (f (γ t))
  refine ⟨j,hj,?_⟩
  rw [(H.velocity h ht hv hi hj).deriv]
  have hpush := (H.jets hv hi hj).null_push hnull
  simpa only [Function.comp_apply,(M.base i).left_inv hi] using hpush

end Ambient.LocalMapOn

namespace PhysicalAtlas
variable {A : PhysicalAtlas Y P J}

theorem null_of_ambient {F : ℝ → Y} {S : Set ℝ} {t : ℝ}
    (h : A.ambient.OpenGeodesic S F) (ht : t ∈ S) (hn : A.ambient.NullAt F t) :
    A.Null (A.state F t) := by
  obtain ⟨i,hi,hnull⟩ := hn
  refine ⟨i,state_source hi,?_⟩
  rw [A.state_fst,state_phase h ht hi]
  exact hnull

theorem NC.terminal [T2Space P] (hNC : A.NC)
    {F : ℝ → Y} {u s : ℝ} (hs : s ∈ Ioo u (0:ℝ))
    (h : A.ambient.OpenGeodesic (Ioo u 0) F) (hn : A.ambient.NullAt F s) :
    ∃ ψ, A.ambient.OpenGeodesic (Ioi s) ψ ∧ EqOn ψ F (Ioo s 0) := by
  obtain ⟨α,hα,hgeo⟩ := hNC _ (null_of_ambient h hs hn)
  let k (t : ℝ) := α (t-s)
  have hk : A.Geodesic (Ici s) k :=
    hgeo.translate (a := s) (fun _ h => sub_nonneg.mpr h)
  have h₀ : k s = A.state F s := by simpa [k] using hα
  have he := (hk.restrict Ico_subset_Ici_self).unique_on
    ((geodesic_state h).restrict (Ico_subset_Ioo_left hs.1)) isPreconnected_Ico
      (left_mem_Ico.mpr hs.2) h₀
  refine ⟨A.π ∘ k,(hk.restrict Ioi_subset_Ici_self).project isOpen_Ioi,?_⟩
  intro t ht
  exact (congrArg A.π (he (Ioo_subset_Ico_self ht))).trans (A.state_fst F t)

theorem NC.crossing [T2Space P] (hNC : A.NC) {M : Ambient X I}
    {V : Set X} {f : X → Y} {r : X} {L : X → ℝ}
    (hM : M.SymbolsC1) (h : M.Support V r L) (H : M.LocalMapOn A.ambient f V) :
    ∃ γ u v ψ s, M.Crossing r L γ u v ∧ MapsTo γ (Ioo u 0) V ∧
      s ∈ Ioo u (0:ℝ) ∧ A.ambient.OpenGeodesic (Ioi s) ψ ∧ EqOn ψ (f ∘ γ) (Ioo s 0) := by
  obtain ⟨γ,u,v,hγ,hv⟩ := h.crossing hM
  obtain ⟨s,hs⟩ := nonempty_Ioo.mpr hγ.left
  have hg := hγ.geodesic.mono (Ioo_subset_Ioo (le_refl u) hγ.right.le)
  have himage := H.open_geodesic hg isOpen_Ioo hv
  have hn := H.null hg hs (hv hs) (hγ.null s ⟨hs.1,hs.2.trans hγ.right⟩)
  obtain ⟨ψ,hψ,he⟩ := hNC.terminal hs himage hn
  exact ⟨γ,u,v,ψ,s,hγ,hv,hs,hψ,he⟩

end PhysicalAtlas
end Vacuum.Global
