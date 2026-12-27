module

public import Vacuum.Global.VerticalEntry

/-!
# Boundary value of the synchronous decomposition

Pass the actual interior clock equality to the cone along an entering
arc. No identification between frames of two spacetimes is assumed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Cone.Marked

variable {X I B E : Type*} [TopologicalSpace X] [TopologicalSpace B]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Ambient X I} {a : X → B} {p : B} {P : Marked a E}
  {S : Rim M a p}

namespace Synchronous

theorem around (K : P.Synchronous M) (hp : p ∈ P.mark) : P.chart '' K.W ∈ 𝓝 p := by
  obtain ⟨x,rfl⟩ := hp
  exact (P.chart.isOpen_image_of_subset_source K.opened K.inside).mem_nhds
    ⟨_,K.initial x,rfl⟩

theorem continuous (K : P.Synchronous M) (hp : p ∈ P.mark) : ContinuousAt K.G p := by
  obtain ⟨x,rfl⟩ := hp
  have ht := P.chart.map_source (P.cone x)
  have hc := K.regular.continuousOn.continuousAt
    (K.opened.mem_nhds (K.initial x))
  have h : ContinuousAt (K.G ∘ P.chart) (P.chart.symm (P.chart (toCone x))) := by
    rw [P.chart.left_inv (P.cone x)]
    exact hc
  refine (h.comp (P.chart.symm.continuousAt ht)).congr_of_eventuallyEq ?_
  filter_upwards [P.chart.open_target.mem_nhds ht] with y hy
  exact congrArg K.G (P.chart.right_inv hy).symm

end Synchronous

namespace Coordinates
variable (H : P.Coordinates S) (K : P.Synchronous M)

theorem interior_clock (hp : p ∈ P.mark) :
    ∀ᶠ q in 𝓝 p, ∀ x, a x = q → Clock (M.data S.i) (M.base S.i x) (K.G q)
      (fderiv ℝ H.f (M.base S.i x)) := by
  obtain ⟨U,hs,ho,hu⟩ := mem_nhds_iff.mp
    (inter_mem (K.around hp) (S.chart.and H.represents))
  filter_upwards [ho.mem_nhds hu] with q hq
  intro x hx
  have hi := ((hs hq).2.1 x hx).1
  obtain ⟨J,hj,hh⟩ := K.clock (hx.symm ▸ (hs hq).1) hi
  have ht := (M.base S.i).map_source hi
  have hm : Tendsto (a ∘ (M.base S.i).symm) (𝓝 (M.base S.i x)) (𝓝 q) := by
    simpa only [Function.comp_apply,(M.base S.i).left_inv hi,hx] using
      P.incl.continuous.continuousAt.tendsto.comp ((M.base S.i).symm.continuousAt ht).tendsto
  have he : H.f =ᶠ[𝓝 (M.base S.i x)] P.tx ∘ a ∘ (M.base S.i).symm := by
    filter_upwards [(M.base S.i).open_target.mem_nhds ht,hm (ho.mem_nhds hq)] with z hz hz'
    obtain ⟨_,h₁,h₂⟩ := hs hz'
    have he := (h₁ ((M.base S.i).symm z) rfl).2
    rw [(M.base S.i).right_inv hz] at he
    exact (congrArg H.f he).trans h₂
  rw [(hj.congr_of_eventuallyEq he).fderiv,← hx]
  exact hh

theorem metric (hp : p ∈ P.mark) (A : S.Entry) (v w : R4) :
    S.g v w = -(H.J v).1*(H.J w).1 + K.G p (H.J v).2 (H.J w).2 := by
  have ht := S.approaches A.approaches
  have hg := S.metric.comp ht
  have hc := H.regular.continuousAt_fderiv one_ne_zero
  have hj := hc.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)
  have hk := (K.continuous hp).tendsto.comp A.approaches
  have h₁ : Continuous (fun g : Bilinear4 => g v w) :=
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  have h₂ : Continuous (fun z : (R4 →L[ℝ] ℝ × E) × Form E =>
      -(z.1 v).1*(z.1 w).1 + z.2 (z.1 v).2 (z.1 w).2) := by
    have hv := continuous_fst (X := R4 →L[ℝ] ℝ × E) (Y := Form E) |>.clm_apply
      (continuous_const (y := v))
    have hw := continuous_fst (X := R4 →L[ℝ] ℝ × E) (Y := Form E) |>.clm_apply
      (continuous_const (y := w))
    exact (hv.fst.neg.mul hw.fst).add ((continuous_snd.clm_apply hv.snd).clm_apply hw.snd)
  rw [H.diff.fderiv] at hj
  apply tendsto_nhds_unique_of_frequently_eq (h₁.continuousAt.tendsto.comp hg)
    (h₂.continuousAt.tendsto.comp (hj.prodMk_nhds hk))
  exact (A.approaches.eventually (H.interior_clock K hp)).frequently.mono
    fun t h => (h _ rfl).metric v w

end Coordinates
end Vacuum.Global.Cone.Marked
