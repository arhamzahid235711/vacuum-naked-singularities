module

public import Vacuum.Global.BoundaryJet

/-!
# The two-jets along the whole support disk

A single strict transverse direction works in a neighborhood. This
makes the strict-side isometry jets frequent at each event of the
disk. The resulting metric and connection agreement on the disk uses
no values of the original comparison map at missing events.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

theorem frequent_strict {L : R4 → ℝ} {x w : R4}
    (h : DifferentiableAt ℝ L x) (hw : fderiv ℝ L x w < 0) :
    ∃ᶠ y in 𝓝 x, L x < L y := by
  let a (s : ℝ) := x + s • w
  have ha : HasDerivAt a w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x
  have he : a 0 = x := by simp [a]
  have hd : HasFDerivAt L (fderiv ℝ L x) (a 0) := by rw [he]; exact h.hasFDerivAt
  have hlt := strict_past_side (hd.comp_hasDerivAt 0 ha) hw
  have ht : Tendsto a (𝓝[<] 0) (𝓝 x) := by
    simpa only [he] using ha.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0))
  intro hn
  obtain ⟨s,hh,hh'⟩ := (hlt.and (ht.eventually hn)).exists
  exact hh' (by simpa only [Function.comp_apply,he] using hh)

namespace Ambient.PastBridge
variable {X Y I J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {M : Ambient X I} {N : Ambient Y J} {i : I} {j : J} {r : X}
  {L : X → ℝ} {V : Set X} {f : X → Y} {H : R4 → R4}
  (h : M.PastBridge i N j V f r L H)
include h

theorem past_jets (hf : M.LocalMapOn N f V) :
    ∀ᶠ x in 𝓝 (M.base i r), L r < (L ∘ (M.base i).symm) x →
      IsometryJet (M.data i) (N.data j) H x := by
  let e := M.base i
  let ℓ := L ∘ e.symm
  filter_upwards [h.equal.eventually_nhds,h.level.eventually (by norm_num)] with x he hL hx
  obtain ⟨⟨hx',hv⟩,hy,_⟩ := he.self_of_nhds hx
  have hjet := hf.jets hv (e.map_target hx') hy
  rw [e.right_inv hx'] at hjet
  apply hjet.of_germ
  have hlt : ∀ᶠ y in 𝓝 x, L r < ℓ y := hL.continuousAt.tendsto.eventually
    (eventually_gt_nhds hx)
  filter_upwards [he,hlt] with y h h'
  exact (h h').2.2.symm

theorem negative_near :
    ∀ᶠ x in 𝓝 (M.base i r), ∃ w, (M.data i).timelike x w ∧
      fderiv ℝ (L ∘ (M.base i).symm) x w < 0 := by
  obtain ⟨w,hw,he⟩ := h.normal
  have hd := (h.level.continuousAt_fderiv (by norm_num)).clm_apply (continuousAt_const (y := w))
  have hp := M.regular i _ ((M.base i).map_source h.src)
  have h₁ := (hp.metric.clm_apply (continuousAt_const (y := w))).clm_apply (continuousAt_const (y := w))
  have h₂ := (hp.metric.clm_apply hp.time).clm_apply (continuousAt_const (y := w))
  have ht := (h₁.tendsto.eventually (eventually_lt_nhds hw.1)).and
    (h₂.tendsto.eventually (eventually_lt_nhds hw.2))
  have hl := hd.tendsto.eventually (eventually_lt_nhds ((he w).trans_lt hw.1))
  filter_upwards [ht,hl] with x hx hx'
  exact ⟨w,hx,hx'⟩

theorem disk (hf : M.LocalMapOn N f V) :
    ∀ᶠ x in 𝓝 (M.base i r), (L ∘ (M.base i).symm) x = L r →
      BoundaryJet (M.data i) (N.data j) H x := by
  have hu := (M.base i).open_target.mem_nhds ((M.base i).map_source h.src)
  have hv := h.smooth.continuousAt.preimage_mem_nhds ((N.base j).open_target.mem_nhds h.tgt)
  filter_upwards [hu,hv,(h.past_jets hf).eventually_nhds,h.smooth.eventually (by norm_num),
    h.level.eventually (by norm_num),h.negative_near] with x hx hy he hh hL hw hx'
  obtain ⟨w,_,hw⟩ := hw
  apply BoundaryJet.of_frequently (M.regular _ _ hx) (N.regular _ _ hy) (hh.of_le (by norm_num))
  have hfreq := frequent_strict (hL.differentiableAt (by norm_num)) hw
  exact (hfreq.and_eventually he).mono fun y h => h.2 (hx' ▸ h.1)

theorem center (hf : M.LocalMapOn N f V) :
    BoundaryJet (M.data i) (N.data j) H (M.base i r) :=
  (h.disk hf).self_of_nhds (congrArg L ((M.base i).left_inv h.src))

theorem local_diffeomorphism (hf : M.LocalMapOn N f V) :
    ∃ e : OpenPartialHomeomorph R4 R4, M.base i r ∈ e.source ∧
      (e : R4 → R4) = H ∧ ContDiffAt ℝ 3 e.symm (H (M.base i r)) := by
  obtain ⟨J,hJ⟩ := (h.center hf).invertible
  have hd : HasFDerivAt H J.toContinuousLinearMap (M.base i r) := by
    rw [hJ]
    exact (h.smooth.differentiableAt (by norm_num)).hasFDerivAt
  refine ⟨h.smooth.toOpenPartialHomeomorph H hd (by norm_num),?_,rfl,?_⟩
  · exact h.smooth.mem_toOpenPartialHomeomorph_source hd (by norm_num)
  · exact h.smooth.to_localInverse hd (by norm_num)

end Ambient.PastBridge
end Vacuum.Global
