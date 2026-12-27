module

public import Vacuum.Global.LocalMap

/-!
# A past timelike step for a pair of distinct preimages

Choose a single chart line at the common image. Both local inverses
remain defined on a sufficiently short segment, preserve future causal
velocities and lead to a new pair of distinct preimages.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Vacuum.Global.Ambient

variable {X I Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {M : Ambient X I} {N : Ambient Y J}

theorem short_inside (N : Ambient Y J) {y : Y} {U : Set Y} (hU : U ∈ 𝓝 y) :
    ∃ σ : ℝ → Y, N.Straight σ ∧ σ 0 = y ∧ σ (-1) ≠ y ∧
      ∀ t ∈ Icc (-1:ℝ) 0, σ t ∈ U := by
  obtain ⟨j,hj⟩ := N.cover y
  let e := N.base j
  let p := e y
  let D := N.data j
  let u := D.T p
  have hp : p ∈ e.target := e.map_source hj
  have hD : D.RegularAt p := (N.regular _ _ hp).toRegularAt
  have hu : D.timelike p u := ⟨hD.orient,hD.orient⟩
  have hne : u ≠ 0 := by
    intro hz
    have hn := hu.1
    rw [hz,map_zero] at hn
    exact lt_irrefl 0 hn
  have hnear : ∀ᶠ z in 𝓝 p, z ∈ e.target ∧ D.timelike z u ∧ e.symm z ∈ U := by
    have hU' : U ∈ 𝓝 (e.symm p) := by unfold p; rwa [e.left_inv hj]
    exact (e.open_target.eventually_mem hp).and
      ((CoordinateData.timelike_near hD hu).and ((e.symm.continuousAt hp).preimage_mem_nhds hU'))
  obtain ⟨R,hR,hb⟩ := eventually_nhds_iff_ball.mp hnear
  let c := R / (‖u‖ + 1)
  have hc : 0 < c := by unfold c; positivity
  let d := c • u
  have hd : ‖d‖ < R := by
    rw [show d = c • u from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    unfold c
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  have hseg (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 0) : p + t • d ∈ ball p R := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (abs_le.mpr ⟨ht.1,ht.2.trans zero_le_one⟩)) hd
  refine ⟨fun t => e.symm (p + t • d), ⟨j,p,d,rfl,fun t ht =>
    ⟨(hb _ (hseg _ ht)).1,CoordinateData.timelike_smul (hb _ (hseg _ ht)).2.1 hc⟩⟩,
    ?_,?_,fun _ ht => (hb _ (hseg _ ht)).2.2⟩
  · simp [p,e.left_inv hj]
  intro he
  have ht := (hb _ (hseg (-1) ⟨le_rfl,by norm_num⟩)).1
  have heq : p + (-1:ℝ) • d = p := (e.right_inv ht).symm.trans (congrArg e he)
  have hz : d = 0 := by simpa using heq
  exact smul_ne_zero hc.ne' hne hz

namespace LocalMapOn
variable {f : X → Y} {x z : X} {V : Set X}
    (H : M.LocalMapOn N f V)
include H

/-- A local inverse defined with all required properties in a
neighborhood of the image. -/
theorem inverse_near (hx : x ∈ V) {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ e : OpenPartialHomeomorph Y X, N.LocalImage M e ∧ e (f x) = x ∧
      ∀ᶠ p in 𝓝 (f x), p ∈ e.source ∧ e p ∈ U ∧ f (e p) = p := by
  obtain ⟨e,he,hm,h⟩ := H x hx
  rw [h.self_of_nhds]
  refine ⟨e.symm,hm.symm,e.left_inv he,?_⟩
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv he] using (e.symm.continuousAt (e.map_source he)).tendsto
  filter_upwards [e.open_target.mem_nhds (e.map_source he),ht hU,ht.eventually h] with p hp hu hh
  exact ⟨hp,hu,hh.trans (e.right_inv hp)⟩

theorem earlier_pair [T2Space X] (hx : x ∈ V) (hz : z ∈ V) (hne : x ≠ z)
    (he : f x = f z) :
    ∃ x' z', M.Link x' x ∧ M.Link z' z ∧ x' ≠ x ∧ x' ≠ z' ∧ f x' = f z' := by
  obtain ⟨U,W,hu,hw,hxu,hzw,huw⟩ := t2_separation hne
  obtain ⟨e,hem,he₀,he'⟩ := H.inverse_near hx (hu.mem_nhds hxu)
  obtain ⟨g,hgm,hg₀,hg'⟩ := H.inverse_near hz (hw.mem_nhds hzw)
  rw [← he] at hg₀ hg'
  obtain ⟨σ,hs,hσ,hneq,hh⟩ := N.short_inside (he'.and hg')
  have ht : (-1:ℝ) ∈ Icc (-1:ℝ) 0 := ⟨le_rfl,by norm_num⟩
  have h₁ : M.Link (e (σ (-1))) (e (σ 0)) :=
    .segment (γ := e ∘ σ) ht.2 fun r hr =>
      hem.causal (hs.endpoint hr).causal (hh r hr).1.1
  have h₂ : M.Link (g (σ (-1))) (g (σ 0)) :=
    .segment (γ := g ∘ σ) ht.2 fun r hr =>
      hgm.causal (hs.endpoint hr).causal (hh r hr).2.1
  rw [hσ,he₀] at h₁
  rw [hσ,hg₀] at h₂
  obtain ⟨⟨_,ha,hfa⟩,_,hb,hfb⟩ := hh _ ht
  exact ⟨_,_,h₁,h₂,fun h => hneq (hfa.symm.trans (congrArg f h)),
    fun h => disjoint_left.mp huw ha (h.symm ▸ hb),hfa.trans hfb.symm⟩

end LocalMapOn
end Vacuum.Global.Ambient
