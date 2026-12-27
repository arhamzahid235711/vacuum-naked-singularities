module

public import Vacuum.Global.GlobalInjection
public import Vacuum.Global.CausalDiamonds

/-!
# Local past and future points with open chronologically related boxes

Compactness of a segment supplies uniform stability as the endpoints
move. This needs no global time function or geodesic convexity.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Vacuum.Global.Ambient

variable {X I : Type*} [TopologicalSpace X] (M : Ambient X I)

/-- An oriented chart segment between the specified two events. -/
def Before (x y : X) : Prop :=
  ∃ i, x ∈ (M.base i).source ∧ y ∈ (M.base i).source ∧
    ∀ t ∈ Icc (-1:ℝ) 0,
      let v := M.base i y - M.base i x
      let z := M.base i y + t • v
      z ∈ (M.base i).target ∧ (M.data i).timelike z v

variable {M} {x y : X}

theorem Before.link (h : M.Before x y) : M.Link x y := by
  obtain ⟨i,hi,hj,ht⟩ := h
  let e := M.base i
  let σ (t : ℝ) := e.symm (e y + t • (e y - e x))
  have hs : M.Straight σ := ⟨i,e y,e y - e x,rfl,ht⟩
  have h₁ : σ (-1) = x := by
    unfold σ
    rw [neg_one_smul,← sub_eq_add_neg,sub_sub_cancel,e.left_inv hi]
  have h₂ : σ 0 = y := by simp [σ,e.left_inv hj]
  have hlink := hs.link (t := 0) (s := -1) le_rfl (by norm_num) le_rfl
  rwa [h₁,h₂] at hlink

theorem Before.open_pair (h : M.Before x y) :
    ∀ᶠ p in 𝓝 (x,y), M.Before p.1 p.2 := by
  obtain ⟨i,hi,hj,ht⟩ := h
  let e := M.base i
  let D := M.data i
  let v (p : (R4 × R4) × ℝ) := p.1.2 - p.1.1
  let z (p : (R4 × R4) × ℝ) := p.1.2 + p.2 • v p
  let U := {p | z p ∈ e.target ∧ D.timelike (z p) (v p)}
  have hu : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨hp,hm⟩
    have hg : D.RegularAt (z p) := (M.regular i _ hp).toRegularAt
    have hv : Continuous v := (continuous_snd.comp continuous_fst).sub
      (continuous_fst.comp continuous_fst)
    have hz : Continuous z := (continuous_snd.comp continuous_fst).add (continuous_snd.smul hv)
    have hc := hg.metric.comp (f := z) hz.continuousAt
    have hv' := hv.continuousAt (x := p)
    have hd := ((hc.clm_apply hv').clm_apply hv').tendsto
    have ho := ((hc.clm_apply (hg.time.comp (f := z) hz.continuousAt)).clm_apply hv').tendsto
    exact inter_mem (hz.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hp))
      (inter_mem (hd.eventually (eventually_lt_nhds hm.1))
        (ho.eventually (eventually_lt_nhds hm.2)))
  have hs : {(e x,e y)} ×ˢ Icc (-1:ℝ) 0 ⊆ U := by
    rintro ⟨a,t⟩ ⟨ha,htr⟩
    change a = (e x,e y) at ha
    subst a
    exact ht _ htr
  obtain ⟨V,W,ho,_,hv,hw,huv⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hu hs
  have hc : ContinuousAt (fun p : X × X => (e p.1,e p.2)) (x,y) :=
    ((e.continuousAt hi).comp (f := Prod.fst) continuousAt_fst).prodMk
      ((e.continuousAt hj).comp (f := Prod.snd) continuousAt_snd)
  filter_upwards [prod_mem_nhds (e.open_source.mem_nhds hi) (e.open_source.mem_nhds hj),
    hc.preimage_mem_nhds (ho.mem_nhds (hv (mem_singleton _)))] with q hq hV
  refine ⟨i,hq.1,hq.2,?_⟩
  intro t ht'
  exact huv (show ((e q.1,e q.2),t) ∈ V ×ˢ W from ⟨hV,hw ht'⟩)

/-- In every neighborhood, choose a strict predecessor and a strict
successor such that nearby events lie between them. -/
theorem box (M : Ambient X I) (x : X) {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ a ∈ U, ∃ b ∈ U, M.Before a x ∧ M.Before x b := by
  obtain ⟨i,hi⟩ := M.cover x
  let e := M.base i
  let D := M.data i
  let p := e x
  let u := D.T p
  have hp : p ∈ e.target := e.map_source hi
  have hD : D.RegularAt p := (M.regular i _ hp).toRegularAt
  have hu : D.timelike p u := ⟨hD.orient,hD.orient⟩
  have hU' : U ∈ 𝓝 (e.symm p) := by unfold p; rwa [e.left_inv hi]
  have hnear : ∀ᶠ z in 𝓝 p, z ∈ e.target ∧ D.timelike z u ∧ e.symm z ∈ U :=
    (e.open_target.eventually_mem hp).and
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
  have ha : p - d ∈ ball p R := by simpa [mem_ball,dist_eq_norm] using hd
  have hb' : p + d ∈ ball p R := by simpa [mem_ball,dist_eq_norm] using hd
  refine ⟨e.symm (p-d),(hb _ ha).2.2,e.symm (p+d),(hb _ hb').2.2,?_,?_⟩
  · refine ⟨i,e.map_target (hb _ ha).1,hi,?_⟩
    intro t ht
    change p + t • (p-e (e.symm (p-d))) ∈ e.target ∧
      D.timelike (p + t • (p-e (e.symm (p-d)))) (p-e (e.symm (p-d)))
    rw [e.right_inv (hb _ ha).1,sub_sub_cancel]
    have hseg : p + t • d ∈ ball p R := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
        (abs_le.mpr ⟨ht.1,ht.2.trans zero_le_one⟩)) hd
    exact ⟨(hb _ hseg).1,CoordinateData.timelike_smul (hb _ hseg).2.1 hc⟩
  refine ⟨i,hi,e.map_target (hb _ hb').1,?_⟩
  intro t ht
  let P := e (e.symm (p+d))
  change P + t • (P-p) ∈ e.target ∧ D.timelike (P + t • (P-p)) (P-p)
  rw [show P = p+d from e.right_inv (hb _ hb').1,add_sub_cancel_left]
  have hseg : p + d + t • d ∈ ball p R := by
    rw [add_assoc,show d + t • d = (1+t) • d by rw [add_smul,one_smul],mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)) hd
  exact ⟨(hb _ hseg).1,CoordinateData.timelike_smul (hb _ hseg).2.1 hc⟩

end Vacuum.Global.Ambient
