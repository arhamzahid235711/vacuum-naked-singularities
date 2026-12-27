module

public import Vacuum.Global.GlobalMetricLink

/-!
# Finite timelike paths and propagation through a compact interval

Only straight timelike pieces are used in the definition. A positive
timelike velocity at one event gives a strict link to every sufficiently
close successor along a differentiable curve.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Vacuum.Global.Ambient

variable {X I : Type*} [TopologicalSpace X] {M : Ambient X I} {x y z : X}
  {γ : ℝ → X} {s t : ℝ} {i : I} {v : R4}

abbrev StrictPath (M : Ambient X I) := Relation.TransGen M.Before

theorem StrictPath.open_left (h : M.StrictPath x z) :
    ∀ᶠ y in 𝓝 x, M.StrictPath y z := by
  induction h with
  | single h => exact h.left_near.mono fun _ hu => .single hu
  | tail _ h ih => exact ih.mono fun _ hu => .tail hu h

theorem strict_open (M : Ambient X I) (z : X) : IsOpen {y | M.StrictPath y z} :=
  isOpen_iff_mem_nhds.mpr fun _ hy => StrictPath.open_left hy

theorem StrictPath.link (h : M.StrictPath x y) : M.Link x y := by
  induction h with
  | single h => exact h.link
  | tail _ h ih => exact ih.trans h.link

theorem Before.segment (h : M.Before x y) :
    ∃ σ, M.Straight σ ∧ σ 0 = y ∧ σ (-1) = x := by
  obtain ⟨i,hi,hj,ht⟩ := h
  let e := M.base i
  let σ (t : ℝ) := e.symm (e y + t • (e y - e x))
  have hs : M.Straight σ := ⟨i,e y,e y - e x,rfl,ht⟩
  refine ⟨σ,hs,by simp [σ,e.left_inv hj],?_⟩
  unfold σ
  rw [neg_one_smul,← sub_eq_add_neg,sub_sub_cancel,e.left_inv hi]

theorem strict_interval (hst : s ≤ t) (hc : ContinuousOn γ (Icc s t))
    (ht : M.StrictPath (γ t) z)
    (hstep : ∀ u ∈ Ico s t, ∀ᶠ r in 𝓝[>] u,
      M.StrictPath (γ r) z → M.StrictPath (γ u) z) :
    M.StrictPath (γ s) z := by
  let W := {x | M.StrictPath x z}
  have hk : IsCompact (Icc s t \ γ ⁻¹' W) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc
      (strict_open M z).isClosed_compl) sdiff_subset
  by_contra h
  obtain ⟨u,⟨hu,hn⟩,hm⟩ := hk.exists_isGreatest ⟨s,left_mem_Icc.mpr hst,h⟩
  have hlt : u < t := hu.2.lt_of_ne (fun e => hn (e.symm ▸ ht))
  obtain ⟨r,hr,hh⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt)).and
    (hstep u ⟨hu.1,hlt⟩)).exists
  apply hn
  apply hh
  by_contra hno
  exact hr.1.not_ge (hm ⟨⟨hu.1.trans hr.1.le,hr.2⟩,hno⟩)

theorem timelike_successor (hc : ContinuousAt γ s) (hi : γ s ∈ (M.base i).source)
    (hv : HasDerivAt (M.base i ∘ γ) v s)
    (ht : (M.data i).timelike (M.base i (γ s)) v) :
    ∀ᶠ t in 𝓝[>] s, M.Before (γ s) (γ t) := by
  let e := M.base i
  let D := M.data i
  let p := e (γ s)
  have hp : p ∈ e.target := e.map_source hi
  have hg := (M.regular i _ hp).toRegularAt
  have hnear : ∀ᶠ q in 𝓝 (p,v), D.timelike q.1 q.2 := by
    have hm := hg.metric.comp (f := Prod.fst) (continuousAt_fst (p := (p,v)))
    have hu := hg.time.comp (f := Prod.fst) (continuousAt_fst (p := (p,v)))
    exact (((hm.clm_apply continuousAt_snd).clm_apply continuousAt_snd).eventually
      (eventually_lt_nhds ht.1)).and
      (((hm.clm_apply hu).clm_apply continuousAt_snd).eventually (eventually_lt_nhds ht.2))
  obtain ⟨U,hU,V,hV,hq⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (e.open_target.mem_nhds hp))
  have hp' : p ∈ ball p δ := mem_ball_self hδ
  filter_upwards [eventually_mem_nhdsWithin,(hv.tendsto_slope.mono_left
    (nhdsGT_le_nhdsNE s)).eventually (eventually_mem_set.mpr hV),
    (hc.eventually (e.open_source.eventually_mem hi)).filter_mono nhdsWithin_le_nhds,
    ((eventually_mem_set.mpr (hv.continuousAt.preimage_mem_nhds (ball_mem_nhds p hδ))).filter_mono
      nhdsWithin_le_nhds)] with t ht' htV hi' hball
  change s < t at ht'
  refine ⟨i,hi,hi',?_⟩
  intro r hr
  let a := e (γ t)
  have ha : a + r • (a-p) ∈ ball p δ := by
    rw [show a + r • (a-p) = (1+r) • a + (-r) • p by
      rw [add_smul,one_smul,neg_smul,smul_sub]; abel]
    exact convex_ball p δ hball hp' (by linarith [hr.1]) (by linarith [hr.2]) (by ring)
  refine ⟨(hb ha).2,?_⟩
  have hk := hq (show (a+r • (a-p),slope (e ∘ γ) s t) ∈ U ×ˢ V from
    ⟨(hb ha).1,htV⟩)
  have he : (t-s) • slope (e ∘ γ) s t = a-p := sub_smul_slope _ _ _
  have hh : D.timelike (a+r • (a-p)) ((t-s) • slope (e ∘ γ) s t) :=
    CoordinateData.timelike_smul hk (sub_pos.mpr ht')
  rwa [he] at hh

end Vacuum.Global.Ambient
