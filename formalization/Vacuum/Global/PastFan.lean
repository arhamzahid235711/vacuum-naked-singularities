module

public import Vacuum.Global.RayTube

/-!
# Radial segments ending on the strict past side

Keep a transverse crossing direction fixed and shrink the anchor time.
For each late enough anchor, the compact reference segment has a tube
on which the level is decreasing. All nearby endpoints on its strict
past side are therefore joined to the anchor by segments on that side.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.CoordinateData

variable {D : CoordinateData} {F : FanMap} {z : Phase} {α : ℝ → Phase}
    {L : R4 → ℝ} {W : Set R4}

theorem Radial.level (h : D.Radial F z)
    (hL : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ L (F (t,z)).1 ∧
      fderiv ℝ L (F (t,z)).1 (F (t,z)).2 < 0) :
    ∀ t ∈ Icc (0:ℝ) 1, L (F (1,z)).1 ≤ L (F (t,z)).1 := by
  let u (t : ℝ) := L (F (t,z)).1
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt u (fderiv ℝ L (F (t,z)).1 (F (t,z)).2) t := by
    have hv : HasDerivAt (fun s => (F (s,z)).1) (F (t,z)).2 t :=
      (ContinuousLinearMap.fst ℝ R4 R4).hasFDerivAt.comp_hasDerivAt _
        (h.deriv t (Icc_subset_Ioo (by norm_num) (by norm_num) ht))
    exact (hL t ht).1.hasFDerivAt.comp_hasDerivAt (f := fun s => (F (s,z)).1) _ hv
  have hm : AntitoneOn u (Icc (0:ℝ) 1) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Icc _ _) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => (hL t (interior_subset ht)).2.le)
  exact fun t ht => hm ht (right_mem_Icc.mpr zero_le_one) ht.2

theorem Radial.past_tube (h : D.Radial F z) {a : ℝ}
    (hL : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 3 L (F (t,z)).1 ∧
      fderiv ℝ L (F (t,z)).1 (F (t,z)).2 < 0 ∧
      ∀ᶠ x in 𝓝 (F (t,z)).1, a < L x → x ∈ W) :
    ∀ᶠ y in 𝓝 z, D.Radial F y → a < L (F (1,y)).1 →
      ∀ t ∈ Icc (0:ℝ) 1, (F (t,y)).1 ∈ W := by
  let P (w : Phase) := (DifferentiableAt ℝ L w.1 ∧ fderiv ℝ L w.1 w.2 < 0) ∧
    (a < L w.1 → w.1 ∈ W)
  have hP (t) (ht : t ∈ Icc (0:ℝ) 1) : ∀ᶠ w in 𝓝 (F (t,z)), P w := by
    obtain ⟨hr,hn,hw⟩ := hL t ht
    have hc : ContinuousAt (fun w : Phase => fderiv ℝ L w.1 w.2) (F (t,z)) :=
      ((hr.continuousAt_fderiv (by norm_num)).comp continuousAt_fst).clm_apply continuousAt_snd
    have hf := (continuousAt_fst (p := F (t,z))).tendsto
    filter_upwards [hc.tendsto.eventually (eventually_lt_nhds hn),hf.eventually hw,
      hf.eventually (hr.eventually (by norm_num))] with w hneg hside hreg
    exact ⟨⟨hreg.differentiableAt (by norm_num),hneg⟩,hside⟩
  filter_upwards [h.tube hP] with y hy hR he t ht
  exact (hy t ht).2 (he.trans_le (hR.level (fun u hu => (hy u hu).1) t ht))

namespace Fan

structure Past (G : D.Fan (α 0).1) (L : R4 → ℝ) (W : Set R4) (s : ℝ) : Prop where
  anchored : G.log ((α (-s)).1,(α 0).1) = (approach α s).2
  smooth : ContDiffAt ℝ 3 G.log ((α (-s)).1,(α 0).1)
  near : ∀ᶠ x in 𝓝 (α 0).1,
    let y : Phase := ((α (-s)).1,G.log ((α (-s)).1,x))
    D.Radial G.flow y ∧ G.exp y = x ∧
      (L (α 0).1 < L x → ∀ t ∈ Icc (0:ℝ) 1, (G.flow (t,y)).1 ∈ W)

theorem past (G : D.Fan (α 0).1) (hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt α (D.spray (α t)) t)
    (hr : ContDiffAt ℝ 3 L (α 0).1)
    (hn : fderiv ℝ L (α 0).1 (α 0).2 < 0)
    (hw : ∀ᶠ x in 𝓝 (α 0).1, L (α 0).1 < L x → x ∈ W) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Past (α := α) G L W s := by
  have hc := hd.self_of_nhds.continuousAt
  have hq : ContinuousAt (fun t => fderiv ℝ L (α t).1 (α t).2) 0 :=
    ((hr.continuousAt_fderiv (by norm_num)).comp (f := fun t => (α t).1) hc.fst).clm_apply hc.snd
  have hneg := hq.tendsto.eventually (eventually_lt_nhds hn)
  have hgood := unit_shrink ((hc.fst.tendsto.eventually (hr.eventually (by norm_num))).and
    (hneg.and (hc.fst.tendsto.eventually hw.eventually_nhds)))
  have ht : Tendsto (fun s => ((α (-s)).1,(α 0).1)) (𝓝 0) (𝓝 ((α 0).1,(α 0).1)) := by
    have hv : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
    exact (hc.fst.tendsto.comp hv).prodMk_nhds tendsto_const_nhds
  have hh := (G.track hd).and (hgood.and (ht.eventually
    ((G.log_regular.eventually (by norm_num)).and G.near_arc.eventually_nhds)))
  filter_upwards [eventually_mem_nhdsWithin,hh.filter_mono nhdsWithin_le_nhds] with s hs hp
  obtain ⟨⟨hα,hlog,hscale⟩,hL,hreg,harc⟩ := hp
  have hside := hα.past_tube (L := L) (W := W) (a := L (α 0).1) (by
    intro t ht'
    rw [hscale t ht',scaleV_apply]
    obtain ⟨h₁,h₂,h₃⟩ := hL t ht'
    refine ⟨h₁,?_,h₃⟩
    rw [map_smul,smul_eq_mul]
    exact mul_neg_of_pos_of_neg hs h₂)
  refine ⟨hlog,hreg,?_⟩
  let b := (α (-s)).1
  have hx : Tendsto (fun x => (b,x)) (𝓝 (α 0).1) (𝓝 (b,(α 0).1)) :=
    continuousAt_const.prodMk continuousAt_id
  have hy : Tendsto (fun x => (b,G.log (b,x))) (𝓝 (α 0).1) (𝓝 (approach α s)) := by
    have h₀ : (b,G.log (b,(α 0).1)) = approach α s := Prod.ext rfl hlog
    have hu : Tendsto (fun x => (b,G.log (b,x))) (𝓝 (α 0).1) (𝓝 (b,G.log (b,(α 0).1))) :=
      tendsto_const_nhds.prodMk_nhds (hreg.continuousAt.tendsto.comp hx)
    rwa [h₀] at hu
  filter_upwards [hx.eventually harc,hy.eventually hside] with x hx' hw'
  have he : (G.flow (1,b,G.log (b,x))).1 = x := hx'.2
  exact ⟨hx'.1,he,fun hl => hw' hx'.1 (by rw [he]; exact hl)⟩

end Fan
end Vacuum.Global.CoordinateData
