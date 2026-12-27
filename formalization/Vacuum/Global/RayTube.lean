module

public import Vacuum.Global.RayTransfer

/-!
# Uniform tubes of nearby radial segments

A short final portion of a reference trajectory can always be written
as a unit-time radial segment. An arbitrary open phase condition along
that segment persists for all nearby initial phases.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

theorem unit_tube {E : Type*} [TopologicalSpace E] {x : E} {P : ℝ × E → Prop}
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ᶠ q in 𝓝 (t,x), P q) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0:ℝ) 1, P (t,y) := by
  let U := interior {q | P q}
  have hs : Icc (0:ℝ) 1 ×ˢ {x} ⊆ U := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    change y = x at hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr (h t ht)
  obtain ⟨A,B,_,hB,ha,hb,hs'⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    isOpen_interior hs
  filter_upwards [hB.mem_nhds (hb (mem_singleton _))] with y hy t ht
  exact interior_subset (hs' (show (t,y) ∈ A ×ˢ B from ⟨ha ht,hy⟩))

theorem unit_shrink {P : ℝ → Prop} (h : ∀ᶠ s in 𝓝 (0:ℝ), P s) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, P (-s + s*t) := by
  apply unit_tube (P := fun q => P (-q.2 + q.2*q.1))
  intro t _
  have hc : Continuous (fun q : ℝ × ℝ => -q.2 + q.2*q.1) := by fun_prop
  have ht : Tendsto (fun q : ℝ × ℝ => -q.2 + q.2*q.1) (𝓝 (t,0)) (𝓝 0) := by
    simpa using hc.tendsto (t,0)
  exact ht.eventually h

namespace CoordinateData
variable {D : CoordinateData} {F : FanMap} {z : Phase} {α : ℝ → Phase}

theorem Radial.tube (h : D.Radial F z) {P : Phase → Prop}
    (hp : ∀ t ∈ Icc (0:ℝ) 1, ∀ᶠ w in 𝓝 (F (t,z)), P w) :
    ∀ᶠ y in 𝓝 z, ∀ t ∈ Icc (0:ℝ) 1, P (F (t,y)) := by
  apply unit_tube (P := fun q => P (F q))
  intro t ht
  exact (h.regular t (Icc_subset_Ioo (by norm_num) (by norm_num) ht)).continuousAt.tendsto.eventually
    (hp t ht)

def approach (α : ℝ → Phase) (s : ℝ) := scaleV s (α (-s))

theorem approach_limit (h : ContinuousAt α 0) : Tendsto (approach α) (𝓝 0) (𝓝 ((α 0).1,(0:R4))) := by
  have hc : ContinuousAt (fun s => α (-s)) 0 :=
    (show ContinuousAt α (-(0:ℝ)) from by simpa only [neg_zero] using h).comp continuousAt_id.neg
  have hc' : ContinuousAt (approach α) 0 := hc.fst.prodMk (continuousAt_id.smul hc.snd)
  simpa only [approach,scaleV_apply,neg_zero,zero_smul] using hc'.tendsto

theorem Fan.track (G : D.Fan (α 0).1) (h : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt α (D.spray (α t)) t) :
    ∀ᶠ s in 𝓝 (0:ℝ), D.Radial G.flow (approach α s) ∧
      G.log ((α (-s)).1,(α 0).1) = (approach α s).2 ∧
      ∀ t ∈ Icc (0:ℝ) 1, G.flow (t,approach α s) = scaleV s (α (-s+s*t)) := by
  have ht := approach_limit h.self_of_nhds.continuousAt
  filter_upwards [ht.eventually G.near,ht.eventually G.log_exp,unit_shrink h] with s hs hlog hd
  let β (t : ℝ) := scaleV s (α (-s+s*t))
  have hβ : β 0 = approach α s := by simp only [β,approach,mul_zero,add_zero]
  have he (t) (hu : t ∈ Icc (0:ℝ) 1) : G.flow (t,approach α s) = β t :=
    hs.unique isPreconnected_Icc (Icc_subset_Ioo (by norm_num) (by norm_num))
      (by simp) hβ (fun u hu => scale_segment (hd u hu)) hu
  refine ⟨hs,?_,he⟩
  have h₁ : G.exp (approach α s) = (α 0).1 := by
    rw [exp,he 1 (by simp)]
    simp [β]
  rw [h₁] at hlog
  exact hlog

theorem Fan.chart_tube {p : R4} (G : D.Fan p) {S : Set R4} (hs : S ∈ 𝓝 p) :
    ∀ᶠ z in 𝓝 (p,(0:R4)), ∀ t ∈ Icc (0:ℝ) 1, (G.flow (t,z)).1 ∈ S := by
  apply G.near.self_of_nhds.tube (P := fun z => z.1 ∈ S)
  intro t ht
  rw [G.near.self_of_nhds.rest (Icc_subset_Ioo (by norm_num) (by norm_num) ht)]
  exact continuousAt_fst.preimage_mem_nhds hs

end CoordinateData
end Vacuum.Global
