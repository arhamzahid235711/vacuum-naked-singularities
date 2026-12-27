module

public import Vacuum.Global.AmbientVacuum

/-!
# Vacuum restart at the actual missing event

The original comparison map is defined on a past set. Null completeness
gives the continuation representative at its support point, and the
vacuum restart makes it an isometry on a full coordinate neighborhood.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global
open Geometry

theorem IsometryJet.compose {D E G : CoordinateData} {Φ Ψ : R4 → R4} {x : R4}
    (h : IsometryJet D E Φ x) (k : IsometryJet E G Ψ (Φ x)) :
    IsometryJet D G (Ψ ∘ Φ) x := by
  have ht := h.reg.continuousAt.tendsto
  refine ⟨h.src,k.tgt,k.reg.comp x h.reg,?_,?_⟩
  · filter_upwards [h.reg.eventually (by norm_num),h.metric,
      ht.eventually (k.reg.eventually (by norm_num)),ht.eventually k.metric]
      with y hf he hg hk u v
    rw [fderiv_comp _ (hg.differentiableAt (by norm_num)) (hf.differentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,he,hk]
    rfl
  have hf : D.timelike x (D.T x) := ⟨h.src.orient,h.src.orient⟩
  rw [fderiv_comp _ k.deriv.differentiableAt h.deriv.differentiableAt]
  exact (k.timelike_push (h.timelike_push hf)).2

namespace Ambient
variable {X Y I J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {M : Ambient X I} {N : Ambient Y J} {i : I} {j : J}
  {r : X} {L : X → ℝ} {V : Set X} {f : X → Y} {H : Vec → Vec}

theorem PastBridge.restart (h : M.PastBridge i N j V f r L H)
    (hM : M.SymbolsC3) (hN : N.SymbolsC3)
    (hm : hM.one.vacuum) (hn : hN.one.vacuum)
    (hf : M.LocalMapOn N f V) :
    ∃ Φ : Vec → Vec, M.PastBridge i N j V f r L Φ ∧
      ∀ᶠ x in 𝓝 (M.base i r), IsometryJet (M.data i) (N.data j) Φ x := by
  let e := M.base i
  let g := N.base j
  let p := e r
  let ℓ := L ∘ e.symm
  have hp : p ∈ e.target := e.map_source h.src
  have hq : H p ∈ g.target := h.tgt
  obtain ⟨w,hw,hd⟩ := h.normal
  have he : ℓ p = L r := congrArg L (e.left_inv h.src)
  have hh : ∀ᶠ x in 𝓝 p, ℓ p < ℓ x →
      IsometryJet (orientedData (hM.one.chart i) (M.data i).T)
        (orientedData (hN.one.chart j) (N.data j).T) H x := by
    filter_upwards [h.past_jets hf,e.open_target.mem_nhds hp,
      h.smooth.continuousAt.preimage_mem_nhds (g.open_target.mem_nhds hq)] with x hx hu hv hl
    exact (hM.one.charts hN.one hu hv).mp (hx (he.symm.trans_lt hl))
  obtain ⟨Φ,hΦ,h₀,_,hs⟩ := Restart.spacelike (hM.one.oriented i) (hN.one.oriented j)
    (hm i) (hn j) hp hq (hM.metric hp) (hN.metric hq) h.level hw.1 hd h.smooth hh
  have hq' : Φ p ∈ g.target := hΦ.tgt
  refine ⟨Φ,⟨h.src,hq',hΦ.regular,h.level,h.normal,?_⟩,?_⟩
  · filter_upwards [h.equal,hs] with x hx hy hl
    exact ⟨(hx hl).1,(hx hl).2.1,(hx hl).2.2.trans (hy (he.trans_lt hl)).symm⟩
  filter_upwards [hΦ.jets,e.open_target.mem_nhds hp,
    hΦ.regular.continuousAt.preimage_mem_nhds (g.open_target.mem_nhds hq')] with x hx hu hv
  exact (hM.one.charts hN.one hu hv).mpr hx

end Ambient
end Vacuum.Global
