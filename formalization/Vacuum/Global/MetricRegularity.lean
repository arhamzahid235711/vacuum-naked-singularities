module

public import Vacuum.Global.SeparationGradient

/-!
# Interior C³ regularity of a differentiable metric identification

Freeze the initial endpoint at one strict predecessor. The Jacobian
there is now a constant. Thus the exponential formula is a C³
representation across the event of interest.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global
open Geometry CoordinateData Variation

namespace CoordinateData.Fan

theorem log_back {D : CoordinateData} {α : ℝ → Phase} {p : Vec} (G : D.Fan p)
    (hp : p = (α 0).1) (hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt α (D.spray (α t)) t) :
    ∀ᶠ s in 𝓝 (0:ℝ), G.log ((α (-s)).1,p) = s • (α (-s)).2 := by
  subst p
  exact (G.track hd).mono fun _ hh => hh.2.1

theorem predecessor {D : CoordinateData} {p : Vec} (G : D.Fan p) (hp : D.RegularAt p) :
    ∃ᶠ x in 𝓝 p, D.timelike x (G.aim p x) := by
  let z (s : ℝ) : Phase := (p,s • D.T p)
  have hz : Tendsto z (𝓝[>] 0) (𝓝 (p,(0:Vec))) := by
    have hc : Continuous z := continuous_const.prodMk (continuous_id.smul continuous_const)
    exact (by simpa [z] using hc.tendsto 0 : Tendsto z (𝓝 0) (𝓝 (p,(0:Vec)))).mono_left
      nhdsWithin_le_nhds
  obtain ⟨s,hs,hr⟩ := (eventually_mem_nhdsWithin.and (hz.eventually G.near)).exists
  let α (t : ℝ) := G.flow (t,z s)
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt α (D.spray (α t)) t :=
    (isOpen_Ioo.eventually_mem (by norm_num : (0:ℝ) ∈ Ioo (-2:ℝ) 2)).mono
      fun t ht => hr.deriv t ht
  have h₀ : α 0 = z s := hr.initial
  have h₁ : (α 0).1 = p := congrArg Prod.fst h₀
  have ht : D.timelike (α 0).1 (α 0).2 := by
    rw [h₀]
    exact timelike_smul (D := D) (x := p) (u := D.T p) ⟨hp.orient,hp.orient⟩ hs
  have hc := hd.self_of_nhds.continuousAt
  have hf := timelike_fields_near hc.fst hc.snd (h₁.symm ▸ hp) ht
  have hm : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero] using
      (continuous_neg.continuousAt (x := (0:ℝ))).continuousWithinAt (s := Ioi 0) |>.tendsto
  have hl : Tendsto (fun t : ℝ => (α (-t)).1) (𝓝[>] 0) (𝓝 p) :=
    (h₁ ▸ hc.fst.tendsto).comp hm
  intro hn
  obtain ⟨t,ht',hy,hh,he⟩ := (eventually_mem_nhdsWithin.and
    ((hl.eventually hn).and ((hm.eventually hf).and
      ((G.log_back h₁.symm hd).filter_mono nhdsWithin_le_nhds)))).exists
  apply hy
  rw [aim,he]
  exact timelike_smul hh ht'

end CoordinateData.Fan

namespace Normal
variable {M N : Lorentz} {T U : Vec → Vec} {p r : Vec}
  (A : Normal M T p) (B : Normal N U r)

theorem past : ∃ᶠ x in 𝓝 p, A.Timelike x p :=
  A.G.predecessor (A.oriented.regular (A.inside A.center)).1.toRegularAt

include A B in
theorem regular {F : OpenPartialHomeomorph Vec Vec} (h₀ : F p = r) (hp : p ∈ F.source)
    (h : ∀ᶠ z in 𝓝 p, MetricJet (orientedData M T) (orientedData N U) F z) :
    ContDiffAt ℝ 3 F p := by
  obtain ⟨V,hV,W,hW,hf⟩ := mem_nhds_prod_iff.mp (A.formula B h₀ hp h)
  obtain ⟨x,ht,hx,hv⟩ := (A.past.and_eventually
    ((A.openW.eventually_mem A.center).and (eventually_mem_set.mpr hV))).exists
  have hl : ContDiffAt ℝ 3 (fun y => A.G.log (x,y)) p :=
    (A.tube _ hx _ A.center).smooth.comp (f := fun y => (x,y)) p
      (contDiffAt_const.prodMk contDiffAt_id)
  let Z (y : Vec) : Phase := (F x,fderiv ℝ F x (A.G.log (x,y)))
  have hz : ContDiffAt ℝ 3 Z p :=
    contDiffAt_const.prodMk (contDiffAt_const.clm_apply hl)
  have he : F =ᶠ[𝓝 p] B.G.exp ∘ Z := by
    have hm : Tendsto (fun y => (x,y)) (𝓝 p) (𝓝 (x,p)) := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hW,hm.eventually (A.timelike_open hx A.center ht)] with y hy hy'
    exact (hf (show (x,y) ∈ V ×ˢ W from ⟨hv,hy⟩) hy').1
  have hg : ContDiffAt ℝ 3 B.G.exp (Z p) :=
    (hf (show (x,p) ∈ V ×ˢ W from ⟨hv,mem_of_mem_nhds hW⟩) ht).2
  exact (hg.comp p hz).congr_of_eventuallyEq he

end Normal
end Vacuum.Global
