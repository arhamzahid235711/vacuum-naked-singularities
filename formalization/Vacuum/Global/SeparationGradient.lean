module

public import Vacuum.Global.SeparationMap

/-!
# An exponential formula by differentiation at the initial endpoint

On timelike pairs the squared distance identity is an identity
on an open set. Its initial differential determines the geodesic
logarithm. Neither the derivative of the chart Jacobian nor the
isometry connection law has been used.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Normal
open Geometry CoordinateData Variation

variable {M N : Lorentz} {T U : Vec → Vec} {p x y r : Vec}
  (A : Normal M T p) (B : Normal N U r)

theorem transform {f : Vec → Vec} (hx : x ∈ A.W) (hy : y ∈ A.W)
    (hx' : f x ∈ B.W) (hy' : f y ∈ B.W)
    (h : MetricJet (orientedData M T) (orientedData N U) f x)
    (he : ∀ᶠ u in 𝓝 x, A.S u y = B.S (f u) (f y)) :
    fderiv ℝ f x (A.G.aim y x) = B.G.aim (f y) (f x) := by
  have hd := (B.derivative hx' hy').comp x h.diff.hasFDerivAt
  have hu := (A.derivative hx hy).unique (hd.congr_of_eventuallyEq he)
  obtain ⟨J,hJ⟩ := h.onto
  apply sub_eq_zero.mp
  apply (lorentz_signature N (B.inside hx')).nondegenerate
  intro w
  obtain ⟨v,rfl⟩ := J.surjective w
  have ht := DFunLike.congr_fun hu v
  change M.g x ((2:ℝ) • A.G.aim y x) v =
    N.g (f x) ((2:ℝ) • B.G.aim (f y) (f x)) (fderiv ℝ f x v) at ht
  have hh : M.g x (A.G.aim y x) v =
      N.g (f x) (fderiv ℝ f x (A.G.aim y x)) (fderiv ℝ f x v) := h.metric _ _
  simp only [map_smul,smul_apply,smul_eq_mul,hh,hJ,ContinuousLinearEquiv.coe_coe] at ht
  rw [map_sub,sub_apply,hJ]
  simp only [ContinuousLinearEquiv.coe_coe]
  linarith only [ht]

theorem transform_near {F : OpenPartialHomeomorph Vec Vec} (h₀ : F p = r) (hp : p ∈ F.source)
    (h : ∀ᶠ z in 𝓝 p, MetricJet (orientedData M T) (orientedData N U) F z) :
    ∀ᶠ z : Phase in 𝓝 (p,p), A.Timelike z.1 z.2 →
      fderiv ℝ F z.1 (A.G.log z) = B.G.log (F z.1,F z.2) := by
  have hh := h.and ((A.openW.eventually_mem A.center).and
    ((F.continuousAt hp).eventually (B.openW.eventually_mem (h₀.symm ▸ B.center))))
  filter_upwards [(A.same B h₀ hp h).eventually_nhds,prod_mem_nhds hh hh] with z hz ht htime
  refine A.transform B ht.1.2.1 ht.2.2.1 ht.1.2.2 ht.2.2.2 ht.1.1 ?_
  have hi : Tendsto (fun x => (x,z.2)) (𝓝 z.1) (𝓝 z) := continuousAt_id.prodMk continuousAt_const
  exact (hi.eventually (hz.and (A.timelike_open ht.1.2.1 ht.2.2.1 htime))).mono
    fun _ hu => hu.1 hu.2

theorem formula {F : OpenPartialHomeomorph Vec Vec} (h₀ : F p = r) (hp : p ∈ F.source)
    (h : ∀ᶠ z in 𝓝 p, MetricJet (orientedData M T) (orientedData N U) F z) :
    ∀ᶠ z : Phase in 𝓝 (p,p), A.Timelike z.1 z.2 →
      F z.2 = B.G.exp (F z.1, fderiv ℝ F z.1 (A.G.log z)) ∧
      ContDiffAt ℝ 3 B.G.exp (F z.1, fderiv ℝ F z.1 (A.G.log z)) := by
  have hc := F.continuousAt hp
  have hf : Tendsto (fun z : Phase => (F z.1,F z.2)) (𝓝 (p,p)) (𝓝 (r,r)) := by
    rw [← h₀]
    exact ((hc.comp continuousAt_fst).prodMk (hc.comp continuousAt_snd)).tendsto
  have hi : Tendsto (fun z : Phase => (z.1,B.G.log z)) (𝓝 (r,r)) (𝓝 (r,(0:Vec))) := by
    simpa only [B.G.log_center] using
      (continuousAt_fst.prodMk B.G.log_regular.continuousAt).tendsto
  filter_upwards [A.transform_near B h₀ hp h,hf.eventually B.G.exp_log,
    (hi.comp hf).eventually (B.G.exp_regular.eventually (by norm_num))] with z hz he hr ht
  rw [hz ht]
  exact ⟨he.symm,hr⟩

end Vacuum.Global.Normal
