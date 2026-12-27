module

public import Vacuum.Band.Composition

/-!
# Calculus of two jets at a rough front

Unlike a one-sided trace, the first jet of the limiting field is
continuous on a neighborhood of every point of the band. The
estimates on second derivatives are required only off the graph.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric

namespace Vacuum.Band

variable {ι X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ι} {K : Set X} {A B L σ : ℝ} {c : X → ℝ} {d : ι → X → ℝ}
    {f g : ℝ × X → E} {F G : ι → ℝ × X → E} {u : ℝ × X → V} {U : ι → ℝ × X → V}

structure Patch (l : Filter ι) (K : Set X) (L σ : ℝ)
    (d : ι → X → ℝ) (c : X → ℝ) (F : ι → ℝ × X → E) (f : ℝ × X → E) : Prop where
  regular : ∀ z ∈ cylinder K, ContDiffAt ℝ 1 f z
  estimates : ∃ A, TwoJets l K A L σ d c F f

theorem prod_germ {z : ℝ × X} (hf : ContDiffAt ℝ 1 f z) (hu : ContDiffAt ℝ 1 u z) :
    (fun w => (fderiv ℝ f w).prod (fderiv ℝ u w)) =ᶠ[𝓝 z]
      fderiv ℝ (fun w => (f w,u w)) := by
  filter_upwards [hf.eventually (by simp),hu.eventually (by simp)] with w hd he
  exact ((hd.differentiableAt (by simp)).hasFDerivAt.prodMk
    (he.differentiableAt (by simp)).hasFDerivAt).fderiv.symm

theorem Patch.pair [NeBot l] (h : Patch l K L σ d c F f) (k : Patch l K L σ d c U u) :
    Patch l K L σ d c (fun i z => (F i z,U i z)) (fun z => (f z,u z)) := by
  obtain ⟨A,ha⟩ := h.estimates
  obtain ⟨B,hb⟩ := k.estimates
  let P : ((ℝ × X →L[ℝ] E) × (ℝ × X →L[ℝ] V)) ≃L[ℝ] (ℝ × X →L[ℝ] E × V) :=
    ContinuousLinearMap.prodL ℝ
  obtain ⟨C,hc⟩ := (ha.gradient.pair hb.gradient).post (φ := P)
    (fun _ _ => P.contDiff.contDiffAt)
  refine ⟨fun z hz => (h.regular z hz).prodMk (k.regular z hz),C,ha.cut,ha.cuts,
    fun z hz => (ha.ref _ hz).prodMk (hb.ref _ hz),
    (ha.smooth.and hb.smooth).mono fun _ hi z hz => (hi.1 _ hz).prodMk (hi.2 _ hz),
    fun r hr => uniform_pair (ha.values r hr) (hb.values r hr),hc.congr ?_ ?_⟩
  · exact fun z hz => prod_germ (h.regular _ hz) (k.regular _ hz)
  · filter_upwards [ha.smooth,hb.smooth] with i hi ki z hz
    exact prod_germ (hi _ hz) (ki _ hz)


def action (φ : E → V) (p : E × (ℝ × X →L[ℝ] E)) := (fderiv ℝ φ p.1).comp p.2

theorem action_germ {φ : E → V} {z : ℝ × X} (hf : ContDiffAt ℝ 1 f z)
    (hφ : ContDiffAt ℝ 2 φ (f z)) :
    (fun w => action φ (f w,fderiv ℝ f w)) =ᶠ[𝓝 z] fderiv ℝ (φ ∘ f) := by
  filter_upwards [hf.eventually (by simp),hf.continuousAt.eventually
    (hφ.eventually (by simp))] with w hd he
  exact (fderiv_comp _ (he.differentiableAt (by norm_num))
    (hd.differentiableAt (by simp))).symm

theorem Patch.post [NeBot l] (h : Patch l K L σ d c F f)
    {φ : E → V} (hφ : ∀ z ∈ cylinder K, ContDiffAt ℝ 2 φ (f z)) :
    Patch l K L σ d c (fun i => φ ∘ F i) (φ ∘ f) := by
  obtain ⟨A,ha⟩ := h.estimates
  obtain ⟨R,hR⟩ := ha.values_limit
  have he : ∀ᶠ i in l, ∀ z ∈ cylinder K, ContDiffAt ℝ 2 φ (F i z) := by
    simpa using hR.along (n := 2) (φ := φ) (by simpa using hφ)
  obtain ⟨B,hb⟩ := (hR.pair ha.gradient).post (φ := action φ) (fun z hz =>
    (((hφ z hz).fderiv_right (m := 1) (by norm_num)).comp (f z,fderiv ℝ f z) (f := Prod.fst)
      contDiffAt_fst).clm_comp
      contDiffAt_snd)
  refine ⟨fun z hz => ((hφ z hz).of_le (by norm_num)).comp z (h.regular _ hz),
    B,ha.cut,ha.cuts,fun z hz => ((hφ z hz).differentiableAt (by norm_num)).comp z (ha.ref _ hz),
    ?_,?_,hb.congr ?_ ?_⟩
  · filter_upwards [ha.smooth,he] with i hi hj z hz
    exact ((hj z hz).of_le (by norm_num)).comp z (hi _ hz)
  · exact fun _ _ => (Geometry.compact_composition (isCompact_Icc.prod hR.compact)
      hR.uniform hR.ref.cont φ (fun _ hz => (hφ _ hz).continuousAt)).mono fun _ hz => hz.1
  · exact fun z hz => action_germ (h.regular _ hz) (hφ _ hz)
  · filter_upwards [ha.smooth,he] with i hi hj z hz
    exact action_germ (hi _ hz) (hj _ hz)

end Vacuum.Band
