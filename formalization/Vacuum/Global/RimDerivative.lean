module

public import Vacuum.Global.RimChart

/-!
# The actual interior derivative approaches the attached differential
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Rim
open Ambient IsometryJet

variable {X I Y J B C : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace C] {a : X → B} {b : Y → C}
  {M : Ambient X I} {N : Ambient Y J} {p : B} {q : C} {P : Rim M a p} {Q : Rim N b q}
  {F : B → C} {φ : OpenPartialHomeomorph X Y}

namespace Trace

variable (H : P.Trace Q F)
include H

theorem actual (ha : Continuous a) (he : ∀ x, F (a x) = b (φ x)) :
    ∀ᶠ r in 𝓝 p, ∀ x, a x = r → first (M.chartEmbedding N φ P.i Q.i) (M.base P.i x) =
      (Q.coord (F r), H.D (P.coord r)) := by
  have hn : ∀ᶠ r in 𝓝 p, ∀ y, b y = F r →
      y ∈ (N.base Q.i).source ∧ N.base Q.i y = Q.coord (F r) :=
    (show Tendsto F (𝓝 p) (𝓝 q) by rw [← H.value]; exact H.cont.tendsto).eventually Q.chart
  obtain ⟨U,hs,ho,hp⟩ := mem_nhds_iff.mp (inter_mem H.near (P.chart.and hn))
  filter_upwards [ho.mem_nhds hp] with r hr
  intro x hx
  have hx' := (hs hr).2.1 x hx
  have ht := (M.base P.i).map_source hx'.1
  have hv : Tendsto (a ∘ (M.base P.i).symm) (𝓝 (M.base P.i x)) (𝓝 r) := by
    simpa only [Function.comp_apply,(M.base P.i).left_inv hx'.1,hx] using
      ha.continuousAt.tendsto.comp ((M.base P.i).symm.continuousAt ht).tendsto
  have hm : ∀ᶠ z in 𝓝 (M.base P.i x), z ∈ P.coord '' H.U ∧
      M.chartEmbedding N φ P.i Q.i z = H.f z := by
    filter_upwards [(M.base P.i).open_target.mem_nhds ht,hv (ho.mem_nhds hr)] with z hz hv'
    obtain ⟨h₁,h₂,h₃⟩ := hs hv'
    let y := (M.base P.i).symm z
    have hy : P.coord (a y) = z :=
      ((h₂ y rfl).2.symm.trans ((M.base P.i).right_inv hz))
    refine ⟨⟨_,h₁,hy⟩,?_⟩
    exact ((h₃ (φ y) (he y).symm).2.trans (H.law _ h₁).symm).trans (congrArg H.f hy)
  have hf := (H.deriv _ hm.self_of_nhds.1).hasFDerivAt (hm.mono fun _ h => h.1)
  have hd := (hf.congr_of_eventuallyEq (show M.chartEmbedding N φ P.i Q.i =ᶠ[𝓝 _] H.f from
    hm.mono fun _ h => h.2)).fderiv
  refine Prod.ext ?_ ?_
  · exact hm.self_of_nhds.2.trans ((congrArg H.f hx'.2).trans (H.law _ (hs hr).1))
  exact hd.trans (congrArg H.D hx'.2)

theorem first_limit (ha : Continuous a) (he : ∀ x, F (a x) = b (φ x)) (A : P.Entry) :
    Tendsto (first (M.chartEmbedding N φ P.i Q.i) ∘ (M.base P.i ∘ A.curve))
      (𝓝[>] 0) (𝓝 (Q.coord q,H.jet)) := by
  have ht : Tendsto (Q.coord ∘ F ∘ a ∘ A.curve) (𝓝[>] 0) (𝓝 (Q.coord q)) := by
    have h := H.cont.tendsto.comp A.approaches
    rw [H.value] at h
    exact Q.cont.tendsto.comp h
  have hu : Tendsto (P.coord ∘ a ∘ A.curve) (𝓝[>] 0) (𝓝[P.coord '' H.U] (P.coord p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨P.cont.tendsto.comp A.approaches,
      (A.approaches.eventually (eventually_mem_set.mpr H.near)).mono fun _ h =>
        mem_image_of_mem _ h⟩
  have hj := (H.continuous _ (mem_image_of_mem _ (mem_of_mem_nhds H.near))).tendsto.comp hu
  exact (ht.prodMk_nhds hj).congr'
    ((A.approaches.eventually (H.actual ha he)).mono fun _ h => (h _ rfl).symm)

theorem aligned (he : ∀ x, F (a x) = b (φ x)) (hφ : M.IsometricImage N φ)
    (A : P.Entry) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), A.curve t ∈ (M.base P.i).source ∧
      φ (A.curve t) ∈ (N.base Q.i).source ∧
      IsometryJet (M.data P.i) (N.data Q.i) (M.chartEmbedding N φ P.i Q.i)
        (M.base P.i (A.curve t)) ∧
      (N.data Q.i).Γ (M.chartEmbedding N φ P.i Q.i (M.base P.i (A.curve t))) =
        Q.Γ (M.chartEmbedding N φ P.i Q.i (M.base P.i (A.curve t))) := by
  have hq := H.approaches he A
  filter_upwards [A.approaches.eventually P.chart,hq.eventually Q.chart,
    (Q.approaches hq).eventually Q.symbol] with t ht hq' hs
  have hi := (ht (A.curve t) rfl).1
  have hj := (hq' (φ (A.curve t)) rfl).1
  exact ⟨hi,hj,hφ.jets _ _ _ hi hj,by rw [chartEmbedding_eval hi]; exact hs⟩

theorem metric (ha : Continuous a) (he : ∀ x, F (a x) = b (φ x))
    (hφ : M.IsometricImage N φ) (A : P.Entry) (u v : R4) :
    P.g u v = Q.g (H.jet u) (H.jet v) := by
  let f := M.chartEmbedding N φ P.i Q.i
  let σ := M.base P.i ∘ A.curve
  let J' (t : ℝ) := fderiv ℝ f (σ t)
  have hj : Tendsto J' (𝓝[>] 0) (𝓝 H.jet) :=
    (continuous_snd.continuousAt (x := (Q.coord q,H.jet))).tendsto.comp (H.first_limit ha he A)
  have hp := P.metric.comp (P.approaches A.approaches)
  have hq := Q.metric.comp (Q.approaches (H.approaches he A))
  have hl : Continuous (fun g : Bilinear4 => g u v) :=
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  have hr : Continuous (fun z : Bilinear4 × (R4 →L[ℝ] R4) => z.1 (z.2 u) (z.2 v)) :=
    (continuous_fst.clm_apply (continuous_snd.clm_apply continuous_const)).clm_apply
      (continuous_snd.clm_apply continuous_const)
  apply tendsto_nhds_unique_of_frequently_eq (hl.continuousAt.tendsto.comp hp)
    (hr.continuousAt.tendsto.comp (hq.prodMk_nhds hj))
  apply (H.aligned he hφ A).frequently.mono
  intro t ht
  have h := ht.2.2.1.metric_at u v
  rw [chartEmbedding_eval ht.1] at h
  exact h

end Trace
end Vacuum.Global.Rim
