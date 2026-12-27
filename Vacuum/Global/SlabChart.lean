module

public import Vacuum.Global.CompactRegion

/-!
# Physical affine estimates in an individual compactifying chart

At each event covered by the chart, the three scalars agree with the
slab functions on a germ. The pointwise metric relation is an actual
conformal germ in the same coordinates. No chart is required to cover
the whole future of any one geodesic.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Vacuum.Global

/-- Differentiating a temporal scalar twice along the coordinate form
of a physical affine geodesic gives its physical Hessian. -/
theorem temporal_derivs {D : CoordinateData} {z v : ℝ → R4} {T : R4 → ℝ} {t : ℝ}
    (ht : ContDiffAt ℝ 2 T (z t))
    (hz : ∀ᶠ u in 𝓝 t, HasDerivAt z (v u) u)
    (hv : HasDerivAt v (D.acceleration (z t) (v t)) t) :
    HasDerivAt (T ∘ z) (fderiv ℝ T (z t) (v t)) t ∧
    HasDerivAt (deriv (T ∘ z)) (hessian D T (z t) (v t)) t := by
  have hd := hz.self_of_nhds
  have hgrad := (ht.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hD := (hgrad.hasFDerivAt.comp_hasDerivAt t hd).clm_apply hv
  have hcompat : deriv (T ∘ z) =ᶠ[𝓝 t] fun u => fderiv ℝ T (z u) (v u) := by
    filter_upwards [hz, hd.continuousAt.tendsto.eventually
      (ht.eventually (by norm_num))] with u hu hu'
    exact ((hu'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt u hu).deriv
  refine ⟨(ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hd, ?_⟩
  simp only [Function.comp_apply, CoordinateData.acceleration, map_neg, ← sub_eq_add_neg] at hD
  exact hD.congr_of_eventuallyEq hcompat

namespace PhysicalAtlas
variable {X P I : Type*} [TopologicalSpace X] [TopologicalSpace P]
  (A : PhysicalAtlas X P I)

/-- A chart over a compactified region. Positive lower bounds on Ω and m
place its limiting points in the physical chart. The lower differential
barrier concerns the possible marked boundary. Taking m=1 removes it.
The only bound required here is this one-sided barrier. -/
structure SlabChart where
  i : I
  L : CompactRegion
  physical : ∀ x ∈ L.K, 0 < L.Ω x → 0 < L.m x → x ∈ (A.base i).target
  barrier : ∃ H : ℝ, 0 ≤ H ∧ ∀ x ∈ L.K, 0 < L.Ω x → 0 < L.m x →
    ∀ v, L.D.null x v → -H * L.m x * fderiv ℝ L.T x v ≤ fderiv ℝ L.m x v

namespace SlabChart
variable {A} (c : SlabChart A)

/-- The chart covers the physical event and agrees locally with the
three scalar functions of the slab. -/
structure Covers (T Ω m : X → ℝ) (x : X) : Prop where
  source : x ∈ (A.base c.i).source
  mem : A.base c.i x ∈ c.L.K
  inside : 0 < c.L.m (A.base c.i x)
  metric : ConformalJet (A.data c.i) c.L.D c.L.Ω (A.base c.i x)
  time : T =ᶠ[𝓝 x] c.L.T ∘ A.base c.i
  factor : Ω =ᶠ[𝓝 x] c.L.Ω ∘ A.base c.i
  past : m =ᶠ[𝓝 x] c.L.m ∘ A.base c.i

/-- All constants generated from a single compactified patch. -/
structure Control (C : ℝ) : Prop where
  top : ∀ x ∈ c.L.K, c.L.T x ≤ C
  estimates : ∀ x ∈ c.L.K, 0 < c.L.Ω x → 0 < c.L.m x → ∀ v, c.L.D.null x v →
    ‖v‖ ≤ C * fderiv ℝ c.L.T x v ∧
    |fderiv ℝ c.L.Ω x v| ≤ C * fderiv ℝ c.L.T x v ∧
    hessian c.L.D c.L.T x v ≤ C * (fderiv ℝ c.L.T x v) ^ 2 ∧
    -C * c.L.m x * fderiv ℝ c.L.T x v ≤ fderiv ℝ c.L.m x v

theorem eventually_control : ∃ C : ℝ, ∀ B ≥ C, c.Control B := by
  obtain ⟨M,hM⟩ := c.L.compact.bddAbove_image c.L.time_cont
  obtain ⟨K,_,hK⟩ := c.L.control
  obtain ⟨H,_,hH⟩ := c.barrier
  refine ⟨max M (max K H),?_⟩
  intro B hB
  obtain ⟨hM',hB'⟩ := max_le_iff.mp hB
  obtain ⟨hK',hH'⟩ := max_le_iff.mp hB'
  refine ⟨fun _ hx => (hM (mem_image_of_mem _ hx)).trans hM',?_⟩
  intro x hx hΩ hm v hv
  obtain ⟨h₁,h₂,h₃⟩ := hK x hx v hv
  have hdt := c.L.temporal x hx v hv
  have hle := mul_le_mul_of_nonneg_right hK' hdt.le
  exact ⟨h₁.trans hle,h₂.trans hle,
    h₃.trans (mul_le_mul_of_nonneg_right hK' (sq_nonneg _)),
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (neg_le_neg hH') hm.le) hdt.le) (hH x hx hΩ hm v hv)⟩

variable {c} {T Ω m : X → ℝ} {f : ℝ → P} {S : Set ℝ} {t C : ℝ}

/-- Pointwise implication of the geometric chart assumptions for an
actual physical geodesic. Its temporal speed uses the ordinary derivative
of the scalar along the curve, independent of chart choice. -/
theorem Covers.estimates (h : c.Covers T Ω m (A.π (f t))) (hc : c.Control C)
    (hf : A.Geodesic S f) (ht : S ∈ 𝓝 t) (hn : A.Null (f t)) :
    ExitScalarAt (T ∘ A.π ∘ f) (deriv (T ∘ A.π ∘ f)) (Ω ∘ A.π ∘ f) (m ∘ A.π ∘ f) C C t ∧
    ‖(A.bundle c.i (f t)).2‖ ≤ C * deriv (T ∘ A.π ∘ f) t := by
  let z := A.base c.i ∘ A.π ∘ f
  let v := fun u => (A.bundle c.i (f u)).2
  have hi := (A.source c.i _).mpr h.source
  have hct := (hf.cont t (mem_of_mem_nhds ht)).continuousAt ht
  have hz : ∀ᶠ u in 𝓝 t, HasDerivAt z (v u) u := by
    filter_upwards [eventually_eventually_nhds.mpr (show ∀ᶠ u in 𝓝 t, u ∈ S from ht),
      hct.preimage_mem_nhds ((A.bundle c.i).open_source.mem_nhds hi)] with u hu hu'
    exact (hf.position c.i u (mem_of_mem_nhds hu) hu').hasDerivAt hu
  have hv := (hf.velocity c.i t (mem_of_mem_nhds ht) hi).hasDerivAt ht
  obtain ⟨htd,hhd⟩ := temporal_derivs (z := z) (v := v) (D := A.data c.i)
    (c.L.time _ h.mem) hz hv
  have hN := (A.null_iff hi).mp hn
  have hN' := h.metric.null hN
  have hF : Tendsto (A.π ∘ f) (𝓝 t) (𝓝 (A.π (f t))) :=
    A.continuous_projection.continuousAt.tendsto.comp hct.tendsto
  have heT : T ∘ A.π ∘ f =ᶠ[𝓝 t] c.L.T ∘ z := hF.eventually h.time
  have heΩ : Ω ∘ A.π ∘ f =ᶠ[𝓝 t] c.L.Ω ∘ z := hF.eventually h.factor
  have hem : m ∘ A.π ∘ f =ᶠ[𝓝 t] c.L.m ∘ z := hF.eventually h.past
  have hT := htd.congr_of_eventuallyEq heT
  have hH := hhd.congr_of_eventuallyEq heT.deriv
  have hΩ := (h.metric.regular.hasFDerivAt.comp_hasDerivAt (f := z) t
    hz.self_of_nhds).congr_of_eventuallyEq heΩ
  have hm := (((c.L.past _ h.mem).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
    (f := z) t hz.self_of_nhds).congr_of_eventuallyEq hem
  obtain ⟨hvel,hfactor,hacc,hpast⟩ :=
    hc.estimates _ h.mem h.metric.positive h.inside _ hN'
  refine ⟨?_, by rw [hT.deriv]; exact hvel⟩
  constructor
  · rw [heT.self_of_nhds]
    exact hc.top _ h.mem
  · rw [hT.deriv]
    exact c.L.temporal _ h.mem _ hN'
  · rw [heΩ.self_of_nhds]
    exact h.metric.positive
  · rw [hem.self_of_nhds]
    exact h.inside
  · rw [hT.deriv]
    exact hT
  refine ⟨_,_,_,hH,hΩ,hm,?_,?_,?_⟩
  · rw [heΩ.self_of_nhds, hT.deriv]
    exact (h.metric.null_hessian c.L.T hN).trans_le hacc
  · rw [hT.deriv]
    exact hfactor
  rw [hem.self_of_nhds, hT.deriv]
  exact hpast

end SlabChart
end PhysicalAtlas
end Vacuum.Global
