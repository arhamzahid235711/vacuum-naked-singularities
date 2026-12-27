module

public import Vacuum.Analysis.MovingCut
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# From one-dimensional control to a weak derivative in the spacetime chart

All integrals below include the integrability arguments needed to exclude
a false conclusion from the conventional value of a nonintegrable integral.
We use the physical coordinate volume on compact boxes.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set Topology

namespace Vacuum

/-- Strong L¹ convergence of real components. -/
structure StrongL1 {ι X : Type*} [MeasurableSpace X] (l : Filter ι) (μ : Measure X)
    (F : ι → X → ℝ) (f : X → ℝ) : Prop where
  approx : ∀ᶠ i in l, Integrable (F i) μ
  limit : Integrable f μ
  diff : Tendsto (fun i => ∫ x, |F i x - f x| ∂μ) l (𝓝 0)

namespace StrongL1

variable {ι X : Type*} [MeasurableSpace X] {l : Filter ι} {μ : Measure X}
  {F G : ι → X → ℝ} {f g : X → ℝ}

theorem tendsto (h : StrongL1 l μ F f) :
    Tendsto (fun i => ∫ x, F i x ∂μ) l (𝓝 (∫ x, f x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.approx, h.diff.eventually (eventually_lt_nhds hε)] with i hi hlim
  rw [Real.dist_eq, ← integral_sub hi h.limit]
  exact abs_integral_le_integral_abs.trans_lt hlim

theorem sub (h : StrongL1 l μ F f) (k : StrongL1 l μ G g) :
    StrongL1 l μ (fun i x => F i x - G i x) (fun x => f x - g x) := by
  refine ⟨(h.approx.and k.approx).mono fun _ hi => hi.1.sub hi.2,
    h.limit.sub k.limit, ?_⟩
  have lim := h.diff.add k.diff
  rw [add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [h.approx, k.approx] with i hi ki
  have dx : Integrable (fun x => |F i x - f x|) μ := (hi.sub h.limit).abs
  have dy : Integrable (fun x => |G i x - g x|) μ := (ki.sub k.limit).abs
  rw [← integral_add dx dy]
  refine integral_mono ((hi.sub ki).sub (h.limit.sub k.limit)).abs (dx.add dy) ?_
  intro x
  change |F i x - G i x - (f x - g x)| ≤ |F i x - f x| + |G i x - g x|
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

theorem neg (h : StrongL1 l μ F f) : StrongL1 l μ (fun i x => -F i x) (fun x => -f x) := by
  refine ⟨h.approx.mono fun _ hi => hi.neg, h.limit.neg, ?_⟩
  simpa only [neg_sub_neg, abs_sub_comm] using h.diff

theorem add (h : StrongL1 l μ F f) (k : StrongL1 l μ G g) :
    StrongL1 l μ (fun i x => F i x + G i x) (fun x => f x + g x) := by
  simpa only [sub_neg_eq_add] using h.sub k.neg

theorem mul_bounded (h : StrongL1 l μ F f) {M : ℝ}
    (hm : AEStronglyMeasurable g μ) (hb : ∀ᵐ x ∂μ, ‖g x‖ ≤ M) :
    StrongL1 l μ (fun i x => F i x * g x) (fun x => f x * g x) := by
  refine ⟨h.approx.mono fun _ hi => hi.mul_bdd hm hb, h.limit.mul_bdd hm hb, ?_⟩
  have lim := h.diff.mul_const M
  rw [zero_mul] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [h.approx] with i hi
  rw [← integral_mul_const]
  refine integral_mono_ae ((hi.mul_bdd hm hb).sub (h.limit.mul_bdd hm hb)).abs
    ((hi.sub h.limit).abs.mul_const M) ?_
  filter_upwards [hb] with x hx
  change |F i x * g x - f x * g x| ≤ |F i x - f x| * M
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

private theorem small {l : Filter ι} {u : ι → ℝ} (M : ℝ)
    (hu : ∀ η > (0:ℝ), ∀ᶠ i in l, ‖u i‖ ≤ η * M) : Tendsto u l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := h.mul_const M
  rw [zero_mul] at hh
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, he⟩ := (pos.and (hh.eventually (eventually_lt_nhds hε))).exists
  filter_upwards [hu _ ht] with i hi
  rw [dist_zero_right]
  exact hi.trans_lt he

theorem of_uniform [IsFiniteMeasure μ]
    (hi : ∀ᶠ i in l, Integrable (F i) μ) (hf : Integrable f μ)
    (h : ∀ η > (0:ℝ), ∀ᶠ i in l, ∀ᵐ x ∂μ, |F i x - f x| < η) :
    StrongL1 l μ F f := by
  refine ⟨hi, hf, small (μ.real univ) ?_⟩
  intro η hη
  filter_upwards [h _ hη] with i he
  apply norm_integral_le_of_norm_le_const
  filter_upwards [he] with x hx
  simpa only [Real.norm_eq_abs, abs_abs] using hx.le

/-- A uniform L¹ estimate on almost every fibre controls the full product
integral. The measure of the base is finite. -/
theorem fibre_bound {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [SFinite μ] [IsFiniteMeasure ν] {u : X × Y → ℝ}
    (hu : AEStronglyMeasurable u (μ.prod ν)) {ε : ℝ}
    (h : ∀ᵐ y ∂ν, Integrable (fun t => |u (t, y)|) μ ∧ (∫ t, |u (t, y)| ∂μ) < ε) :
    Integrable u (μ.prod ν) ∧ ‖∫ z, |u z| ∂(μ.prod ν)‖ ≤ ε * ν.real univ := by
  have hh : ∀ᵐ y ∂ν, ‖∫ t, ‖u (t, y)‖ ∂μ‖ ≤ ε := by
    filter_upwards [h] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simpa only [Real.norm_eq_abs] using hy.2.le
  have hi : Integrable u (μ.prod ν) := by
    refine (integrable_prod_iff' hu).mpr ⟨?_, ?_⟩
    · filter_upwards [h, hu.prodMk_right] with y hy meas
      rw [← integrable_norm_iff meas]
      simpa only [Real.norm_eq_abs] using hy.1
    · exact (integrable_const ε).mono' hu.norm.prod_swap.integral_prod_right' hh
  refine ⟨hi, ?_⟩
  rw [integral_prod_symm _ hi.abs]
  apply norm_integral_le_of_norm_le_const
  simpa only [Real.norm_eq_abs] using hh

/-- Turn the transverse bound into strong convergence for the coordinate
volume, with no prior joint integrability assumption on the limit. -/
theorem of_rays [NeBot l] [SFinite μ] {S : Set X} {J : Set ℝ} (hs : MeasurableSet S) (hfin : μ S ≠ ⊤)
    {A : ι → ℝ × X → ℝ} {B : ℝ × X → ℝ}
    (ha : ∀ᶠ i in l, IntegrableOn (A i) (J ×ˢ S) (volume.prod μ))
    (hb : AEStronglyMeasurable B ((volume.prod μ).restrict (J ×ˢ S)))
    (h : MovingCut.RayLimit l J 1 (fun i (y : ↥S) t => A i (t,y.val))
      (fun (y : ↥S) t => B (t,y.val))) :
    StrongL1 l ((volume.prod μ).restrict (J ×ˢ S)) A B := by
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hfin.lt_top⟩
  have bound (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i in l, IntegrableOn (A i - B) (J ×ˢ S) (volume.prod μ) ∧
        ‖∫ z in J ×ˢ S, |A i z - B z| ∂(volume.prod μ)‖ ≤ ε * (μ.restrict S).real univ := by
    filter_upwards [ha, h _ he] with i hi hi'
    have hu : AEStronglyMeasurable (A i - B) ((volume.prod μ).restrict (J ×ˢ S)) :=
      hi.aestronglyMeasurable.sub hb
    unfold IntegrableOn
    rw [← Measure.prod_restrict] at hu ⊢
    refine fibre_bound hu ?_
    filter_upwards [ae_restrict_mem hs] with y hy
    simpa only [Real.rpow_one, Real.norm_eq_abs, Pi.sub_apply, IntegrableOn] using hi' ⟨y,hy⟩
  refine ⟨ha, ?_, small ((μ.restrict S).real univ)
    (fun ε he => (bound ε he).mono fun _ hi => hi.2)⟩
  obtain ⟨i, hi, hd⟩ := (ha.and (bound 1 zero_lt_one)).exists
  have hB := hi.sub hd.1
  simpa only [sub_sub_cancel, IntegrableOn] using hB

theorem from_coordinates {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {e : Y ≃ᵐ X} (he : MeasurePreserving e ν μ)
    (h : StrongL1 l ν (fun i => F i ∘ e) (f ∘ e)) :
    StrongL1 l μ F f := by
  refine ⟨h.approx.mono fun _ hi => (he.integrable_comp_emb e.measurableEmbedding).mp hi,
    (he.integrable_comp_emb e.measurableEmbedding).mp h.limit, ?_⟩
  exact h.diff.congr' (Eventually.of_forall fun i =>
    he.integral_comp' (fun x => |F i x - f x|))

section Test

variable [TopologicalSpace X] [T2Space X] [BorelSpace X] {K : Set X}

theorem mul_test (hK : IsCompact K) (h : StrongL1 l (μ.restrict K) F f)
    (hg : Continuous g) :
    StrongL1 l (μ.restrict K) (fun i x => F i x * g x) (fun x => f x * g x) := by
  obtain ⟨M, hb⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine h.mul_bounded (M := M) hg.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact hb _ hx

theorem from_uniform [IsLocallyFiniteMeasure μ] (hK : IsCompact K)
    (hc : ∀ᶠ i in l, ContinuousOn (F i) K) (h0 : ContinuousOn f K)
    (hu : TendstoUniformlyOn F f l K) : StrongL1 l (μ.restrict K) F f := by
  have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
  refine of_uniform (hc.mono fun _ hi => hi.integrableOn_compact hK)
    (h0.integrableOn_compact hK) ?_
  intro η hη
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu η hη] with i hi
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  simpa only [Real.dist_eq, abs_sub_comm] using hi x hx

end Test

theorem congr {F' : ι → X → ℝ} (h : StrongL1 l μ F f)
    (e : ∀ᶠ i in l, F i =ᵐ[μ] F' i) : StrongL1 l μ F' f := by
  refine ⟨(h.approx.and e).mono fun _ hi => hi.1.congr hi.2, h.limit, h.diff.congr' ?_⟩
  filter_upwards [e] with i hi
  apply integral_congr_ae
  filter_upwards [hi] with x hx
  simp only [hx]

/-- Use the strong limit to identify contractions of vacuum curvature. -/
theorem zero_of_ae_zero [NeBot l] (h : StrongL1 l μ F f)
    (zero : ∀ᶠ i in l, F i =ᵐ[μ] 0) : f =ᵐ[μ] 0 := by
  have ht : Tendsto (fun _ : ι => ∫ x, |f x| ∂μ) l (𝓝 0) := by
    refine h.diff.congr' ?_
    filter_upwards [zero] with i hi
    apply integral_congr_ae
    filter_upwards [hi] with x hx
    simp [hx]
  have he := tendsto_nhds_unique tendsto_const_nhds ht
  have hn := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg _) h.limit.abs).mp he
  filter_upwards [hn] with x hx
  exact abs_eq_zero.mp hx

section Weak

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m : Measure V}
  [Measure.IsAddHaarMeasure m] {K : Set V}

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [m.IsAddHaarMeasure] in
private theorem whole_integrable {u ψ : V → ℝ} (hK : IsCompact K)
    (hu : IntegrableOn u K m) (hp : Continuous ψ)
    (supp : ∀ x ∉ K, ψ x = 0) :
    Integrable (fun x => u x * ψ x) m := by
  obtain ⟨M, hb⟩ := hK.exists_bound_of_continuousOn hp.continuousOn
  have bound : ∀ᵐ x ∂m.restrict K, ‖ψ x‖ ≤ M := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hb _ hx
  have hi : IntegrableOn (fun x => u x * ψ x) K m := hu.mul_bdd hp.aestronglyMeasurable bound
  exact hi.integrable_of_forall_notMem_eq_zero fun x hx => by simp [supp x hx]

/-- Identification of a derivative in the limit. No term at an interior
front is omitted. Tests supported across the front are allowed. -/
theorem weak_derivative {u : ι → V → ℝ} {U v : V → ℝ}
    (a : V) (hK : IsCompact K)
    (h : StrongL1 l (m.restrict K) u U)
    (hv : StrongL1 l (m.restrict K) (fun i x => fderiv ℝ (u i) x a) v)
    (hc : ∀ᶠ i in l, ∀ x ∈ K, DifferentiableAt ℝ (u i) x)
    {ψ : V → ℝ} (hψ : ContDiff ℝ 1 ψ) (hs : tsupport ψ ⊆ K)
    [NeBot l] :
    (∫ x in K, U x * fderiv ℝ ψ x a ∂m) = -(∫ x in K, v x * ψ x ∂m) := by
  have hψ' : Continuous (fun x => fderiv ℝ ψ x a) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hz : ∀ x ∉ K, ψ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)
  have hz' : ∀ x ∉ K, fderiv ℝ ψ x a = 0 := by
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (mt (@hs x) hx)]
    rfl
  refine tendsto_nhds_unique_of_eventuallyEq (h.mul_test hK hψ').tendsto
    (hv.mul_test hK hψ.continuous).tendsto.neg ?_
  filter_upwards [hc, h.approx, hv.approx] with i hi hu hd
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hz' x hx]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hz x hx])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (whole_integrable hK hd hψ.continuous hz) (whole_integrable hK hu hψ' hz')
    (whole_integrable hK hu hψ.continuous hz) (fun x hx => hi x (hs hx))
    (fun x _ => (hψ.differentiable (by simp)) x)

end Weak
end StrongL1
end Vacuum
