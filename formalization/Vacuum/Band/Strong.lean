module

public import Vacuum.Band.GraphLimit

/-!
# Strong convergence on product charts

The limit has an integrable power because one regular member of the
family does and the difference is integrable. The integrals used to
state convergence are thus genuine even for an unbounded limit.
-/

@[expose] public section
noncomputable section

open Set Filter Metric Topology MeasureTheory

namespace Vacuum.Band

variable {ι B V : Type*} [MeasurableSpace B] [NormedAddCommGroup V]

structure StrongLp (l : Filter ι) (μ : Measure B) (p : ℝ)
    (G : ι → B → V) (g : B → V) : Prop where
  approx : ∀ᶠ i in l, MemLp (G i) (.ofReal p) μ
  limit : MemLp g (.ofReal p) μ
  convergence : Tendsto (fun i => ∫ x, ‖G i x - g x‖ ^ p ∂μ) l (𝓝 0)

variable {l : Filter ι} {μ : Measure B} {p : ℝ} {G : ι → B → V} {g : B → V}

theorem memLp_power (hp : 0 < p) (hm : AEStronglyMeasurable g μ) :
    MemLp g (.ofReal p) μ ↔ Integrable (fun x => ‖g x‖ ^ p) μ := by
  have h := integrable_norm_rpow_iff (p := .ofReal p) hm
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rwa [ENNReal.toReal_ofReal hp.le,iff_comm] at h

theorem StrongLp.from_integrals [NeBot l] (hp : 0 < p)
    (ha : ∀ᶠ i in l, MemLp (G i) (.ofReal p) μ) (hm : AEStronglyMeasurable g μ)
    {C : ℝ} (h : ∀ ε > (0 : ℝ), ∀ᶠ i in l,
      Integrable (fun x => ‖G i x - g x‖ ^ p) μ ∧
      ‖∫ x, ‖G i x - g x‖ ^ p ∂μ‖ ≤ ε * C) :
    StrongLp l μ p G g := by
  refine ⟨ha,?_,?_⟩
  · obtain ⟨i,hi,hd,_⟩ := (ha.and (h 1 zero_lt_one)).exists
    have hD : MemLp (G i - g) (.ofReal p) μ :=
      (memLp_power hp (hi.aestronglyMeasurable.sub hm)).mpr hd
    simpa only [sub_sub_cancel] using hi.sub hD
  · rw [Metric.tendsto_nhds]
    intro ε he
    have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have ht' := ht.mul_const C
    rw [zero_mul] at ht'
    have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    obtain ⟨δ,hd,hh⟩ := (hpos.and (ht'.eventually (eventually_lt_nhds he))).exists
    filter_upwards [h _ hd] with i hi
    rw [dist_zero_right]
    exact hi.2.trans_lt hh


theorem memLp_compact [TopologicalSpace B] [SecondCountableTopology B] [T2Space B] [OpensMeasurableSpace B]
    [IsFiniteMeasureOnCompacts μ] {S : Set B} (hp : 0 < p) (hS : IsCompact S)
    (hc : ContinuousOn g S) : MemLp g (.ofReal p) (μ.restrict S) := by
  apply (memLp_power hp (hc.aestronglyMeasurable hS.measurableSet)).mpr
  exact (hc.norm.rpow_const (fun _ _ => .inr hp.le)).integrableOn_compact hS

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set X} {A L σ : ℝ} {c : X → ℝ} {d : ι → X → ℝ}
  {F : ℝ × X → E} {J : ι → ℝ × X → E}
  {ν : Measure X} [ν.IsAddHaarMeasure] [SFinite ν]

abbrev chart (ν : Measure X) (K : Set X) :=
  ((volume : Measure ℝ).prod ν).restrict (cylinder K)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem StrongLp.of_rays [NeBot l] (hk : IsCompact K)
    (hJ : ∀ᶠ i in l, ContinuousOn (J i) (cylinder K))
    (hf : AEStronglyMeasurable F (chart ν K)) (hp : 0 < p)
    (hr : MovingCut.RayLimit l (Icc 0 1) p
      (fun i (x : ↥K) t => J i (t,x.val))
      (fun (x : ↥K) t => F (t,x.val))) :
    StrongLp l (chart ν K) p J F := by
  let : IsFiniteMeasure (ν.restrict K) := ⟨by simpa using hk.measure_lt_top (μ := ν)⟩
  apply StrongLp.from_integrals hp
    (hJ.mono fun _ hi => memLp_compact hp (isCompact_Icc.prod hk) hi)
    hf (C := (ν.restrict K).real univ)
  intro ε he
  filter_upwards [hr ε he,hJ] with i hi hᵢ
  let u := fun z => ‖J i z - F z‖ ^ p
  have hu : AEStronglyMeasurable u (chart ν K) :=
    ((hᵢ.aestronglyMeasurable (isCompact_Icc.prod hk).measurableSet).sub hf).norm.aemeasurable.pow_const p |>.aestronglyMeasurable
  have ha : ∀ x, |u x| = u x := fun x => abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
  change Integrable u (chart ν K) ∧ ‖∫ z, u z ∂chart ν K‖ ≤ _
  unfold chart cylinder at hu ⊢
  rw [← Measure.prod_restrict] at hu ⊢
  have aux : ∀ᵐ x ∂ν.restrict K,
      Integrable (fun t => |u (t,x)|) (volume.restrict (Icc 0 1)) ∧
      (∫ t in Icc 0 1, |u (t,x)|) < ε := by
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    simp only [ha]
    exact hi ⟨x,hx⟩
  simpa only [ha] using StrongL1.fibre_bound hu aux

theorem GraphLimit.joint [NeBot l] (h : GraphLimit l K A L σ d c J F)
    (hp : 1 ≤ p) (hσ : 0 < 1 - p * (1 - σ)) :
    StrongLp l (chart ν K) p (fun i => fderiv ℝ (J i)) (fderiv ℝ F) := by
  exact StrongLp.of_rays h.compact h.regular (measurable_fderiv ℝ F).aestronglyMeasurable
    (zero_lt_one.trans_le hp) (h.rays hp hσ)

theorem StrongLp.component [NormedSpace ℝ V]
    (h : StrongLp l μ 1 G g) (e : V →L[ℝ] ℝ) :
    StrongL1 l μ (fun i z => e (G i z)) (fun z => e (g z)) := by
  have hav : ∀ᶠ i in l, Integrable (G i) μ := by
    simpa only [ENNReal.ofReal_one,memLp_one_iff_integrable] using h.approx
  have hgv : Integrable g μ := by
    simpa only [ENNReal.ofReal_one,memLp_one_iff_integrable] using h.limit
  have hv : Tendsto (fun i => ∫ x, ‖G i x - g x‖ ∂μ) l (𝓝 0) := by
    simpa only [Real.rpow_one] using h.convergence
  have ht := hv.const_mul ‖e‖
  rw [mul_zero] at ht
  refine ⟨hav.mono fun _ hi => e.integrable_comp hi,e.integrable_comp hgv,?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [hav] with i hi
  rw [← integral_const_mul]
  refine integral_mono (((e.integrable_comp hi).sub
    (e.integrable_comp hgv)).abs) ((hi.sub hgv).norm.const_mul ‖e‖) ?_
  intro x
  change |e (G i x) - e (g x)| ≤ ‖e‖ * ‖G i x - g x‖
  rw [← map_sub]
  exact e.le_opNorm _

end Vacuum.Band
