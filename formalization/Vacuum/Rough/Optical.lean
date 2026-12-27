module

public import Vacuum.Optical.Convergence
public import Vacuum.Analysis.SquareDivergence

/-!
# Joint measurability and concentration on compact marked bands

No separate measurability of the limiting curvature or regularity of
its exceptional graph is needed. Continuous optical first jets give a
jointly measurable second derivative in the affine direction.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Matrix.Norms.Frobenius
namespace Vacuum.Optical
open Geometry

variable {D ι : Type*} [TopologicalSpace D] {q : D → Ray} {Q : ι → D → Ray}
    {l : Filter ι}

def curvature (q : D → Ray) (p : ℝ × D) := markedCurvature (q p.2).G p.1

namespace Family

def extension (q : D → Ray) (p : ℝ × D) : CutJet := (q p.2).jet (compact (max 0 p.1))
def extendedShear (q : D → Ray) (p : ℝ × D) :=
  ((1 - (extension q p).1)^2) • (extension q p).shearField

variable (h : Family q)
include h

theorem extend_cont : Continuous (extension q) := by
  have hu : Continuous (fun p : ℝ × D => compact (max 0 p.1)) := by
    unfold compact
    have hc : Continuous (fun p : ℝ × D => max 0 p.1) := continuous_const.max continuous_fst
    exact hc.div (continuous_const.add hc) fun p => (add_pos_of_pos_of_nonneg
      zero_lt_one (le_max_left _ _)).ne'
  exact h.continuous.comp_continuous (continuous_snd.prodMk hu)
    (fun _ => mem_cyl _ (compact_nonneg (le_max_left _ _)))

theorem extended_cont : Continuous (extendedShear q) :=
  ((continuous_const.sub h.extend_cont.fst).pow 2).smul
    (CutJet.shear_cont.comp h.extend_cont)

theorem extended_eq (ξ : D) {s : ℝ} (hs : 0 < s) :
    extendedShear q (s,ξ) = cutShear (q ξ).G s := by
  rw [(h.regular ξ).shear_eq hs,(h.regular ξ).shear_jet (compact_mem hs)]
  simp only [extendedShear,extension,max_eq_right hs.le,Ray.jet]

variable [MeasurableSpace D] [OpensMeasurableSpace D] [SecondCountableTopology D]

omit h [SecondCountableTopology D] in
private theorem param {f : D → ℝ → ℝ} (hc : Continuous (Function.uncurry f)) :
    Measurable (fun p : ℝ × D => deriv (f p.2) p.1) := by
  have hh : Measurable (fun p : D × ℝ => deriv (f p.1) p.2) :=
    measurable_deriv_with_param (f := f) hc
  exact hh.comp (measurable_swap (α := ℝ) (β := D))

omit [SecondCountableTopology D] in
theorem derivative_meas :
    StronglyMeasurable (fun p : ℝ × D => sdiff (fun s => extendedShear q (s,p.2)) p.1) := by
  have hm : Measurable (fun (p : ℝ × D) i j =>
      deriv (fun s => extendedShear q (s,p.2) i j) p.1) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    have hc : Continuous (Function.uncurry (fun (ξ : D) s => extendedShear q (s,ξ) i j)) :=
      (h.extended_cont.comp continuous_swap).matrix_elem i j
    exact param (f := fun (ξ : D) s => extendedShear q (s,ξ) i j) hc
  have hc : Continuous (Matrix.of : (Fin 2 → Fin 2 → ℝ) → Screen) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  exact hc.comp_stronglyMeasurable hm.stronglyMeasurable

theorem curvature_meas {ν : Measure (ℝ × D)} (hs : ∀ᵐ p ∂ν, 0 < p.1) :
    AEStronglyMeasurable (curvature q) ν := by
  let : TopologicalSpace.PseudoMetrizableSpace Screen :=
    (inferInstance : TopologicalSpace.PseudoMetrizableSpace (Fin 2 → Fin 2 → ℝ))
  have hr : Measurable (fun p => 2 * ((extension q p).speed /
      (p.1 * (extension q p).2.1.1))) :=
    measurable_const.mul ((CutJet.speed_cont.comp h.extend_cont).measurable.div
      (measurable_fst.mul h.extend_cont.snd.fst.fst.measurable))
  have ht := h.derivative_meas.neg.sub (hr.stronglyMeasurable.smul
    h.extended_cont.stronglyMeasurable)
  apply ht.aestronglyMeasurable.congr
  filter_upwards [hs] with p hp
  have he : (fun s => extendedShear q (s,p.2)) =ᶠ[𝓝 p.1] cutShear (q p.2).G :=
    (lt_mem_nhds hp).mono fun s hs => h.extended_eq _ hs
  have hd : sdiff (fun s => extendedShear q (s,p.2)) p.1 =
      sdiff (cutShear (q p.2).G) p.1 := by
    ext i j
    exact (he.fun_comp fun m : Screen => m i j).deriv_eq
  change -sdiff (fun s => extendedShear q (s,p.2)) p.1 -
    (2 * ((extension q p).speed / (p.1 * (extension q p).2.1.1))) • extendedShear q p = _
  simp only [hd,curvature,markedCurvature,
    (h.regular p.2).factor _ hp,he.self_of_nhds,
    ((h.regular p.2).area_deriv hp).deriv,extension,max_eq_right hp.le]
  rfl

end Family

variable [MeasurableSpace D] [OpensMeasurableSpace D] [SecondCountableTopology D]
    {μ : Measure D} [IsFiniteMeasure μ] {K : Set (ℝ × D)}

theorem joint_error {r : D → Ray} (hr : Family r) (hq : Family q) {δ : ℝ}
    (he : ∀ ξ, IntegrableOn ((r ξ).tidalError (q ξ)) (Ioi 0) ∧
      (∫ s in Ioi 0, (r ξ).tidalError (q ξ) s) < δ) :
    let ν := (volume.restrict (Ioi (0:ℝ))).prod μ
    let u := fun p => p.1 * ‖curvature r p - curvature q p‖
    Integrable u ν ∧ (∫ p, u p ∂ν) ≤ δ*μ.real univ := by
  let ν := (volume.restrict (Ioi (0:ℝ))).prod μ
  let u := fun p : ℝ × D => p.1*‖curvature r p-curvature q p‖
  have hs : ∀ᵐ p ∂ν, 0 < p.1 := by
    unfold ν
    rw [← Measure.restrict_univ (μ := μ),Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)).mono fun _ hp => hp.1
  have hm : AEStronglyMeasurable u ν :=
    measurable_fst.aestronglyMeasurable.mul
      ((hr.curvature_meas hs).sub (hq.curvature_meas hs)).norm
  have hh : ∀ᵐ ξ ∂μ, IntegrableOn (fun s => |u (s,ξ)|) (Ioi 0) ∧
      (∫ s in Ioi 0, |u (s,ξ)|) < δ := by
    apply Eventually.of_forall
    intro ξ
    have eq : (fun s => |u (s,ξ)|) =ᵐ[volume.restrict (Ioi 0)] (r ξ).tidalError (q ξ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s h
      exact abs_of_nonneg (mul_nonneg (le_of_lt h) (norm_nonneg _))
    rw [integral_congr_ae eq]
    exact ⟨(he ξ).1.congr eq.symm,(he ξ).2⟩
  obtain ⟨hi,hb⟩ := StrongL1.fibre_bound hm hh
  refine ⟨hi,le_trans ?_ hb⟩
  rw [Real.norm_eq_abs]
  exact le_trans (integral_mono hi hi.abs (fun _ => le_abs_self _)) (le_abs_self _)

variable [CompactSpace D] [T2Space D] [NeBot l] {σ : ℝ}

theorem Convergence.local_L1 (h : Convergence l Q q) (t : Tube l Q q σ)
    (hs : ∀ᶠ i in l, ContinuousOn (seconds (Q i)) (cyl D))
    (hk : IsCompact K) (hp : ∀ p ∈ K, 0 < p.1) :
    ∀ ε > (0:ℝ), ∀ᶠ i in l,
      IntegrableOn (fun p => ‖curvature (Q i) p - curvature q p‖) K (volume.prod μ) ∧
      (∫ p in K, ‖curvature (Q i) p - curvature q p‖ ∂volume.prod μ) < ε := by
  intro ε hε
  obtain ⟨a,ha,hmin⟩ := hk.exists_forall_le' continuous_fst.continuousOn hp
  let ν := (volume.restrict (Ioi (0:ℝ))).prod μ
  have hν : (volume.prod μ).restrict K ≤ ν := by
    unfold ν
    rw [← Measure.restrict_univ (μ := μ),Measure.prod_restrict,Measure.restrict_univ]
    exact Measure.restrict_mono (s:=K) (s':=Ioi (0:ℝ) ×ˢ (univ : Set D)) (fun p hpk => ⟨hp p hpk,mem_univ _⟩) le_rfl
  have hνp : ∀ᵐ p ∂ν, 0 < p.1 := by
    unfold ν
    rw [← Measure.restrict_univ (μ := μ),Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)).mono fun _ hx => hx.1
  let δ := ε*a/(μ.real univ + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hb : δ*μ.real univ/a < ε := by
    rw [div_lt_iff₀ ha]
    have he : δ * (μ.real univ+1) = ε*a :=
      div_mul_cancel₀ _ (by positivity : μ.real univ + 1 ≠ 0)
    linarith
  filter_upwards [h.approx,h.tidal t hs hd] with i hi he
  let e (p : ℝ × D) := ‖curvature (Q i) p - curvature q p‖
  obtain ⟨hu,hle⟩ := joint_error (μ := μ) hi h.limit he
  have h₁ := (hu.div_const a).mono_measure hν
  have hm := (hi.curvature_meas hνp).sub (h.limit.curvature_meas hνp)
  have hd' : ∀ᵐ p ∂(volume.prod μ).restrict K, ‖e p‖ ≤ p.1*e p/a := by
    filter_upwards [ae_restrict_mem hk.measurableSet] with p hpk
    have hn : 0 ≤ e p := norm_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg hn,le_div_iff₀ ha,mul_comm]
    exact mul_le_mul_of_nonneg_right (hmin p hpk) hn
  have hi' := h₁.mono' (hm.norm.mono_measure hν) hd'
  refine ⟨hi',(integral_mono_ae hi' h₁
    (hd'.mono fun p ht => (Real.le_norm_self _).trans ht)).trans_lt ?_⟩
  have hn : ∀ᵐ p ∂ν, 0 ≤ p.1*e p/a :=
    hνp.mono fun p hx => div_nonneg (mul_nonneg hx.le (norm_nonneg _)) ha.le
  refine lt_of_le_of_lt (integral_mono_measure hν hn (hu.div_const a)) ?_
  rw [integral_div]
  exact (div_le_div_of_nonneg_right hle ha.le).trans_lt hb

omit [T2Space D] [MeasurableSpace D] [OpensMeasurableSpace D] [SecondCountableTopology D] in
theorem Family.density_bound (h : Family q) (hs : ContinuousOn (seconds q) (cyl D)) :
    ∃ H : ℝ, ∀ ξ u, u ∈ Ioo (0:ℝ) 1 → ‖(q ξ).density u‖ ≤ H := by
  have hm := CutJet.multiplier_cont.comp_continuousOn h.continuous
  have hr : ContinuousOn (CutJet.regularTerm ∘ jets q) (cyl D) := fun p hp =>
    (CutJet.regular_cont (p := jets q p)
      (h.positive _ _ hp.2)).comp_continuousWithinAt (h.continuous p hp)
  obtain ⟨H,hh⟩ := (cyl_compact D).exists_bound_of_continuousOn ((hm.mul hs).add hr)
  refine ⟨H,fun ξ u hu => ?_⟩
  rw [(h.regular ξ).density_jet hu]
  exact hh (ξ,u) (mem_cyl ξ (Ioo_subset_Icc_self hu))

omit [T2Space D] [CompactSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
    [SecondCountableTopology D] in
theorem ray_square {r : Ray} {H : ℝ} (h : r.Regular)
    (hc : ContinuousOn r.jet (Ioo 0 1))
    (hb : ∀ u ∈ Ioo (0:ℝ) 1, ‖r.density u‖ ≤ H) :
    IntegrableOn (fun s => s^2 * ‖markedCurvature r.G s‖^2) (Ioi 0) ∧
    (∫ s in Ioi 0, s^2 * ‖markedCurvature r.G s‖^2) ≤ H^2 := by
  let v (u : ℝ) := (1-u)^2 * ‖r.density u‖^2
  have hv : AEStronglyMeasurable v (volume.restrict (Ioo 0 1)) :=
    ((continuous_const.sub continuous_id).pow 2).measurable.aestronglyMeasurable.mul
      ((Ray.density_meas h hc).norm.pow 2)
  have he : ∀ᵐ u ∂volume.restrict (Ioo 0 1),
      jac u * ((affine u)^2 * ‖markedCurvature r.G (affine u)‖^2) = v u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,h.curvature_eq] with u hu hd
    unfold v
    have ha := sub_pos.mpr hu.2
    rw [← hd,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,jac]
    field_simp
  have hm : ∀ᵐ u ∂volume.restrict (Ioo 0 1), ‖v u‖ ≤ H^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    dsimp [v]
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hu.1,hu.2])).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hb u hu) 2)
  have hi : IntegrableOn v (Ioo 0 1) := (unit_const _).mono' hv hm
  obtain ⟨hi',h₀⟩ := pull (f := fun s => s^2 * ‖markedCurvature r.G s‖^2) he hi
  refine ⟨hi',h₀.trans_le ?_⟩
  exact (integral_mono_ae hi (unit_const _) (hm.mono fun p ht =>
    (Real.le_norm_self _).trans ht)).trans_eq (unit_const_eq _)

theorem Family.finite_square (h : Family q) (hs : ContinuousOn (seconds q) (cyl D))
    (hk : IsCompact K) (hp : ∀ p ∈ K, 0 < p.1) :
    IntegrableOn (fun p => ‖curvature q p‖^2) K (volume.prod μ) := by
  obtain ⟨a,ha,hmin⟩ := hk.exists_forall_le' continuous_fst.continuousOn hp
  let ν := (volume.restrict (Ioi (0:ℝ))).prod μ
  let g (p : ℝ × D) := p.1^2 * ‖curvature q p‖^2
  have hν : (volume.prod μ).restrict K ≤ ν := by
    unfold ν
    rw [← Measure.restrict_univ (μ := μ),Measure.prod_restrict,Measure.restrict_univ]
    exact Measure.restrict_mono (s:=K) (s':=Ioi (0:ℝ) ×ˢ (univ : Set D))
      (fun p hpk => ⟨hp p hpk,mem_univ _⟩) le_rfl
  have hνp : ∀ᵐ p ∂ν, 0 < p.1 := by
    unfold ν
    rw [← Measure.restrict_univ (μ := μ),Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)).mono fun _ hx => hx.1
  have hm := h.curvature_meas hνp
  have hg : AEStronglyMeasurable g ν :=
    (measurable_fst.pow_const (2:ℕ)).aestronglyMeasurable.mul (hm.norm.pow 2)
  obtain ⟨H,hH⟩ := h.density_bound hs
  have hi : Integrable g ν := by
    refine (StrongL1.fibre_bound (ε := H^2+1) hg (.of_forall fun ξ => ?_)).1
    have hq := ray_square (h.regular ξ) (h.open_cont ξ) (hH ξ)
    have he : (fun t => |g (t,ξ)|) = fun s => s^2 * ‖markedCurvature (q ξ).G s‖^2 :=
      funext fun _ => abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [he]
    exact ⟨hq.1,hq.2.trans_lt (lt_add_one _)⟩
  refine ((hi.div_const (a^2)).mono_measure hν).mono'
    ((hm.norm.pow 2).mono_measure hν) ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with p hpk
  dsimp [g]
  rw [abs_of_nonneg (sq_nonneg _),le_div_iff₀ (sq_pos_of_pos ha),mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le (hmin p hpk) _) (sq_nonneg _)

theorem Convergence.blowup (h : Convergence l Q q) (t : Tube l Q q σ)
    (hs : ∀ᶠ i in l, ContinuousOn (seconds (Q i)) (cyl D))
    (hk : IsCompact K) (hp : ∀ p ∈ K, 0 < p.1)
    (hdiv : ¬ IntegrableOn (fun p => ‖curvature q p‖^2) K (volume.prod μ)) :
    Tendsto (fun i => ∫ p in K, ‖curvature (Q i) p‖^2 ∂volume.prod μ) l atTop := by
  have : IsFiniteMeasure ((volume.prod μ).restrict K) :=
    ⟨by simpa using hk.measure_lt_top (μ := volume.prod μ)⟩
  exact Concentration.square_diverges (h.limit.curvature_meas
    ((ae_restrict_mem hk.measurableSet).mono hp)) hdiv
    ((h.approx.and hs).mono fun _ hi => hi.1.finite_square hi.2 hk hp)
    (h.local_L1 t hs hk hp)

end Vacuum.Optical
