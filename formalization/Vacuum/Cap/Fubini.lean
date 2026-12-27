module

public import Vacuum.Cap.CurrentControl

/-! Fubini for positive sheets with their moving endpoint v/5.
The Euclidean integral is on actual coordinate volume and the
two angles are independent of v. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Spherical Calc Round Filter Set MeasureTheory

def working := RatioBand.strip 0 (1/5)
def rangeV := Icc (1:ℝ) 2
def extend (f : Vec → ℝ) (p : Slices) :=
  working.indicator f (rayMap.symm p)

def mass (f : Vec → ℝ) (v : ℝ) := ∫ p : ℝ × Point, extend f (v,p)

theorem working_compact : IsCompact working := RatioBand.compact _ _

theorem working_measurable : MeasurableSet working := working_compact.measurableSet

theorem work_iff {u v : ℝ} {z : Point} :
    place u v z ∈ working ↔ v ∈ rangeV ∧ u ∈ Icc 0 (v/5) ∧ z ∈ disk := by
  rw [working,RatioBand.strip_iff]
  change (v ∈ rangeV ∧ u / v ∈ Icc (0:ℝ) (1/5) ∧
    z 0 ∈ Icc (-1:ℝ) 1 ∧ z 1 ∈ Icc (-1:ℝ) 1) ↔ _
  apply and_congr_right
  intro hv
  have hp := zero_lt_one.trans_le hv.1
  constructor
  · rintro ⟨hu,h₀,h₁⟩
    refine ⟨⟨by linarith only [(le_div_iff₀ hp).mp hu.1],?_⟩,?_,?_⟩
    · linarith only [(div_le_iff₀ hp).mp hu.2]
    · intro i
      fin_cases i
      exact h₀.1
      exact h₁.1
    · intro i
      fin_cases i
      exact h₀.2
      exact h₁.2
  · rintro ⟨hu,hz⟩
    exact ⟨⟨div_nonneg hu.1 hp.le,(div_le_iff₀ hp).mpr (by linarith only [hu.2])⟩,
      ⟨hz.1 0,hz.2 0⟩,hz.1 1,hz.2 1⟩

theorem extend_eq (f : Vec → ℝ) (v : ℝ) (p : ℝ × Point) :
    extend f (v,p) = working.indicator f (place p.1 v p.2) := by
  obtain ⟨u,z⟩ := p
  rw [extend,rayMap_symm]
  rfl

theorem extend_off (f : Vec → ℝ) {v : ℝ} (hv : v ∉ rangeV) :
    (fun p => extend f (v,p)) = 0 := by
  funext p
  rw [extend_eq,indicator_of_notMem (fun h => hv (work_iff.mp h).1)]
  rfl

namespace Sheet

def closed (S : Sheet) := Icc (0:ℝ) (S.v/5) ×ˢ disk

theorem closed_measurable (S : Sheet) : MeasurableSet S.closed :=
  measurableSet_Icc.prod disk_measurable

theorem closed_measure (S : Sheet) : S.measure = volume.restrict S.closed := by
  rw [closed,Measure.volume_eq_prod,← Measure.prod_restrict,← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rfl

theorem section_eq (S : Sheet) (f : Vec → ℝ) :
    (fun p => extend f (S.v,p)) = S.closed.indicator (f ∘ S.position) := by
  funext p
  have hh : place p.1 S.v p.2 ∈ working ↔ p ∈ S.closed :=
    work_iff.trans (and_iff_right S.scale)
  rw [extend_eq]
  by_cases hp : p ∈ S.closed
  · rw [indicator_of_mem hp,indicator_of_mem (hh.mpr hp)]
    rfl
  rw [indicator_of_notMem hp,indicator_of_notMem (mt hh.mp hp)]

theorem section_iff (S : Sheet) (f : Vec → ℝ) :
    Integrable (fun p => extend f (S.v,p)) ↔ S.finite f := by
  rw [section_eq,integrable_indicator_iff S.closed_measurable,finite,S.closed_measure]
  rfl

theorem total_eq (S : Sheet) (f : Vec → ℝ) : mass f S.v = S.total f := by
  rw [mass,section_eq,integral_indicator S.closed_measurable,total,S.closed_measure]
  rfl

end Sheet

variable {f g : Vec → ℝ}

theorem extended_iff (f : Vec → ℝ) :
    Integrable (extend f) (volume.prod volume) ↔ IntegrableOn f working := by
  have hp := rayMap_preserving.symm rayMap
  rw [← integrable_indicator_iff working_measurable,← hp.integrable_comp_emb
    rayMap.symm.measurableEmbedding,Measure.volume_eq_prod ℝ (ℝ × Point)]
  rfl

theorem extended_integral (f : Vec → ℝ) :
    (∫ p, extend f p ∂volume.prod volume) = boxIntegral 0 (1/5) f := by
  have hp := rayMap_preserving.symm rayMap
  change _ = ∫ x in working, f x
  rw [← integral_indicator working_measurable,← hp.integral_comp',
    Measure.volume_eq_prod ℝ (ℝ × Point)]
  rfl

theorem extended_nonneg (hf : ∀ x, 0 ≤ f x) (p : Slices) : 0 ≤ extend f p :=
  indicator_nonneg (fun x _ => hf x) _

theorem finite_fubini (h : IntegrableOn f working) :
    Integrable (mass f) ∧ (∫ v, mass f v) = boxIntegral 0 (1/5) f ∧
      ∀ᵐ v : ℝ, ∀ hv, Sheet.finite ⟨v,hv⟩ f := by
  have hi := (extended_iff f).mpr h
  refine ⟨hi.integral_prod_left,(integral_prod _ hi).symm.trans (extended_integral f),?_⟩
  filter_upwards [hi.prod_right_ae] with v hv
  exact fun h => ((Sheet.mk v h).section_iff f).mp hv

theorem extend_measurable (h : ∀ x ∈ working, x 0 ≠ 0 → ContinuousAt f x) :
    AEStronglyMeasurable (extend f) (volume.prod volume) := by
  let U := working ∩ {x | x 0 ≠ 0}
  have hm : MeasurableSet U := working_measurable.inter
    (isOpen_ne_fun (continuous_apply 0) continuous_const).measurableSet
  have hc : ContinuousOn f U :=
    fun x hx => (h x hx.1 hx.2).continuousWithinAt
  have hi : AEStronglyMeasurable (working.indicator f) volume := by
    have he : AEStronglyMeasurable (U.indicator f) volume :=
      (aestronglyMeasurable_indicator_iff hm).mpr (hc.aestronglyMeasurable hm)
    apply he.congr
    filter_upwards [Wedge.away 0 0] with x hx
    by_cases hw : x ∈ working
    · rw [indicator_of_mem (show x ∈ U from ⟨hw,hx⟩),indicator_of_mem hw]
    rw [indicator_of_notMem (show x ∉ U from fun hu => hw hu.1),indicator_of_notMem hw]
  have ht := hi.comp_quasiMeasurePreserving
    (rayMap_preserving.symm rayMap).quasiMeasurePreserving
  rw [Measure.volume_eq_prod ℝ (ℝ × Point)] at ht
  exact ht

theorem fubini_bound (hc : ∀ x ∈ working, x 0 ≠ 0 → ContinuousAt f x) (hn : ∀ x, 0 ≤ f x)
    {G : ℝ → ℝ} (hi : Integrable G) (hp : ∀ v, 0 ≤ G v)
    (hh : ∀ᵐ v : ℝ, ∀ hv, let S : Sheet := ⟨v,hv⟩
       S.finite f ∧ S.total f ≤ G v) :
    IntegrableOn f working ∧ boxIntegral 0 (1/5) f ≤ ∫ v, G v := by
  rw [← extended_iff,← extended_integral]
  apply integral_prod_bound (extend_measurable hc) (extended_nonneg hn) hi
  filter_upwards [hh] with v h
  by_cases hv : v ∈ rangeV
  · let S : Sheet := ⟨v,hv⟩
    obtain ⟨hh,he⟩ := h hv
    exact ⟨(S.section_iff _).mpr hh,(S.total_eq _).trans_le he⟩
  rw [extend_off f hv]
  exact ⟨integrable_zero _ _ _,by simpa using hp v⟩

theorem mass_nonneg (hf : ∀ x, 0 ≤ f x) (v : ℝ) : 0 ≤ mass f v :=
  integral_nonneg (fun p => extended_nonneg hf (v,p))

theorem pair_bound {F G : Vec → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x ∈ working, x 0 ≠ 0 → ContinuousAt f x)
    (hg : ∀ x ∈ working, x 0 ≠ 0 → ContinuousAt g x)
    (hn : ∀ x, 0 ≤ f x) (hp : ∀ x, 0 ≤ g x)
    (hF : IntegrableOn F working) (hG : IntegrableOn G working)
    (hnF : ∀ x, 0 ≤ F x) (hnG : ∀ x, 0 ≤ G x)
    (hh : ∀ᵐ v : ℝ, ∀ hv, let S : Sheet := ⟨v,hv⟩
       S.finite f ∧ S.finite g ∧ S.pair f g ≤ c*S.pair F G) :
    IntegrableOn f working ∧ IntegrableOn g working ∧
      pairIntegral 0 (1/5) f g ≤ c * pairIntegral 0 (1/5) F G := by
  obtain ⟨hiF,heF,_⟩ := finite_fubini hF
  obtain ⟨hiG,heG,_⟩ := finite_fubini hG
  have hi := (hiF.add hiG).const_mul c
  have hy (v : ℝ) := mul_nonneg hc (add_nonneg (mass_nonneg hnF v) (mass_nonneg hnG v))
  have hi₁ : IntegrableOn f working := by
    refine (fubini_bound hf hn hi hy ?_).1
    filter_upwards [hh] with v h
    intro hv S
    obtain ⟨hl,_,hb⟩ := h hv
    exact ⟨hl,((le_add_of_nonneg_right (S.total_nonneg _ hp)).trans hb).trans_eq
      (by rw [Sheet.pair,← S.total_eq,← S.total_eq];rfl)⟩

  have hi₂ : IntegrableOn g working := by
    refine (fubini_bound hg hp hi hy ?_).1
    filter_upwards [hh] with v h
    intro hv S
    obtain ⟨_,hr,hb⟩ := h hv
    exact ⟨hr,((le_add_of_nonneg_left (S.total_nonneg _ hn)).trans hb).trans_eq
      (by rw [Sheet.pair,← S.total_eq,← S.total_eq];rfl)⟩
  have he : boxIntegral 0 (1/5) (f+g) ≤ (∫ v, c * (mass F v + mass G v)) := by
    refine (fubini_bound (f:=f+g) (fun x hx hu => (hf x hx hu).add (hg x hx hu))
      (fun x => add_nonneg (hn x) (hp x)) hi hy ?_).2
    filter_upwards [hh] with v h
    intro hv S
    obtain ⟨hl,hr,hb⟩ := h hv
    exact ⟨hl.plus hr,(hl.add hr).trans_le (hb.trans_eq
      (by rw [Sheet.pair,← S.total_eq,← S.total_eq];rfl))⟩
  rw [integral_const_mul,integral_add hiF hiG,heF,heG] at he
  have hj : boxIntegral 0 (1/5) (f+g) = pairIntegral 0 (1/5) f g :=
    integral_add hi₁ hi₂
  exact ⟨hi₁,hi₂,hj.symm.trans_le he⟩

end Vacuum.Cap.Comparison
