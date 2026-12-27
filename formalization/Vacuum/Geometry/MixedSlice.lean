module

public import Vacuum.Geometry.SobolevRatio
public import Vacuum.Geometry.MixedArithmetic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-!
An actual mixed norm controls the integral on every regular cut,
including endpoints and moving graphs that are constant in angle.
This uses continuity only in a closed substrip, so singular weights
away from the cut do not affect the argument.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open MeasureTheory Filter Set Calc

variable {F G : Vec → ℝ} {S : Set Vec} {a b u v A : ℝ}

theorem slice_regular (hf : ∀ t ∈ Icc a b, ∀ z ∈ disk, ContinuousAt F (place t v z)) :
    ContinuousOn (fun t => slice t v F) (Icc a b) := by
  have hp : Continuous (fun x : ℝ × Point => place x.1 v x.2) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [place] <;> fun_prop
  have hh : ContinuousOn (fun x : ℝ × Point => F (place x.1 v x.2)) (Icc a b ×ˢ disk) :=
    fun x hx => ((hf _ hx.1 _ hx.2).comp
      (f:=fun y : ℝ × Point => place y.1 v y.2) hp.continuousAt).continuousWithinAt
  have ht : IsCompact (Icc a b ×ˢ disk) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := ht.exists_bound_of_continuousOn hh
  apply continuousOn_of_dominated (F:=fun t z => F (place t v z)) (bound:=fun _ => C)
  · intro t h
    exact (hh.comp (f:=fun z => (t,z)) (by fun_prop) (fun _ hz => ⟨h,hz⟩)).aestronglyMeasurable
      disk_measurable
  · intro t ht'
    exact (ae_restrict_mem disk_measurable).mono fun z hz => hC (t,z) ⟨ht',hz⟩
  · exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  exact (ae_restrict_mem disk_measurable).mono fun z hz =>
    hh.comp (f:=fun t => (t,z)) (by fun_prop) (fun _ h => ⟨h,hz⟩)

theorem slice_ae {P : Vec → Prop} (h : ∀ᵐ x, P x) :
    ∀ᵐ v : ℝ, ∀ᵐ u : ℝ, ∀ᵐ z : Point, P (place u v z) := by
  have ht := (rayMap_preserving.symm rayMap).quasiMeasurePreserving.ae h
  rw [Measure.volume_eq_prod ℝ (ℝ × Angles),Measure.volume_eq_prod ℝ Angles] at ht
  filter_upwards [Measure.ae_ae_of_ae_prod ht] with v hv
  filter_upwards [Measure.ae_ae_of_ae_prod hv] with u hu
  exact hu.mono fun z hz => by simpa only [rayMap_symm,place] using hz

def FitsCut (S : Set Vec) (F : Vec → ℝ) (a b v : ℝ) :=
  ∀ t ∈ Icc a b, ∀ z ∈ disk, place t v z ∈ S ∧ ContinuousAt F (place t v z)

theorem mixed_cut (hs : MeasurableSet S) (h : Attains S F A) :
    ∃ H : ℝ → ℝ, Integrable H volume ∧ (∫ t in doubled, H t) ≤ A ∧
      ∀ᵐ v : ℝ, ∀ {a b u}, a < b → FitsCut S F a b v → u ∈ Icc a b → slice u v F ≤ H v := by
  obtain ⟨J,hJ,he⟩ := h
  obtain ⟨H,hi,hA,hh⟩ := hJ.slices
  have ht := slice_ae ((ae_restrict_iff' hs).mp he)
  refine ⟨H,hi,(setIntegral_le_integral hi (hh.mono fun _ hv => hv.1)).trans hA,?_⟩
  filter_upwards [hh,ht] with v hv ht'
  intro a b u hab hf hu
  have hc := slice_regular fun t h z hz => (hf t h z hz).2
  have hle : ∀ᵐ y ∂volume.restrict (Icc a b), slice y v F ≤ H v := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hv.2,
      ae_restrict_of_ae ht'] with y hy h₁ h₂
    have hI : IntegrableOn (fun z => F (place y v z)) disk :=
      ContinuousOn.integrableOn_compact isCompact_Icc fun z hz =>
        (((hf y hy z hz).2).comp (place_regular y v z 1).continuousAt).continuousWithinAt
    apply (integral_mono_ae hI h₁.1.integrableOn ?_).trans
    · exact (setIntegral_le_integral h₁.1 (Eventually.of_forall fun _ => hJ.nonneg _)).trans h₁.2
    exact ((ae_restrict_mem disk_measurable).and (ae_restrict_of_ae h₂)).mono
      fun z hz => hz.2 (hf y hy z hz.1).1
  have hEq : (fun y => max (slice y v F) (H v)) =ᵐ[volume.restrict (Icc a b)] fun _ => H v :=
    hle.mono fun _ hy => max_eq_right hy
  exact (le_max_left _ _).trans_eq (Measure.eqOn_of_ae_eq hEq (hc.sup continuousOn_const)
    continuousOn_const (closure_interior_Icc hab.ne).symm.subset hu)

end Vacuum.Geometry.Spin.Spherical.Round
