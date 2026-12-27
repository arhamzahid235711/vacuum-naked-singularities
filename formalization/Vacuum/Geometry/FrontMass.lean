module

public import Vacuum.Geometry.ClockMixed
public import Vacuum.Geometry.MixedSlice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-! Restrict an attained mixed bound to a fixed ratio, including
the shifted front, and lift any such cut integral back to an
angular majorant on the whole annulus. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc MeasureTheory Filter Set

def chartLabels : Set RayLabels := doubled ×ˢ disk
def atRatio (s : ℝ) (w : RayLabels) := place (s*w.1) w.1 w.2
def cutMass (s : ℝ) (F : Vec → ℝ) := ∫ w in chartLabels, F (atRatio s w)
def onRay (s : ℝ) (F : Vec → ℝ) (x : Vec) := F (atRatio s (separate x).2)

theorem labels_compact : IsCompact chartLabels := isCompact_Icc.prod isCompact_Icc

theorem atRatio_cont (s : ℝ) : Continuous (atRatio s) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [atRatio,place] <;> fun_prop

variable {a b s A : ℝ} {F : Vec → ℝ} {w : RayLabels}

theorem atRatio_mem (hs : s ∈ Icc a b) (hw : w ∈ chartLabels) :
    atRatio s w ∈ RatioBand.strip a b := by
  exact RatioBand.tile hw.1 (show s*w.1/w.1 ∈ Icc a b by
    rw [mul_div_cancel_right₀ _ (zero_lt_one.trans_le hw.1.1).ne']; exact hs) _ hw.2

theorem cut_cont (hs : s ∈ Icc a b) (hf : ContinuousOn F (RatioBand.strip a b)) :
    ContinuousOn (F ∘ atRatio s) chartLabels :=
  hf.comp (atRatio_cont s).continuousOn (fun _ hw => atRatio_mem hs hw)

theorem cut_finite (hs : s ∈ Icc a b) (hf : ContinuousOn F (RatioBand.strip a b)) :
    IntegrableOn (F ∘ atRatio s) chartLabels :=
  (cut_cont hs hf).integrableOn_compact labels_compact

theorem attained_cut (hab : a < b) (hs : s ∈ Icc a b)
    (hf : ∀ x ∈ RatioBand.strip a b, ContinuousAt F x)
    (h : Attains (RatioBand.strip a b) F A) : cutMass s F ≤ A := by
  obtain ⟨H,hi,ha,he⟩ := mixed_cut (RatioBand.compact _ _).measurableSet h
  have ht := cut_finite hs (show ContinuousOn F _ from
    fun _ hx => (hf _ hx).continuousWithinAt)
  have ht' : Integrable (F ∘ atRatio s) ((volume.restrict doubled).prod (volume.restrict disk)) :=
    by rw [Measure.prod_restrict]; exact ht
  apply (setIntegral_prod _ ht).trans_le
  apply le_trans (integral_mono_ae ht'.integral_prod_left hi.integrableOn ?_) ha
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae he] with v hv hv'
  have hp : 0 < v := zero_lt_one.trans_le hv.1
  apply hv' (u:=s*v) (mul_lt_mul_of_pos_right hab hp) _
    ⟨mul_le_mul_of_nonneg_right hs.1 hp.le,mul_le_mul_of_nonneg_right hs.2 hp.le⟩
  intro u hu z hz
  have hm := RatioBand.tile hv
    ⟨(le_div_iff₀ hp).mpr hu.1,(div_le_iff₀ hp).mpr hu.2⟩ z hz
  exact ⟨hm,hf _ hm⟩

theorem cut_lift (hs : s ∈ Icc a b)
    (hf : ContinuousOn F (RatioBand.strip a b)) (hn : ∀ x, 0 ≤ F x)
    (h : cutMass s F ≤ A) :
    Attains (RatioBand.strip a b) (onRay s F) A := by
  classical
  let P := chartLabels.indicator (F ∘ atRatio s)
  have ht := labels_compact.measurableSet
  have hm : Measurable P := (cut_cont hs hf).measurable_piecewise continuousOn_const ht
  have hp : ∀ w, 0 ≤ P w := fun _ => indicator_nonneg (fun _ _ => hn _) _
  have hi : Integrable P volume := (cut_finite hs hf).integrable_indicator ht
  have ha : (∫ w, P w) ≤ A := (integral_indicator ht).trans_le h
  apply Attains.mono _ ha
  refine ⟨_,MixedHigh.label hm hp hi,?_⟩
  filter_upwards [ae_restrict_mem (RatioBand.compact a b).measurableSet] with x hx
  have hy : (separate x).2 ∈ chartLabels :=
    (RatioBand.firstGraph (hs.1.trans hs.2)).projects x hx
  exact (indicator_of_mem hy (F ∘ atRatio s)).symm.le

end Vacuum.Geometry.Spin.Spherical.Round
