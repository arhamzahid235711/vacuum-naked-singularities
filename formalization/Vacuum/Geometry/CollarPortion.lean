module

public import Vacuum.Geometry.ChartDivergence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
The localized divergence on either stereographic chart can be
integrated entirely on the two closed unit squares. This splitting
keeps the true volume and contains no artificial boundary current.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Filter MeasureTheory Set

def outerWeight : Vec → ℝ := unitSquareᶜ.indicator partition

def extraWeight : Vec → ℝ := collar.indicator (outerWeight ∘ changeChart)

def extra (μ : Measure Vec) := μ.withDensity fun x => ENNReal.ofReal (extraWeight x)

theorem outer_measurable : Measurable outerWeight :=
  partition_continuous.measurable.indicator unitSquare_measurable.compl

theorem chart_measurable : Measurable changeChart := by
  apply Measurable.of_eval
  intro i
  fin_cases i <;> simp [change_apply,place,invert,radialSq] <;> fun_prop

theorem extra_measurable : Measurable extraWeight :=
  (outer_measurable.comp chart_measurable).indicator collar_closed.measurableSet

theorem outer_range (x : Vec) : outerWeight x ∈ Icc (0:ℝ) 1 := by
  by_cases h : x ∈ unitSquareᶜ
  · rw [outerWeight,indicator_of_mem h]; exact partition_range _
  rw [outerWeight,indicator_of_notMem h]
  exact ⟨le_rfl,zero_le_one⟩

theorem extra_range (x : Vec) : extraWeight x ∈ Icc (0:ℝ) 1 := by
  by_cases h : x ∈ collar
  · rw [extraWeight,indicator_of_mem h]; exact outer_range _
  rw [extraWeight,indicator_of_notMem h]
  exact ⟨le_rfl,zero_le_one⟩

theorem extra_le (μ : Measure Vec) : extra μ ≤ μ := by
  refine le_trans (withDensity_mono (g:=1) (Eventually.of_forall fun x => ?_))
    withDensity_one.le
  exact ENNReal.ofReal_le_one.mpr (extra_range x).2

theorem extra_integral (μ : Measure Vec) (f : Vec → ℝ) :
    (∫ x, f x ∂extra μ) = ∫ x, extraWeight x * f x ∂μ := by
  rw [extra,integral_withDensity_eq_integral_toReal_smul₀
    extra_measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (extra_range _).1,smul_eq_mul]

variable {x : Vec}

theorem outer_off (h : x ∉ collar) : outerWeight x = 0 := by
  by_cases hx : x ∈ unitSquareᶜ
  · rw [outerWeight,indicator_of_mem hx]
    apply partition_outer
    have hh : ¬ angularSize x ≤ 1 := fun ht => hx (disk_of_sq ht)
    by_contra! hv
    apply h
    exact ⟨by linarith,hv.le⟩
  exact indicator_of_notMem hx _

theorem extra_off (h : x ∉ collar) : extraWeight x = 0 := indicator_of_notMem h _

theorem extra_outside (h : x ∉ unitSquare) : extraWeight x = 0 := by
  by_cases hc : x ∈ collar
  · rw [extraWeight,indicator_of_mem hc,Function.comp_apply,outerWeight]
    apply indicator_of_notMem
    intro hh
    have ht := (cover (angles x)).resolve_left h
    apply hh
    change angles (changeChart x) ∈ disk
    rw [change_angles]
    exact ht.2
  exact extra_off hc

theorem other_extra (h : x ∈ collar) : extraWeight (changeChart x) = outerWeight x := by
  rw [extraWeight,indicator_of_mem (collar_change h),Function.comp_apply,
    chart_reverse (collar_point h)]

end Vacuum.Geometry.Spin.Spherical.Round
