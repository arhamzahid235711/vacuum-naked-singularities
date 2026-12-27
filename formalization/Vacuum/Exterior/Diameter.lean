module

public import Vacuum.Exterior.SeedDrift
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
Dividing an odd Cartesian component at the axis
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Latitude
open Axial Fixed Meridian Rotation
open Vacuum.Instability

namespace Diameter
open Real

variable {f : ℝ → ℝ}

structure OddAxis (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 3 f
  odd : ∀ t, f (-t) = - f t

namespace OddAxis

variable (h : OddAxis f)
include h

theorem deriv_one : ContDiff ℝ 2 (deriv f) :=
  (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (2+1) f from h.smooth)).2.2

theorem deriv_two : ContDiff ℝ 1 (deriv (deriv f)) :=
  (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) _ from h.deriv_one)).2.2

theorem val : f 0 = 0 := by
  have he := h.odd 0
  rw [neg_zero] at he
  linarith

theorem even (t : ℝ) : deriv f (-t) = deriv f t := by
  have hd := h.smooth.differentiable (by norm_num)
  have ht := ((hd (-t)).hasDerivAt.comp t (hasDerivAt_id' t).neg).neg
  simpa only [mul_neg,mul_one,neg_neg] using (ht.congr_of_eventuallyEq
    (show f =ᶠ[𝓝 t] (fun u => -f (-u)) from
      Eventually.of_forall fun u => by simp only [h.odd,neg_neg])).unique (hd t).hasDerivAt

theorem even_deriv : deriv (deriv f) 0 = 0 := by
  have hd := h.deriv_one.differentiable (by norm_num)
  have ht := ((hd (-(0:ℝ))).hasDerivAt.comp 0 (hasDerivAt_id' 0).neg)
  have he := (ht.congr_of_eventuallyEq (show deriv f =ᶠ[𝓝 (0:ℝ)] (fun u => deriv f (-u))
    from Eventually.of_forall fun u => (h.even u).symm)).unique (hd 0).hasDerivAt
  rw [neg_zero] at he
  linarith

omit h in
def numerator (f : ℝ → ℝ) (r : ℝ) := r * deriv f r - f r

theorem numerator_deriv (r : ℝ) :
    HasDerivAt (numerator f) (r * deriv (deriv f) r) r := by
  have hd := (h.deriv_one.differentiable (by norm_num) r).hasDerivAt
  have hf := (h.smooth.differentiable (by norm_num) r).hasDerivAt
  convert! ((hasDerivAt_id' r).fun_mul hd).fun_sub hf using 1
  ring

theorem quotient :
    Tendsto (fun r => numerator f r / (2*r^3)) (𝓝[>] (0:ℝ))
      (𝓝 (deriv (deriv (deriv f)) 0 / 6)) := by
  let g (r : ℝ) := 2*r^3
  have hg (r : ℝ) : HasDerivAt g (6*r^2) r := by
    convert! ((hasDerivAt_id' r).pow 3).const_mul 2 using 1
    norm_num
    ring
  apply HasDerivAt.lhopital_zero_nhdsGT (Eventually.of_forall h.numerator_deriv)
    (Eventually.of_forall hg)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    positivity
  · simpa [numerator,h.val] using (h.numerator_deriv 0).continuousAt.continuousWithinAt
      (s := Ioi (0:ℝ)) |>.tendsto
  · simpa [g] using (hg 0).continuousAt.continuousWithinAt (s := Ioi (0:ℝ)) |>.tendsto
  have ht := (h.deriv_two.differentiable one_ne_zero 0).hasDerivAt.tendsto_slope_zero_right
  refine (ht.div_const 6).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [zero_add,h.even_deriv,sub_zero,smul_eq_mul]
  field_simp


omit h in
def quotientHeight (f : ℝ → ℝ) (t : ℝ) :=
  if t = 0 then deriv f 0 else f (√t) / √t

omit h in
theorem sqrt_limit : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using continuous_sqrt.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0) |>.tendsto
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact sqrt_pos_of_pos ht

theorem continuous_zero : ContinuousWithinAt (quotientHeight f) (Ioi 0) 0 := by
  have he := (h.smooth.differentiable (by norm_num) 0).hasDerivAt.tendsto_slope_zero_right
  rw [ContinuousWithinAt,show quotientHeight f 0 = deriv f 0 by simp [quotientHeight]]
  apply (he.comp sqrt_limit).congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp [quotientHeight,ht.ne',h.val,div_eq_mul_inv,mul_comm]

theorem diff_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt (quotientHeight f) (numerator f (√t)/(2*(√t)^3)) t := by
  have hr := sqrt_pos_of_pos ht
  have hd := ((h.smooth.differentiable (by norm_num) _).hasDerivAt.div
    (hasDerivAt_id' (√t)) hr.ne').comp t (Real.hasDerivAt_sqrt ht.ne')
  have he : quotientHeight f =ᶠ[𝓝 t] (fun r => f (√r) / √r) :=
    (eventually_ne_nhds ht.ne').mono fun _ hh => ite_eq_right hh
  convert! hd.congr_of_eventuallyEq he using 1
  unfold numerator
  field_simp

theorem slope_limit :
    Tendsto (deriv (quotientHeight f)) (𝓝[>] 0) (𝓝 (deriv (deriv (deriv f)) 0 / 6)) := by
  apply (h.quotient.comp sqrt_limit).congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (h.diff_pos ht).deriv.symm


theorem derivative_zero :
    HasDerivWithinAt (quotientHeight f) (deriv (deriv (deriv f)) 0 / 6) (Ici 0) 0 :=
  hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun _ ht => (h.diff_pos ht).differentiableAt.differentiableWithinAt)
    h.continuous_zero self_mem_nhdsWithin h.slope_limit

theorem regular : ContDiffOn ℝ 1 (quotientHeight f) (Ici 0) := by
  have hu := uniqueDiffOn_Ici (0:ℝ)
  rw [contDiffOn_one_iff_derivWithin hu]
  constructor
  · intro t ht
    rcases (mem_Ici.mp ht).eq_or_lt with hh|hh
    · subst t
      exact h.derivative_zero.differentiableWithinAt
    exact (h.diff_pos hh).differentiableAt.differentiableWithinAt
  intro t ht
  rcases (mem_Ici.mp ht).eq_or_lt with hh|hh
  · subst t
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt,
      h.derivative_zero.derivWithin (uniqueDiffWithinAt_Ici _)]
    apply h.slope_limit.congr'
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact (derivWithin_of_mem_nhds (Ici_mem_nhds hx)).symm
  have hc : ContinuousAt (fun u => numerator f (√u)/(2*(√u)^3)) t := by
    have hq := h.deriv_one.continuous
    have hp := h.smooth.continuous
    exact ContinuousAt.div (by unfold numerator;fun_prop) (by fun_prop)
      (by have := sqrt_pos_of_pos hh; positivity)
  refine (hc.congr ?_).continuousWithinAt
  filter_upwards [lt_mem_nhds hh] with x (hx : 0 < x)
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx),(h.diff_pos hx).deriv]

end OddAxis
end Diameter
end Latitude
end Vacuum.Exterior
