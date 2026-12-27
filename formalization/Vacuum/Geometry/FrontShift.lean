module

public import Vacuum.Geometry.FrontSlice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Recover all time words of the moving shift on the shifted null
front. The initial measurement requires only angular derivatives,
which contract under the actual rescaling. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open MeasureTheory Filter Set Calc Shell Complex
open scoped Topology

variable {M : Lorentz} {E : Tetrad} {a b A B e : ℝ} {n : ℕ} {v : ℝ}
    {f : Vec → ℝ} {z : Slopes} {F : Scalar}

theorem FrontSmooth.all_words (h : FrontSmooth (n+1) F) :
    cutMass 0 (sumSq n F) ≤ 2 * slice 0 1 (cutSq n F) +
      (2*(cutWords n).card + (bundle n).card) * cutMass 0 (sumSq n (du 1 F)) := by
  have ht := h.lower (Nat.le_succ n)
  have hu := (h.direction 1).finite
  let A := 2 * slice 0 1 (cutSq n F) + (cutWords n).card * (2 * cutMass 0 (sumSq n (du 1 F)))
  have hi : cutMass 0 (cutSq n F) ≤ A := by
    rw [ht.cuts.mass]
    have hh := integrableOn_const (μ:=volume) (C:=A)
      (s:=doubled) isCompact_Icc.measure_lt_top.ne
    refine (setIntegral_mono_on ht.cuts.rows hh measurableSet_Icc
      (fun t ht' => angular_step h ht')).trans_eq ?_
    rw [setIntegral_const,Real.volume_real_Icc]
    norm_num
  apply (setIntegral_mono_on ht.finite.finite
    (ht.cuts.finite.fun_add (hu.finite.const_mul (↑(bundle n).card))) labels_compact.measurableSet
    (fun w hw => by
      simp only [Function.comp_apply,atRatio_front]
      exact front_breakdown rfl (ht _ hw.1 _ hw.2))).trans
  rw [integral_add ht.cuts.finite (hu.finite.const_mul _),integral_const_mul]
  change cutMass 0 (cutSq n F) + ↑(bundle n).card * cutMass 0 (sumSq n (du 1 F)) ≤ _
  unfold A at hi
  linarith only [hi]

structure ShiftBound (n : ℕ) (f : Vec → ℝ) (A : ℝ) : Prop where
  angular : ∀ v ∈ doubled, slice 0 v (cutSq n (liftReal f)) ≤ A
  full : cutMass 0 (sumSq n (liftReal f)) ≤ A

def incrementCost (n : ℕ) : ℝ := 2*(cutWords n).card + (bundle n).card

theorem incrementCost_nonneg (n : ℕ) : 0 ≤ incrementCost n := by
  unfold incrementCost; positivity

theorem lift_du
    (hd : ∀ v ∈ doubled, ∀ y ∈ disk, ContDiffAt ℝ (↑(n+1:ℕ)) f (place 0 v y)) :
    cutMass 0 (sumSq n (du 1 (liftReal f))) = cutMass 0 (sumSq n (liftReal (D (axis 1) f))) := by
  apply setIntegral_congr_fun labels_compact.measurableSet
  intro w hw
  simp only [atRatio_front]
  apply sumSq_congr
  filter_upwards [(hd _ hw.1 _ hw.2).eventually (Inputs.finite _)] with x hx
  exact D_ofReal (hx.differentiableAt (by simp)) _

theorem shift_bound (h : ∀ v ∈ doubled, ∀ y ∈ disk, TiltFrame n f z (place 0 v y))
    (he : cutMass 0 (frontClock n f z) ≤ A) :
    ShiftBound n f (2 * slice 0 1 (cutSq n (liftReal f)) + incrementCost n * A) := by
  have ht : FrontSmooth (n+1) (liftReal f) := fun _ hv _ hy => (h _ hv _ hy).lifted
  have hh : FrontContinuous (frontClock n f z) :=
    fun _ hv _ hy => (h _ hv _ hy).clock_cont
  have hv : cutMass 0 (sumSq n (du 1 (liftReal f))) ≤ A := by
    rw [lift_du (n:=n) (fun _ hx _ hy => (h _ hx _ hy).shift)]
    have hl : FrontContinuous (sumSq n (liftReal (D (axis 1) f))) :=
      fun _ hx _ hy => sumSq_cont (h _ hx _ hy).time_regular
    exact (hl.compare hh fun _ _ _ _ => le_add_of_nonneg_right (sumSq_nonneg ..)).trans he
  have ha : 0 ≤ A := (setIntegral_nonneg labels_compact.measurableSet
    (fun _ _ => add_nonneg (sumSq_nonneg ..) (sumSq_nonneg ..))).trans he
  constructor
  · intro v hv'
    apply (angular_step ht hv').trans
    unfold incrementCost
    linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) (cutWords n).card),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (bundle n).card) ha]
  exact ht.all_words.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv
    (incrementCost_nonneg _)))

theorem ClockGain.shift (h : ClockGain n M E f z (RatioBand.strip a b) A)
    (hs : StepBudget n M E f z (RatioBand.strip a b) e B) (hx : (0:ℝ) ∈ Icc a b) :
    ShiftBound n f (2 * slice 0 1 (cutSq n (liftReal f)) + incrementCost n * A) :=
  shift_bound (fun v hv y hy =>
    hs.tilted _ (RatioBand.tile hv (show (0:ℝ)/v ∈ Icc a b by rwa [zero_div]) y hy)) h.tilt

end Vacuum.Geometry.Spin.Spherical.Round
