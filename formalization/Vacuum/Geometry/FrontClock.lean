module

public import Vacuum.Geometry.FrontMass

/-! Tangential restriction of all conormal clocks. These estimates
use the adapted null front of the approximate solution. No assumption
on an adapted limiting frame is made. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical

open Calc MeasureTheory Filter Set Complex
open scoped Topology

namespace Calc

variable {x : Vec} {n : ℕ} {F G : Scalar}

theorem iter_front {I : List Slot} (h : x 0 = 0)
    (hf : ContDiffAt ℝ n F x) (hg : ContDiffAt ℝ n G x)
    (he : ∀ᶠ y in 𝓝 x, y 0 = 0 → F y = G y) (hi : I.length ≤ n) :
    iter I F x = iter I G x := by
  induction I generalizing x with
  | nil => exact he.self_of_nhds h
  | cons i I ih =>
    have ht : conormal i x 0 = 0 := by
      by_cases hz : i=0
      · simp [conormal,hz,h]
      · simp [conormal,hz,Ne.symm hz]
    apply D_front_congr h ht (iter_diff I hf hi) (iter_diff I hg hi)
    filter_upwards [hf.eventually (Inputs.finite _),hg.eventually (Inputs.finite _),
      eventually_eventually_nhds.mpr he] with y h₁ h₂ h₃
    exact fun hy => ih hy h₁ h₂ h₃ (by simp at hi; omega)

theorem sumSq_front (h : x 0 = 0)
    (hf : ContDiffAt ℝ n F x) (hg : ContDiffAt ℝ n G x)
    (he : ∀ᶠ y in 𝓝 x, y 0 = 0 → F y = G y) :
    sumSq n F x = sumSq n G x :=
  Finset.sum_congr rfl fun _ hi => congrArg normSq (iter_front h hf hg he
    ((mem_bundle ..).mp hi))

end Calc

namespace Round

variable {M : Lorentz} {E : Tetrad} {f : Vec → ℝ} {z : Slopes}
    {S : Set Vec} {n : ℕ} {e B A a b : ℝ} {x : Vec}

theorem TiltFrame.time_regular (h : TiltFrame n f z x) :
    ContDiffAt ℝ n (liftReal (D (axis 1) f)) x :=
  ofRealCLM.contDiff.contDiffAt.comp _ (D_regular _ h.shift (by simp))

theorem TiltFrame.clock_cont (h : TiltFrame n f z x) :
    ContinuousAt (frontClock n f z) x :=
  (sumSq_cont h.time_regular).add (sumSq_cont h.c_regular)

theorem front_clock_le (h : StepBudget n M E f z S e B) (hx : x ∈ S)
    (hf : FrontAt M E x) :
    frontClock n f z x ≤ clockSize n M E f z x := by
  have hh := h.tilted x hx
  obtain ⟨ha,hb,_⟩ := clock_regular h hx
  have h₁ : sumSq n (clockPlus E f z) x = sumSq n (liftReal (D (axis 1) f)) x := by
    apply sumSq_front hf.front ha hh.time_regular
    filter_upwards [hf.front_near] with y hy hy'
    rw [clock_value,longitudinalCoord,(hy hy').tangent (by decide : (1:Slot) ≠ 0)]
    simp
  have h₂ : sumSq n (deltaCoord E f z 0) x = sumSq n (tiltC f z) x := by
    have ht : ContDiffAt ℝ n (fun y => (-1:ℂ) * tiltC f z y) x :=
      contDiffAt_const.mul hh.c_regular
    rw [sumSq_front hf.front hb ht _,sumSq_const (-1) hh.c_regular,normSq_neg,
      normSq_one,one_mul]
    filter_upwards [hf.front_near] with y hy hy'
    have he : screenCoord E 0 y = 0 := by
      unfold screenCoord
      rw [(hy hy').tangent (by decide : (2:Slot) ≠ 0),(hy hy').tangent (by decide : (3:Slot) ≠ 0)]
      rfl
    rw [deltaCoord,Pi.sub_apply,he,zero_sub,neg_one_mul]
    rfl
  rw [clockSize,h₁,h₂]
  exact le_add_of_nonneg_right (sumSq_nonneg ..)

theorem attained_clock (h : StepBudget n M E f z (RatioBand.strip a b) e B)
    (ha : a < 0) (hb : 0 ≤ b) (hf : ∀ x ∈ RatioBand.strip a b, x 0 = 0 → FrontAt M E x)
    (hd : Attains (RatioBand.strip a b) (clockSize n M E f z) A) :
    cutMass 0 (frontClock n f z) ≤ A := by
  have hs : (0:ℝ) ∈ Icc a b := ⟨ha.le,hb⟩
  have hc (x : Vec) (hx : x ∈ RatioBand.strip a b) := clock_continuous h hx
  apply le_trans _ (attained_cut (ha.trans_le hb) hs hc hd)
  apply setIntegral_mono_on
    (cut_finite hs (fun _ hx => (h.tilted _ hx).clock_cont.continuousWithinAt))
    (cut_finite hs (fun _ hx => (clock_continuous h hx).continuousWithinAt)) labels_compact.measurableSet
  intro w hw
  have ht := atRatio_mem hs hw
  exact front_clock_le h ht (hf _ ht (by simp [atRatio,place]))

end Round

end Vacuum.Geometry.Spin.Spherical
