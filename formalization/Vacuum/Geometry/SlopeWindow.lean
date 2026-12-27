module

public import Vacuum.Geometry.SlopeEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Low tilt samples and the old high tilt budget on the entire
closed front. Establish the hypotheses of the quantitative reciprocal
estimate there from annular hypotheses. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc MeasureTheory Filter Set Complex
open scoped Topology

structure SignedBand (a b : ℝ) : Prop where
  first : -1 ≤ a
  outer : a ≤ -(1/2)
  join : 1/5 ≤ b
  last : b ≤ 1/3

variable {M : Lorentz} {E : Tetrad} {a b e B v : ℝ} {n k : ℕ}
    {x : Vec} {f : Vec → ℝ} {z : Slopes} {y : Point}

theorem SignedBand.zero (h : SignedBand a b) : (0:ℝ) ∈ Icc a b :=
  ⟨by linarith only [h.outer],by linarith only [h.join]⟩

theorem SignedBand.strict (h : SignedBand a b) : a < b := by
  linarith only [h.outer,h.join]

theorem SignedBand.full (h : SignedBand a b) : RatioBand.strip a b ⊆ RatioBand.full :=
  RatioBand.subset h.first h.last

theorem SignedBand.reaches (h : SignedBand a b) : Reached (RatioBand.strip a b) (1/5) :=
  RatioBand.reaches h.first (by linarith only [h.last]) (by norm_num)
    (by linarith only [h.outer]) h.join

theorem SignedBand.front (h : SignedBand a b) (hv : v ∈ doubled) (hy : y ∈ disk) :
    place 0 v y ∈ RatioBand.strip a b :=
  RatioBand.tile hv (show (0:ℝ)/v ∈ Icc a b by rw [zero_div]; exact h.zero) y hy

theorem TiltFrame.weaken (h : TiltFrame n f z x) (ho : k ≤ n) : TiltFrame k f z x :=
  ⟨h.shift.of_le (Nat.cast_le.mpr (Nat.succ_le_succ ho)),
    h.slope_reg.of_le (Nat.cast_le.mpr ho),h.steady⟩

namespace StepBudget

variable (h : StepBudget n M E f z (RatioBand.strip a b) e B)
    (hs : SignedBand a b)

include h hs

theorem tilt_point (hx : x ∈ RatioBand.strip a b) :
    tiltSize (low n) f z x ≤ B^2 :=
  RatioBand.pointwise_le hs.strict (fun _ hy =>
    ((h.tilted _ hy).weaken (low_le n)).continuous.continuousWithinAt)
      continuousOn_const h.low_tilt hx

theorem tilt_cut : cutMass 0 (tiltSize n f z) ≤ 5 * B^2 := by
  have ht := h.tilt_mixed hs.reaches (by norm_num)
  exact (attained_cut hs.strict hs.zero (fun _ hx => (h.tilted _ hx).continuous) ht).trans_eq
    (by norm_num)

theorem tilt_sample {η : ℝ}
    (he : ∀ {x : Vec} {f : Vec → ℝ} {z : Slopes}, x ∈ RatioBand.full →
      ContDiffAt ℝ (↑(n+1:ℕ)) f x → tiltSize (low n) f z x ≤ η →
        absorption n (relative f) x)
    (hb : B^2 ≤ η) (hx : x ∈ RatioBand.strip a b) :
    absorption n (relative f) x :=
  he (hs.full hx) (h.tilted _ hx).shift ((h.tilt_point hs hx).trans hb)

theorem slope_cont (ho : k ≤ n) : FrontContinuous (sumSq k (slope z)) :=
  fun _ hv _ hy => sumSq_cont ((h.tilted _ (hs.front hv hy)).weaken ho).slope_reg

theorem angle_cont (ho : k ≤ n) : FrontContinuous (angularSum k (liftReal f)) :=
  fun _ hv _ hy => angular_cont ((h.tilted _ (hs.front hv hy)).weaken ho).lifted

theorem front_cont : FrontContinuous (frontClock n f z) :=
  fun _ hv _ hy => (h.tilted _ (hs.front hv hy)).clock_cont

theorem tilt_cont : FrontContinuous (tiltSize n f z) :=
  fun _ hv _ hy => (h.tilted _ (hs.front hv hy)).continuous

end StepBudget

end Vacuum.Geometry.Spin.Spherical.Round
