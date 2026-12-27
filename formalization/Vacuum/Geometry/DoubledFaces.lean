module

public import Vacuum.Geometry.DoubledGauss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact weighted boundary terms on each signed half and the
joined annulus. In particular the front is counted only once in the
negative estimate and cancels in the full estimate. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell

variable {M N : Lorentz} {E F : Tetrad} {a b : ℝ} {n : ℕ}

def weightedSlope (n : ℕ) (C : Cutoff) (M : Lorentz) (E : Tetrad) (q t : ℝ) :=
  ∫ w in wide, slopeWeight q w.1 * faceValue n C M E (sloped t) (atRatio t w)

theorem weighted_clock (n : ℕ) (C : Cutoff) (M : Lorentz) (E : Tetrad) (a b t q : ℝ) :
    Wedge.ratio.face M (localize (scaledCurrent q (hierarchy n C M E)))
      (Round.base a) (top b) 1 t = slopeWeight q t * clockFlux n C M E a b t := by
  rw [← clock_face,null_face,null_face,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  simp only [localize,scaledCurrent,Pi.smul_apply,smul_eq_mul,Wedge.map_one,
    liftFace,Fin.insertNth_apply_same]
  ring

theorem weighted_slope (n : ℕ) (C : Cutoff) (M : Lorentz) (E : Tetrad) (a b t q : ℝ) :
    Wedge.ratio.face M (localize (scaledCurrent q (hierarchy n C M E)))
      (Round.base a) (top b) 0 t = weightedSlope n C M E q t := by
  have hp : MeasurePreserving ratioEquiv volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have he := (hp.restrict_preimage wide_compact.measurableSet).integral_comp'
    (fun w => slopeWeight q w.1 * faceValue n C M E (sloped t) (atRatio t w))
  unfold weightedSlope
  rw [optical_face,← he,← ratio_domain]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  rw [show t * Wedge.ratio.slope = t from mul_one t]
  have ht : Wedge.ratio.map (liftFace 0 t y) = atRatio t (ratioEquiv y) :=
    face_ratio_point t y
  simp only [ht,faceValue,localize,scaledCurrent,map_smul,smul_eq_mul]
  rw [show atRatio t (ratioEquiv y) 1 = (ratioEquiv y).1 from rfl]
  ring

def weightedNet (n : ℕ) (C : Cutoff) (M : Lorentz) (E : Tetrad) (q a b : ℝ) :=
  weightedSlope n C M E q b - weightedSlope n C M E q a +
    ((1+q)*clockFlux n C M E a b 2 - clockFlux n C M E a b 1)

theorem weighted_net (n : ℕ) (C : Cutoff) (M : Lorentz) (E : Tetrad) (a b q : ℝ) :
    timeNet Wedge.ratio M (scaledCurrent q (hierarchy n C M E)) (Round.base a) (top b) =
      weightedNet n C M E q a b := by
  rw [timeNet,Wedge.change,Wedge.change,weighted_slope,weighted_slope,weighted_clock,weighted_clock]
  norm_num [weightedNet,Round.base,top,slopeWeight]

theorem weighted_cancel (h : SmoothPiece M E n (window a b)) (hs : SignedBand a b)
    (C : Cutoff) (q : ℝ) :
    weightedNet n C M E q a 0 + weightedNet n C M E q 0 b = weightedNet n C M E q a b := by
  have hl : (1:ℝ) ∈ doubled := left_mem_Icc.mpr (by norm_num)
  have hr : (2:ℝ) ∈ doubled := right_mem_Icc.mpr (by norm_num)
  unfold weightedNet
  rw [← clock_add h hr hs.zero,← clock_add h hl hs.zero]
  ring

theorem doubled_gauss (h : Window n M N E F a b) (hs : SignedBand a b)
    (C : Cutoff) (q c : ℝ) (ht : c = 0 ∨ c = b) :
    weightedVolume n C q a c M E + weightedVolume n C q a c N F =
      weightedNet n C M E q a c + weightedNet n C N F q a c := by
  rcases ht with rfl|ht
  · rw [weighted_gauss (part h le_rfl hs.zero.2 hs.zero.1) hs.zero.1 (.inl le_rfl),
      weighted_net,weighted_net]
  subst c
  have hm := h.front.smaller (RatioBand.compact _ _) (to_window a b)
  have hn := h.back.smaller (RatioBand.compact _ _) (to_window a b)
  rw [weighted_add hm hs.zero.1 hs.zero.2,weighted_add hn hs.zero.1 hs.zero.2,
    add_add_add_comm,weighted_gauss (part h le_rfl hs.zero.2 hs.zero.1) hs.zero.1 (.inl le_rfl),
    weighted_gauss (part h hs.zero.1 le_rfl hs.zero.2) hs.zero.2 (.inr le_rfl)]
  simp only [weighted_net]
  rw [add_add_add_comm,weighted_cancel h.front hs,weighted_cancel h.back hs]

end Vacuum.Geometry.Spin.Spherical.Launch
