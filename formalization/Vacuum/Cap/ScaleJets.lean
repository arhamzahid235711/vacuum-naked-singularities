module

public import Vacuum.Cap.FullAngles
public import Vacuum.Geometry.FrontPhysical

/-!
# Comparison of the coordinates on neighboring normalized shells

Here c is the ratio of the radius of the first shell to that of the
second. Thus the same event with coordinates (u,v) on the first shell
has coordinates (cu,cv) on the second. The time slots and screen
slots transform by different factors.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Units

open Geometry Spin Spherical Round Calc Front Filter Set
open scoped Topology

def rate (c : ℝ) (i : Slot) := if i = 0 ∨ i = 1 then c else 1

variable {M N : Lorentz} {E F : Tetrad} {c : ℝ} {x : Vec}

theorem each (r : ℝ) (v : Vec) (i : Slot) : dilate r v i = rate r i * v i := by
  fin_cases i <;> simp [rate,dilate,place,angles]

theorem nonzero (hc : 0 < c) (i : Slot) : rate c i ≠ 0 := by
  unfold rate
  split <;> positivity

theorem directional (r : ℝ) (i : Slot) (v : Vec) :
    D (axis i) (dilate r) v = rate r i • axis i := by
  ext l
  simp only [D,ContinuousLinearMap.fderiv,each,Pi.smul_apply,axis_apply]
  split
  · subst l
    rfl
  simp

theorem inverse (hc : 0 < c) (v : Vec) : dilate c⁻¹ (dilate c v) = v := by
  ext i
  rw [each,each]
  simp only [rate]
  split
  · rw [inv_mul_cancel_left₀ hc.ne']
  simp

variable (h : ScaleMatch c M N E F (dilate c) x)
include h

theorem metric_formula (i l : Slot) :
    entry M i l x = ((c^2)⁻¹ * (rate c i * rate c l)) * entry N i l (dilate c x) := by
  have ht := h.isometry.pairing (axis i) (axis l)
  rw [M.scaled_pair,directional,directional] at ht
  simp only [map_smul,smul_apply,smul_eq_mul] at ht
  unfold entry
  rw [mul_assoc,mul_assoc,mul_left_comm (rate c i),ht,inv_mul_cancel_left₀
    (pow_ne_zero 2 h.positive.ne')]

theorem frame_formula (i l : Slot) :
    E i x l = ((rate c l)⁻¹ * c) * F i (dilate c x) l := by
  have ht := congrFun (h.frame.self_of_nhds i) l
  simp only [D,ContinuousLinearMap.fderiv,each,Pi.smul_apply,smul_eq_mul] at ht
  rw [mul_assoc,← ht,inv_mul_cancel_left₀ (nonzero h.positive _)]

theorem frame_recover (i : Slot) :
    E i x = dilate c⁻¹ (c • F i (dilate c x)) := by
  rw [← h.frame.self_of_nhds i]
  simp only [D,ContinuousLinearMap.fderiv,inverse h.positive]

omit h in
theorem recover {U V : ℕ → Lorentz} {A B : ℕ → Tetrad} {K : Set Vec} {k : ℕ}
    (hc : IsCompact K) (hr : Coordinates V B k (dilate c '' K))
    (he : ∀ᶠ j in atTop, ∀ x ∈ K, ScaleMatch c (U j) (V j) (A j) (B j) (dilate c) x) :
    Coordinates U A k K := by
  have hd : ∀ x ∈ K, ContDiffAt ℝ k (dilate c) x := fun _ _ =>
    (dilate c).contDiff.contDiffAt
  constructor
  · intro i l
    apply ((Ordinary.constant ((c^2)⁻¹ * (rate c i * rate c l))).mul
      (Estimate.compose hc (hr.metric i l) hd (mapsTo_image _ _))).congr
    filter_upwards [he] with j hj x hx
    exact ((hj _ hx).germ.mono fun _ hy => metric_formula hy i l)
  intro i l
  apply ((Ordinary.constant ((rate c l)⁻¹ * c)).mul
    (Estimate.compose hc (hr.frame i l) hd (mapsTo_image _ _))).congr
  filter_upwards [he] with j hj x hx
  exact ((hj _ hx).germ.mono fun _ hy => frame_formula hy i l)

end Vacuum.Cap.Units
