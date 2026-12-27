module

public import Vacuum.Geometry.ClockHomogeneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Equality of clock fluxes across rescaled physical charts.
The determinant is computed from the evolving angular frames, not
from a preassigned measure. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell

variable {M N : Lorentz} {E F : Tetrad} {r t a b : ℝ} {n : ℕ}
  {x : Vec} {p : RayLabels}

theorem scale_cross (h : ScaleMatch r M N E F (Front.dilate r) x) :
    Spin.cross E x = r^2 * Spin.cross F (Front.dilate r x) := by
  have hh (i : Slot) := h.frame.self_of_nhds i
  have h₂ (i : Slot) : E i x 2 = r * F i (Front.dilate r x) 2 := by
    have he := congrFun (hh i) 2
    rw [D,ContinuousLinearMap.fderiv] at he
    exact he
  have h₃ (i : Slot) : E i x 3 = r * F i (Front.dilate r x) 3 := by
    have he := congrFun (hh i) 3
    rw [D,ContinuousLinearMap.fderiv] at he
    exact he
  simp only [Spin.cross,h₂,h₃]
  ring

theorem scale_density (h : ScaleMatch r M N E F (Front.dilate r) x)
    (hm : NormalizedAt M E x) (hn : NormalizedAt N F (Front.dilate r x)) :
    N.volumeDensity (Front.dilate r x) = r^2 * M.volumeDensity x := by
  have hd := hm.density
  rw [scale_cross h,abs_mul,abs_of_nonneg (sq_nonneg r)] at hd
  have he := hn.density
  have hp : |Spin.cross F (Front.dilate r x)| ≠ 0 := by
    intro ha
    rw [ha,zero_mul] at he
    norm_num at he
  apply mul_left_cancel₀ hp
  linarith

theorem scale_value (h : ScaleMatch r M N E F (Front.dilate r) x)
    (hm : NormalizedAt M E x) (hn : NormalizedAt N F (Front.dilate r x))
    (ht : Reserve N F n (Front.dilate r x)) (C : Cutoff) :
    faceValue n C M E (coord 1) x =
      r * faceValue n C N F (coord 1) (Front.dilate r x) := by
  have he : partition (Front.dilate r x) = partition x := rfl
  simp only [faceValue,localize,coord_apply,Pi.smul_apply,smul_eq_mul,he,
    scale_clock h hm hn ht C,scale_density h hm hn]
  ring

theorem clock_dilate (p : RayLabels) (t r : ℝ) :
    Front.dilate r (atClock t p) = atClock (r*t) p := by
  rw [atClock,Front.dilate_place,atClock]
  ring_nf

theorem scale_clock_value (h : ScaleMatch r M N E F (Front.dilate r) (atClock t p))
    (hm : NormalizedAt M E (atClock t p)) (hn : NormalizedAt N F (atClock (r*t) p))
    (ht : Reserve N F n (atClock (r*t) p)) (C : Cutoff) :
    clockValue n C M E t p = clockValue n C N F (r*t) p := by
  rw [← clock_dilate] at hn ht
  rw [clockValue,clockValue,scale_value h hm hn ht,clock_dilate]
  ring

def Seam (a b : ℝ) (h l : Side) :=
  ∀ p ∈ clockDomain a b, ScaleMatch 2 l.M h.M l.E h.E (Front.dilate 2) (atClock 1 p)

theorem Seam.flux {h l : Side} (s : Seam a b h l)
    (hm : SmoothPiece h.M h.E n (window a b)) (hn : SmoothPiece l.M l.E n (window a b))
    {c : ℝ} (hc : c ≤ b) (C : Cutoff) : l.clock n C a c 1 = h.clock n C a c 2 := by
  apply setIntegral_congr_fun (clock_compact ..).measurableSet
  intro p hp
  have hu : p ∈ clockDomain a b := ⟨⟨hp.1.1,hp.1.2.trans hc⟩,hp.2⟩
  have h₁ : (1:ℝ) ∈ doubled := left_mem_Icc.mpr (by norm_num)
  have h₂ : (2:ℝ)*1 ∈ doubled := by rw [mul_one]; exact right_mem_Icc.mpr (by norm_num)
  have hy := clock_at h₂ hu
  simpa only [mul_one] using scale_clock_value (s p hu)
    (hn.chart _ (clock_at h₁ hu)) (hm.chart _ hy) (hm.reserve hy) C

end Vacuum.Geometry.Spin.Spherical.Launch
