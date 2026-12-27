module

public import Vacuum.Geometry.CollarRotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Incoming rotation and acceleration in the shifted screen. The
trace is invariant. Neither formula differentiates the null rotation. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell
open scoped Topology

variable {M N : Lorentz} {E Y : Tetrad} {f : Vec → ℝ} {z : Slopes} {x : Vec}

def movedBoost (N : Lorentz) (Y : Tetrad) (f : Vec → ℝ) (z : Slopes)
    (i : Slot) (x : Vec) : ℝ :=
  -along N Y f z i 0 1 x/2 - z 2 x * along N Y f z i 0 2 x -
    z 3 x * along N Y f z i 0 3 x

def movedSpin (N : Lorentz) (Y : Tetrad) (f : Vec → ℝ) (z : Slopes)
    (i : Slot) (x : Vec) : ℝ :=
  along N Y f z i 2 3 x + z 2 x * along N Y f z i 0 3 x -
    z 3 x * along N Y f z i 0 2 x

namespace GaugeAt

variable (h : GaugeAt M N E Y f z x)
include h

theorem skew (i j k : Slot) :
    along N Y f z i j k x = -along N Y f z i k j x := by
  unfold along
  simp only [fun a => h.raw.skew a j k,mul_neg,Finset.sum_neg_distrib]

theorem zero (i j : Slot) : along N Y f z i j j x = 0 := by
  linarith only [h.skew i j j]

theorem boost_move (i : Slot) : boost M E i x = movedBoost N Y f z i x := by
  unfold boost movedBoost
  rw [h.moved,lift_in,h.cov,lift_out,along_eq,along_eq,along_eq]
  have ht := h.zero i 0
  rw [along_eq,connection] at ht
  simp [connection,ht]
  ring

theorem spin_move (i : Slot) : rot M E i 2 3 x = movedSpin N Y f z i x := by
  unfold movedSpin
  rw [h.moved,h.cov_screen,lift_screen (.inr rfl),along_eq,along_eq,along_eq]
  have ht := h.zero i 0
  have hs := h.skew i 2 0
  rw [along_eq,connection] at ht
  simp only [along_eq,connection] at hs
  simp [connection,h.raw.here.gram,normalGram,ht,hs]
  ring

theorem horizontal {i j : Slot} (hi : Horizontal i) (hj : Horizontal j) :
    rot M E i 0 j x = rot N Y i 0 j (shiftMap f x) := by
  rw [h.moved,lift_in,h.cov,lift_screen hj,map_add,map_smul,smul_eq_mul]
  change connection N Y _ _ _ _ + _ * connection N Y _ _ _ _ = _
  rw [← along_eq,← along_eq,h.zero,mul_zero,add_zero]
  have hp := h.raw.parallel.self_of_nhds
  rcases hi with rfl|rfl <;> simp [along,Fin.sum_univ_four,mix,hp.rot_zero]

theorem trace : incomingTrace M E x = incomingTrace N Y (shiftMap f x) := by
  unfold incomingTrace trN
  rw [h.horizontal (.inl rfl) (.inl rfl),h.horizontal (.inr rfl) (.inr rfl)]

end GaugeAt
end Vacuum.Geometry.Spin.Spherical.Launch
