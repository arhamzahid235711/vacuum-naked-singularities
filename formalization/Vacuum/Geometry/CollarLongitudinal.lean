module

public import Vacuum.Geometry.CollarModel
import Mathlib.Tactic.Ring

/-! Outer initial data for the incoming boost, screen spin and
longitudinal connection, at full conormal order. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch.CollarPoint

open Calc Filter Round Complex
open scoped Topology

variable {n : ℕ}

theorem raw_real {H J : Trial (n+3) → Vec → ℝ}
    (h : RClose (Trial.base (n+3)) n H J) :
    RTame (ledger n) true (fun p x => H p.rawTrial (shiftMap p.f x) -
      J p.rawTrial (shiftMap p.f x)) := by
  unfold RTame
  simp only [ofReal_sub]
  exact raw_error h

theorem raw_rot (n : ℕ) (i j k : Slot) :
    RTame (ledger n) true (fun p x => rot p.N p.Y i j k (shiftMap p.f x) -
      rot spacetime field i j k (shiftMap p.f x)) :=
  raw_real (Trial.rotation (show n+1 ≤ n+3 by omega) i j k)

theorem along_error (n : ℕ) (i j k : Slot) :
    RTame (ledger n) true (fun p x => along p.N p.Y p.f p.z i j k x -
      along spacetime field p.f p.z i j k x) := by
  simp only [along,← Finset.sum_sub_distrib,← mul_sub]
  apply RTame.sum
  intro a _
  exact RTame.mul (mix_bound n i a) (raw_rot n a j k)

theorem boost_error (n : ℕ) (i : Slot) :
    RTame (ledger n) true (fun p x => boost p.M p.E i x -
      movedBoost spacetime field p.f p.z i x) := by
  have hz {j : Slot} (hj : Horizontal j) : RTame (ledger n) false (fun p => p.z j) :=
    slope_bound n hj
  apply RTame.congr <| (((along_error n i 0 1).neg.div 2).sub
    ((hz (.inl rfl)).mul (along_error n i 0 2))).sub ((hz (.inr rfl)).mul (along_error n i 0 3))
  intro p
  filter_upwards [p.gauge] with x hx
  rw [hx.boost_move]
  unfold movedBoost
  ring

theorem spin_error (n : ℕ) (i : Slot) :
    RTame (ledger n) true (fun p x => rot p.M p.E i 2 3 x -
      movedSpin spacetime field p.f p.z i x) := by
  have hz {j : Slot} (hj : Horizontal j) : RTame (ledger n) false (fun p => p.z j) :=
    slope_bound n hj
  apply RTame.congr <| ((along_error n i 2 3).add
    ((hz (.inl rfl)).mul (along_error n i 0 3))).sub ((hz (.inr rfl)).mul (along_error n i 0 2))
  intro p
  filter_upwards [p.gauge] with x hx
  rw [hx.spin_move]
  unfold movedSpin
  ring

theorem raw_near (p : CollarPoint n) : ∀ᶠ x in 𝓝 p.x, shiftMap p.f x ∈ region :=
  p.overlap.iso.smooth.continuousAt.eventually (region_open.eventually_mem p.rawTrial.inside)

theorem delta_boost (n : ℕ) :
    Tame (ledger n) n 0 true (fun p => deltaBoost p.M p.E p.f p.z) := by
  apply Tame.congr <| (boost_error n 2).complex (boost_error n 3)
  intro p
  filter_upwards [p.raw_near] with x hx
  rw [deltaBoost,Pi.sub_apply,← PolarModel.boost hx]
  rfl

theorem delta_spin (n : ℕ) :
    Tame (ledger n) n 0 true (fun p => deltaSpin p.M p.E p.f p.z) := by
  apply Tame.congr <| (spin_error n 3).complex (spin_error n 2)
  intro p
  filter_upwards [p.raw_near] with x hx
  rw [deltaSpin,Pi.sub_apply,← PolarModel.spin hx]
  rfl

theorem delta_long (n : ℕ) :
    Tame (ledger n) n 0 true (fun p => deltaLong p.M p.E p.f p.z) := by
  apply Tame.congr <| (boost_error n 1).complex (spin_error n 1)
  intro p
  filter_upwards [p.raw_near] with x hx
  rw [deltaLong,Pi.sub_apply,← PolarModel.long hx]
  rfl

end Vacuum.Geometry.Spin.Spherical.Launch.CollarPoint
