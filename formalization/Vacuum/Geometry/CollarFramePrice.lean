module

public import Vacuum.Geometry.CollarCoordinate
import Mathlib.Tactic.Ring

/-! Coordinate errors paid from raw frame comparisons and first
angular clock jets. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch.CollarPoint

open Calc Filter Round Complex
open scoped Topology

theorem raw_frame (n : ℕ) (i j : Slot) :
    RTame (ledger n) true (fun p x =>
      p.Y i (shiftMap p.f x) j - field i (shiftMap p.f x) j) :=
  raw_real ((Trial.frame (n+3) i j).of_le (by omega))

theorem lift_error (n : ℕ) (i j : Slot) :
    RTame (ledger n) true (fun p x =>
      liftedFrame p.Y p.f p.z i x j - liftedFrame field p.f p.z i x j) := by
  have ht := RTame.sum Finset.univ
    (a:=fun a (p : CollarPoint n) x => mix p.z i a x *
      (p.Y a (shiftMap p.f x) j - field a (shiftMap p.f x) j))
    (fun a _ => (mix_bound n i a).mul (raw_frame n a j))
  apply RTame.congr ht
  intro p
  apply Eventually.of_forall
  intro x
  simp only [liftedFrame,Fin.sum_univ_four,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem coord_error (n : ℕ) (i j : Slot) :
    RTame (ledger n) true (fun p x => p.E i x j - lowerCoord field p.f p.z i j x) := by
  apply RTame.congr <| (lift_error n i j).sub ((((lift_error n i 2).mul
    (first_angle n (.inl rfl))).add ((lift_error n i 3).mul (first_angle n (.inr rfl)))).mul
      (RTame.const (ledger n) (axis 0 j)))
  intro p
  filter_upwards [p.frame_law i j] with x hx
  rw [hx]
  unfold lowerCoord
  ring

theorem delta_coord (n : ℕ) (j : Slot) :
    Tame (ledger n) n 0 true (fun p => deltaCoord p.E p.f p.z j) := by
  apply Tame.congr <| (coord_error n 2 j).complex (coord_error n 3 j)
  intro p
  apply Eventually.of_forall
  intro x
  dsimp only
  rw [screen_model (.inl rfl),screen_model (.inr rfl)]
  rfl

theorem delta_shift (n : ℕ) (j : Slot) :
    Tame (ledger n) n 0 true (fun p => deltaLongCoord p.E p.f p.z j) := by
  apply Tame.congr <| coord_error n 1 j
  intro p
  apply Eventually.of_forall
  intro x
  dsimp only
  rw [deltaLongCoord,Pi.sub_apply,← shift_model,ofReal_sub]
  rfl

end Vacuum.Geometry.Spin.Spherical.Launch.CollarPoint
