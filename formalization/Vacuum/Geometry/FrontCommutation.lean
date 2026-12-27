module

public import Vacuum.Geometry.FrontReduced
import Mathlib.Tactic.Ring

/-! Exact commutator for the normalized, nonstationary transport
operator. The terms on the right are the signed analytic brackets
whose highest-order derivatives have already cancelled. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set Complex
open scoped Topology ContDiff

variable {x : Vec} {n : ℕ} {F G : Scalar} {E : Tetrad} {I : List Direction}

theorem turn_germ (b : Direction) (m : ℝ) (h : F =ᶠ[𝓝 x] G) :
    turn b m F x = turn b m G x := by
  simp only [turn,du,h.self_of_nhds,D_congr h]

theorem turn_add (b : Direction) (m : ℝ)
    (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G x) :
    turn b m (fun y => F y + G y) x = turn b m F x + turn b m G x := by
  simp only [turn,du,D_add _ hf hg]
  ring

theorem turns_add (m : ℝ) (hi : I.length ≤ n) (hf : ContDiffAt ℝ n F x)
    (hg : ContDiffAt ℝ n G x) :
    turns I m (fun y => F y + G y) x = turns I m F x + turns I m G x := by
  induction I generalizing x with
  | nil => rfl
  | cons b I ih =>
    have hh : turns I m (fun y => F y + G y) =ᶠ[𝓝 x]
        fun y => turns I m F y + turns I m G y := by
      filter_upwards [hf.eventually (Inputs.finite _),hg.eventually (Inputs.finite _)]
        with y hy hz
      exact ih (by simp at hi; omega) hy hz
    rw [turns,turn_germ b m hh,turn_add b m
      ((turns_regular I m (n:=1) hf (by simp at hi; omega)).differentiableAt (by simp))
      ((turns_regular I m (n:=1) hg (by simp at hi; omega)).differentiableAt (by simp))]
    rfl

theorem turns_factor (p : ℕ) (m : ℝ) (hx : x ∈ Calc.patch)
    (hi : I.length ≤ n) (hf : ContDiffAt ℝ n F x) :
    turns I m (fun y => factor p y * F y) x = factor p x * turns I m F x := by
  induction I generalizing x with
  | nil => rfl
  | cons b I ih =>
    have hh : turns I m (fun y => factor p y * F y) =ᶠ[𝓝 x]
        fun y => factor p y * turns I m F y := by
      filter_upwards [patch_open.eventually_mem hx,hf.eventually (Inputs.finite _)] with y hy hz
      exact ih hy (by simp at hi; omega) hz
    rw [turns,turn_germ b m hh,turn_factor p b m hx
      ((turns_regular I m (n:=1) hf (by simp at hi; omega)).differentiableAt (by simp))]
    rfl

theorem turns_free (p : ℕ) (m : ℝ) (hx : x ∈ Calc.patch)
    (hi : I.length ≤ n) (hf : ContDiffAt ℝ (↑(n+1:ℕ)) F x) :
    turns I m (free p F) x = free p (turns I m F) x := by
  have hg := hf.of_le (Nat.cast_le.mpr (Nat.le_succ n))
  unfold free
  rw [turns_add m hi (du_reg hf 1) (((factor_coeff p x hx).of_le (by simp)).mul hg),
    turns_factor p m hx hi hg,du_turns I m (.inr rfl) hf (by omega)]

theorem commute (p : ℕ) (m : ℝ) (hx : x ∈ Calc.patch)
    (hi : I.length ≤ n) (he : ContDiffAt ℝ n (E 1) x)
    (hf : ContDiffAt ℝ (↑(n+1:ℕ)) F x) :
    reduced p E (turns I m F) x = turns I m (reduced p E F) x +
      error I m 2 (shift E 2,F) x + error I m 3 (shift E 3,F) x := by
  have ha (i : Slot) := advect_reg i (shift_reg he i) hf
  have hd := free_reg p hx hf
  unfold reduced error
  rw [turns_add m hi (hd.add (ha 2)) (ha 3),turns_add m hi hd (ha 2),turns_free p m hx hi hf]
  ring

end Vacuum.Geometry.Spin.Spherical.Round.Front
