module

public import Vacuum.Geometry.RoundTurns
import Mathlib.Tactic.FinCases

/-!
Any conormal word acting on one ordinary angular derivative can
be expanded using the global mixed rotational words. Every atom
has at least one rotation, so the inversion never needs the mean
of the scalar component. The coefficients are smooth on the whole
physical chart. They do not depend on the solution.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex
open scoped ContDiff

namespace Transfer

def rotated (m : ℝ) (n : ℕ) (F : Family Scalar) :=
  ∃ (j : Fin 3) (I : List Direction) (J : List Slot), temporal J ∧
    I.length + J.length ≤ n ∧ F = fun f => turn (basis j) m (turns I m (iter J f))

abbrev FromTurns (m : ℝ) (n : ℕ) := Span (Repair.test n) (rotated m n)

variable {m : ℝ} {n k : ℕ} {F : Family Scalar} {i : Slot}

theorem horizontal {R : Test Scalar} {A : Atoms Scalar}
    (h : ∀ j, Span R A (fun f => turn (basis j) m (F f))) (hi : Horizontal i) :
    Span R A (fun f => du i (F f)) := by
  have hs : Calc.coeff (fun x => (scale (angles x) : ℂ)) :=
    Calc.coeff.real fun x _ => (scale_reg _ ∞).comp x angles.contDiff.contDiffAt
  have hz (j : Fin 2) : Calc.coeff (fun x => (angles x j : ℂ)) :=
    Calc.coeff.real fun x _ => (ContinuousLinearMap.proj j : Point →L[ℝ] ℝ).contDiff.contDiffAt.comp
      x angles.contDiff.contDiffAt
  rcases hi with rfl|rfl
  · apply (((h 1).neg.add ((h 2).mul (hz 1))).mul hs).congr
    exact fun f x => (turn_horizontal m (F f) x).1.symm
  · apply (((h 0).sub ((h 2).mul (hz 0))).mul hs).congr
    exact fun f x => (turn_horizontal m (F f) x).2.symm

theorem turns_base (m : ℝ) (hi : Horizontal i) : FromTurns m 0 (du i) := by
  apply horizontal (F:=id) (m:=m) _ hi
  exact fun j => Span.basic ⟨j,[],[],by simp [temporal],by simp,rfl⟩

theorem rotated_regular (hf : rotated m n F) : DiffOn (Repair.test (n+1)) F := by
  rcases hf with ⟨j,I,J,_,hl,rfl⟩
  intro f x _ h
  unfold Repair.test at h
  exact (turns_regular (basis j::I) m (n:=1)
    (iter_reg J h (n:=I.length+2) (by omega)) (by simp; omega)).differentiableAt (by simp)

theorem rotated_step (hf : rotated m n F) (i : Slot) :
    FromTurns m (n+1) (fun f => du i (F f)) := by
  rcases hf with ⟨j,I,J,ht,hl,rfl⟩
  have hh : Normal i ∨ Horizontal i := by fin_cases i <;> simp [Normal,Horizontal]
  rcases hh with hi|hi
  · have he : temporal (i::J) := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hi
      · exact ht a ha
    have ha : rotated m (n+1) (fun f => turns (basis j::I) m (iter (i::J) f)) :=
      ⟨j,I,i::J,he,by simp; omega,rfl⟩
    apply (Span.basic ha).eq
    intro f x _ h
    unfold Repair.test at h
    exact (du_turns (basis j::I) m hi (iter_reg J h (n:=I.length+2) (by omega))
      (by simp)).symm
  · apply horizontal (m:=m) _ hi
    intro a
    exact Span.basic ⟨a,basis j::I,J,ht,by simp; omega,rfl⟩

theorem rotated_weaken (hf : rotated m n F) (h : n ≤ k) : rotated m k F := by
  rcases hf with ⟨j,I,J,ht,hl,rfl⟩
  exact ⟨j,I,J,ht,hl.trans h,rfl⟩

theorem turns_step (h : FromTurns m n F) (i : Slot) :
    FromTurns m (n+1) (fun f => du i (F f)) :=
  h.derivative (Repair.scale.covers n) (fun _ => rotated_regular)
    (fun _ hf => Span.basic (rotated_weaken hf (Nat.le_succ _))) (fun _ => rotated_step) i

theorem turns_inverse (m : ℝ) (I : List Slot) (hi : Horizontal i) (h : I.length ≤ n) :
    FromTurns m n (fun f => iter I (du i f)) := by
  have he : FromTurns m I.length (fun f => iter I (du i f)) := by
    clear h
    induction I with
    | nil => exact turns_base m hi
    | cons j I ih => exact turns_step ih j
  apply he.extend
  · intro f x _ hx
    unfold Repair.test at *
    exact hx.of_le (Nat.cast_le.mpr (by omega))
  · exact fun _ hf => Span.basic (rotated_weaken hf h)

end Transfer
end Vacuum.Geometry.Spin.Spherical.Round
