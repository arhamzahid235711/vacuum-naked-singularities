module

public import Vacuum.Geometry.RoundInverse

/-!
The forward expansions. A word of total order n costs only ordinary
conormal derivatives through n. If it starts with an extra rotation,
that rotation can be paid by one extra angular derivative, with a
zero-order term only for nonzero spin.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Transfer

open Calc Complex
open scoped ContDiff

def finiteTest (n : ℕ) (f : Scalar) (x : Vec) := ContDiffAt ℝ n f x

def plain (n : ℕ) (F : Family Scalar) := ∃ J : List Slot, J.length ≤ n ∧ F = iter J

def highest (m : ℝ) (n : ℕ) (F : Family Scalar) :=
  (m ≠ 0 ∧ plain n F) ∨ ∃ i, Horizontal i ∧ ∃ J : List Slot, J.length ≤ n ∧
    F = fun f => iter J (du i f)

abbrev ToPlain (n : ℕ) := Span (finiteTest n) (plain n)

abbrev ToHighest (m : ℝ) (n : ℕ) := Span (Repair.test n) (highest m n)

variable {m : ℝ} {n k : ℕ} {F : Family Scalar} {I : List Direction} {J : List Slot}

theorem span_turn {R S : Test Scalar} {A P : Atoms Scalar} (m : ℝ) (b : Direction)
    (h : Span R A F) (hs : Covers S R)
    (hb : ∀ u, A u → DiffOn S u)
    (hc : ∀ u, A u → Span S P u)
    (hd : ∀ u, A u → ∀ i, Span S P (fun f => du i (u f))) :
    Span S P (fun f => turn b m (F f)) := by
  have hx : Calc.coeff (ax b) := fun x _ => (turn_coeff b m x ∞).1
  have hy : Calc.coeff (ay b) := fun x _ => (turn_coeff b m x ∞).2.1
  have hz : Calc.coeff (az b m) := fun x _ => (turn_coeff b m x ∞).2.2
  exact (((h.derivative hs hb hc hd 2).mul hx).add
    ((h.derivative hs hb hc hd 3).mul hy)).add ((h.extend hs.admits hc).mul hz)

theorem to_plain_step (h : ToPlain n F) (m : ℝ) (b : Direction) :
    ToPlain (n+1) (fun f => turn b m (F f)) := by
  apply span_turn m b h
  · intro f x _ hf
    unfold finiteTest at *
    exact (hf.of_le (Nat.cast_le.mpr (Nat.le_succ n))).eventually (Inputs.finite _)
  · rintro _ ⟨J,hJ,rfl⟩ f x _ hf
    unfold finiteTest at hf
    exact iter_diff J hf (by omega)
  · rintro _ ⟨J,hJ,rfl⟩
    exact Span.basic ⟨J,by omega,rfl⟩
  · rintro _ ⟨J,hJ,rfl⟩ i
    exact Span.basic ⟨i::J,by simp [hJ],rfl⟩

theorem to_plain (m : ℝ) (hi : I.length + J.length ≤ n) :
    ToPlain n (fun f => turns I m (iter J f)) := by
  have he : ToPlain (I.length + J.length) (fun f => turns I m (iter J f)) := by
    clear hi
    induction I with
    | nil => exact Span.basic ⟨J,by simp,rfl⟩
    | cons b I ih =>
      rw [List.length_cons,add_right_comm]
      exact to_plain_step ih m b
  apply he.extend
  · intro f x _ hf
    exact (show ContDiffAt ℝ n f x from hf).of_le (Nat.cast_le.mpr hi)
  · rintro _ ⟨K,hK,rfl⟩
    exact Span.basic ⟨K,hK.trans hi,rfl⟩

theorem highest_extend (h : highest m n F) (hk : n ≤ k) : highest m k F := by
  rcases h with ⟨hm,J,hJ,rfl⟩|⟨i,hi,J,hJ,rfl⟩
  · exact .inl ⟨hm,J,hJ.trans hk,rfl⟩
  · exact .inr ⟨i,hi,J,hJ.trans hk,rfl⟩

theorem to_highest_init (m : ℝ) (b : Direction) (J : List Slot) :
    ToHighest m J.length (fun f => turn b m (iter J f)) := by
  have ha (i : Slot) (hi : Horizontal i) :
      ToHighest m J.length (fun f => du i (iter J f)) := by
    have hb : highest m J.length (fun f => iter J (du i f)) :=
      .inr ⟨i,hi,J,le_rfl,rfl⟩
    apply (Span.basic hb).eq
    exact fun f x _ hf => (iter_du i J hf).symm
  have hz : ToHighest m J.length (fun f x => az b m x * iter J f x) := by
    by_cases hm : m = 0
    · exact Span.zero.congr (by simp [az,hm])
    have hh : highest m J.length (iter J) := .inl ⟨hm,J,le_rfl,rfl⟩
    exact (Span.basic hh).mul (fun x _ => (turn_coeff b m x ∞).2.2)
  exact (((ha 2 (.inl rfl)).mul (fun x _ => (turn_coeff b m x ∞).1)).add
    ((ha 3 (.inr rfl)).mul (fun x _ => (turn_coeff b m x ∞).2.1))).add hz

theorem to_highest_step (h : ToHighest m n F) (b : Direction) :
    ToHighest m (n+1) (fun f => turn b m (F f)) := by
  apply span_turn m b h (Repair.scale.covers n)
  · intro u hu f x _ hf
    change ContDiffAt ℝ (↑(n+1+1:ℕ)) f x at hf
    rcases hu with ⟨_,J,hJ,rfl⟩|⟨i,_,J,hJ,rfl⟩
    · exact iter_diff J hf (by omega)
    · exact iter_diff J (du_reg hf i) (by omega)
  · exact fun _ hu => Span.basic (highest_extend hu (Nat.le_succ _))
  · intro u hu j
    rcases hu with ⟨hm,J,hJ,rfl⟩|⟨i,hi,J,hJ,rfl⟩
    · exact Span.basic (.inl ⟨hm,j::J,by simp [hJ],rfl⟩)
    · exact Span.basic (.inr ⟨i,hi,j::J,by simp [hJ],rfl⟩)

theorem to_highest (m : ℝ) (b : Direction) (hi : I.length + J.length ≤ n) :
    ToHighest m n (fun f => turn b m (turns I m (iter J f))) := by
  have he : ToHighest m (I.length + J.length) (fun f => turn b m (turns I m (iter J f))) := by
    clear hi
    induction I generalizing b with
    | nil => simpa [turns] using to_highest_init m b J
    | cons a I ih =>
      rw [List.length_cons,add_right_comm]
      exact to_highest_step (ih a) b
  apply he.extend
  · intro f x _ hf
    unfold Repair.test at *
    exact hf.of_le (Nat.cast_le.mpr (by omega))
  · exact fun _ hu => Span.basic (highest_extend hu hi)

end Vacuum.Geometry.Spin.Spherical.Round.Transfer
