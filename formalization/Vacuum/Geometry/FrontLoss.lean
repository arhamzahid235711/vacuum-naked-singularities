module

public import Vacuum.Geometry.FrontRotations
import Mathlib.Tactic.Ring

/-! Differential algebra for the drift of the angular energy. The
symbolic class below forbids n+1 derivatives on either factor, while
permitting exactly n+1 in total. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set Complex
open scoped Topology ContDiff

abbrev Pair := Scalar × Scalar

def pairTest (n : ℕ) (q : Pair) (x : Vec) :=
  ContDiffAt ℝ n q.1 x ∧ ContDiffAt ℝ (↑(n+1:ℕ)) q.2 x

def joint (n : ℕ) (F : Family Pair) :=
  ∃ I J : List Slot, I.length ≤ n ∧ J.length ≤ n ∧ I.length + J.length ≤ n+1 ∧
    F = fun q x => iter I q.1 x * iter J q.2 x

abbrev Joint (n : ℕ) := Span (pairTest n) (joint n)

def advect (i : Slot) (b F : Scalar) (x : Vec) := b x * du i F x

def error (I : List Direction) (m : ℝ) (i : Slot) (q : Pair) (x : Vec) :=
  advect i q.1 (turns I m q.2) x - turns I m (advect i q.1 q.2) x

variable {n k : ℕ} {Q : Family Pair} {f : Family Scalar}

theorem paired (n : ℕ) : Covers (pairTest (n+1)) (pairTest n) := by
  intro q x _ h
  exact ((h.1.of_le (Nat.cast_le.mpr (Nat.le_succ n))).eventually (Inputs.finite _)).and
    ((h.2.of_le (Nat.cast_le.mpr (Nat.le_succ (n+1)))).eventually (Inputs.finite _))

theorem joint_diff (h : joint n Q) : DiffOn (pairTest (n+1)) Q := by
  rcases h with ⟨I,J,hI,hJ,_,rfl⟩
  intro q x _ hp
  exact (iter_diff I hp.1 (by omega)).fun_mul (iter_diff J hp.2 (by omega))

theorem joint_raise (h : joint n Q) (hk : n ≤ k) : joint k Q := by
  rcases h with ⟨I,J,hI,hJ,hc,rfl⟩
  exact ⟨I,J,by omega,by omega,by omega,rfl⟩

theorem joint_part (h : joint n Q) (i : Slot) :
    Joint (n+1) (fun q => du i (Q q)) := by
  rcases h with ⟨I,J,hI,hJ,hc,rfl⟩
  have hs (a b : List Slot) (ha : a.length ≤ n+1) (hb : b.length ≤ n+1)
      (ht : a.length + b.length ≤ n+1+1) :
      Joint (n+1) (fun q x => iter a q.1 x * iter b q.2 x) :=
    Span.basic ⟨a,b,ha,hb,ht,rfl⟩
  apply ((hs (i::I) J (by simp [hI]) (by omega) (by simp; omega)).add
    (hs I (i::J) (by omega) (by simp [hJ]) (by simp; omega))).eq
  intro q x _ hp
  exact (D_product (iter_diff I hp.1 (by omega)) (iter_diff J hp.2 (by omega)) _).symm

theorem joint_turn (h : Joint n Q) (m : ℝ) (b : Direction) :
    Joint (n+1) (fun q => turn b m (Q q)) := by
  have hx : Calc.coeff (ax b) := fun x _ => (turn_coeff b m x ∞).1
  have hy : Calc.coeff (ay b) := fun x _ => (turn_coeff b m x ∞).2.1
  have hz : Calc.coeff (az b m) := fun x _ => (turn_coeff b m x ∞).2.2
  have hu : ∀ G, joint n G → Joint (n+1) G :=
    fun _ h => Span.basic (joint_raise h (Nat.le_succ _))
  have hd := h.derivative (paired n) (fun _ => joint_diff) hu (fun _ => joint_part)
  exact (((hd 2).mul hx).add ((hd 3).mul hy)).add ((h.extend (paired n).admits hu).mul hz)

theorem joint_plain {I : List Slot} (hi : I.length ≤ 1)
    (h : Transfer.ToPlain (n+1) f) :
    Joint (n+1) (fun q x => iter I q.1 x * f q.2 x) := by
  induction h with
  | basic he =>
    rcases he with ⟨J,hJ,rfl⟩
    exact Span.basic ⟨I,J,by omega,hJ,by omega,rfl⟩
  | zero => exact Span.zero.congr (by simp)
  | add _ _ a b => exact (a.add b).congr fun _ _ => (mul_add ..).symm
  | mul hc _ a => exact (a.mul hc).congr fun _ _ => mul_left_comm ..
  | eq _ he a =>
    apply a.eq
    intro q x hx hp
    exact congrArg (_ * ·) (he _ _ hx (hp.2.of_le (Nat.cast_le.mpr (Nat.le_succ _))))

theorem plain_prefix (h : Transfer.ToPlain n f) (i : Slot) :
    Transfer.ToPlain (n+1) (fun g => du i (f g)) := by
  apply h.derivative
  · intro F x _ hf
    unfold Transfer.finiteTest at *
    exact (hf.of_le (Nat.cast_le.mpr (Nat.le_succ _))).eventually (Inputs.finite _)
  · rintro _ ⟨J,hJ,rfl⟩ F x _ hp
    unfold Transfer.finiteTest at hp
    exact iter_diff J hp (by omega)
  · rintro _ ⟨J,hJ,rfl⟩
    exact Span.basic ⟨J,by omega,rfl⟩
  · rintro _ ⟨J,hJ,rfl⟩ j
    exact Span.basic ⟨j::J,by simp [hJ],rfl⟩

end Vacuum.Geometry.Spin.Spherical.Round.Front
