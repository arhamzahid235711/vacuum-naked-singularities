module

public import Vacuum.Geometry.FrontLoss
import Mathlib.Tactic.Ring

/-! Actual Lie derivative bracket of a moving shift with angular
spin derivatives. Cancellation occurs before taking a norm, including
the derivative of the polarization correction. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set Complex
open scoped Topology ContDiff

variable {x : Vec} {B F G : Scalar} {n : ℕ} {I : List Direction}

theorem turn_sub (b : Direction) (m : ℝ)
    (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G x) :
    turn b m (fun y => F y - G y) x = turn b m F x - turn b m G x := by
  simp only [turn,du,D_sub _ hf hg]
  ring

theorem partial_turn (b : Direction) (m : ℝ) (i : Slot) (hf : ContDiffAt ℝ 2 F x) :
    du i (turn b m F) x = du i (ax b) x * du 2 F x + du i (ay b) x * du 3 F x +
      du i (az b m) x * F x + turn b m (du i F) x := by
  obtain ⟨hx,hy,hz⟩ := turn_coeff b m x 1
  have ha := hx.differentiableAt one_ne_zero
  have hc := hy.differentiableAt one_ne_zero
  have hd := hz.differentiableAt one_ne_zero
  have he := hf.differentiableAt (by simp)
  have hr : ContDiffAt ℝ (↑(1+1:ℕ)) F x := by simpa using hf
  have ht (j : Slot) := (du_reg hr j).differentiableAt (by simp)
  unfold turn
  rw [du,D_add _ ((ha.fun_mul (ht 2)).fun_add (hc.fun_mul (ht 3))) (hd.fun_mul he),
    D_add _ (ha.fun_mul (ht 2)) (hc.fun_mul (ht 3)),D_product ha (ht 2),
    D_product hc (ht 3),D_product hd he,du_commute 2 i hf,du_commute 3 i hf]
  unfold du
  ring

theorem step_bracket (b : Direction) (m : ℝ) (i : Slot)
    (hb : DifferentiableAt ℝ B x) (hf : ContDiffAt ℝ 2 F x) :
    advect i B (turn b m F) x - turn b m (advect i B F) x =
      du i (ax b) x * (B x * du 2 F x) + du i (ay b) x * (B x * du 3 F x) +
      du i (az b m) x * (B x * F x) -
      ax b x * (du 2 B x * du i F x) - ay b x * (du 3 B x * du i F x) := by
  have hr : ContDiffAt ℝ (↑(1+1:ℕ)) F x := by simpa using hf
  have ht := (du_reg hr i).differentiableAt (by simp)
  unfold advect
  rw [partial_turn b m i hf]
  have hh (j : Slot) : du j (fun y => B y * du i F y) x =
      du j B x * du i F x + B x * du j (du i F) x := D_product hb ht _
  simp only [turn,hh]
  ring

theorem bracket_control (b : Direction) (m : ℝ) (i : Slot) (hi : I.length ≤ n) :
    Joint (n+1) (fun q x => advect i q.1 (turn b m (turns I m q.2)) x -
      turn b m (advect i q.1 (turns I m q.2)) x) := by
  have hp : Transfer.ToPlain n (turns I m) :=
    Transfer.to_plain (J:=[]) m (by simpa using hi)
  have hp' : Transfer.ToPlain (n+1) (turns I m) :=
    Transfer.to_plain (J:=[]) m (by simp; omega)
  have hj (a : Slot) := joint_plain (I:=[]) (by simp) (plain_prefix hp a)
  have hk (a : Slot) := joint_plain (I:=[a]) (by simp) (plain_prefix hp i)
  have hh := joint_plain (I:=[]) (by simp) hp'
  have hx : Calc.coeff (ax b) := fun x _ => (turn_coeff b m x ∞).1
  have hy : Calc.coeff (ay b) := fun x _ => (turn_coeff b m x ∞).2.1
  have hz : Calc.coeff (az b m) := fun x _ => (turn_coeff b m x ∞).2.2
  apply (((((hj 2).mul (hx.derivative i)).add ((hj 3).mul (hy.derivative i))).add
    (hh.mul (hz.derivative i))).sub ((hk 2).mul hx) |>.sub ((hk 3).mul hy)).eq
  intro q x _ hq
  have ht := turns_regular I m (n:=2) hq.2 (by omega)
  rw [Nat.cast_ofNat] at ht
  exact (step_bracket b m i (hq.1.differentiableAt (by simp)) ht).symm

theorem error_joint (I : List Direction) (m : ℝ) (i : Slot) :
    Joint I.length (error I m i) := by
  induction I with
  | nil => exact Span.zero.congr fun _ _ => (sub_self _).symm
  | cons b I ih =>
    apply ((joint_turn ih m b).add (bracket_control b m i (I:=I) le_rfl)).eq
    intro q y _ hq
    have ht := turns_regular I m (n:=1+1) hq.2 (by omega)
    have hg : DifferentiableAt ℝ (advect i q.1 (turns I m q.2)) y :=
      (hq.1.differentiableAt (by simp)).fun_mul ((du_reg ht i).differentiableAt (by simp))
    have hk : ContDiffAt ℝ (↑(I.length+1:ℕ)) (advect i q.1 q.2) y :=
      hq.1.mul (du_reg hq.2 i)
    have hr := (turns_regular I m (n:=1) hk (by omega)).differentiableAt (by simp)
    unfold error
    rw [turn_sub b m hg hr,turns,turns]
    ring

end Vacuum.Geometry.Spin.Spherical.Round.Front
