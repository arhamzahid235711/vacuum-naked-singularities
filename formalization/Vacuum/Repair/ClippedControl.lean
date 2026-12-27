module

public import Vacuum.Repair.LocalCut

/-!
# Local square bounds for clipped products at every integer order
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {m n : ℕ} {p x : Space} {b K e : ℝ} {f g : Scalar}

lemma Clip.test (h : Clip m p b K g) (k : LocalL2 n p b e f) : Test (g*f) :=
  ⟨h.mul_smooth k,(HasCompactSupport.intro (isCompact_closedBall ..) h.outer).mul_right⟩

lemma Clip.mul_l2 (h : Clip m p b K g) (k : LocalL2 n p b e f) :
    L2Bound (K*e) (g*f) := by
  have ht := h.test k
  refine ⟨ht,mul_nonneg h.nonneg k.nonneg,?_⟩
  rw [mul_pow,square]
  have hi : IntegrableOn (fun y => f y * f y) (closedBall p b) :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall ..) fun y hy =>
      ((k.smooth y hy).continuousAt.mul (k.smooth y hy).continuousAt).continuousWithinAt
  have hs : ∀ y ∉ closedBall p b, (g*f) y ^ 2 = 0 := fun y hy => by
    simp [h.outer y hy]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  apply (setIntegral_mono_on ht.sq.integrableOn (hi.const_mul (K^2))
    measurableSet_closedBall ?_).trans
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (k.bound [] (Nat.zero_le _)) (sq_nonneg _)
  intro y _
  rw [Pi.mul_apply,mul_pow,← sq]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr
    ((h.bound [] (Nat.zero_le _) y).trans (le_abs_self _))) (sq_nonneg _)

theorem clip_control (w : Word) (h : Clip w.length p b K g) (k : LocalL2 w.length p b e f) :
    L2Bound (2^w.length * K * e) (jet w (g*f)) := by
  induction w using List.reverseRecOn generalizing f g with
  | nil =>
    simp only [List.length_nil,pow_zero,one_mul,jet_nil]
    exact h.mul_l2 k
  | append_singleton w i ih =>
    rw [List.length_append,List.length_singleton] at h k
    have h' := h.step le_rfl i
    have k' := k.step le_rfl i
    have hl := ih h' (k.restrict (Nat.le_succ _))
    have hr := ih (h.restrict (Nat.le_succ _)) k'
    rw [jet_append,jet_cons,jet_nil,h.mul_diff k,jet_add_smooth (h'.mul_smooth k) (h.mul_smooth k'),
      List.length_append,List.length_singleton]
    convert hl.add hr using 1
    ring

lemma translated_clip (p x : Space) (b s : ℝ) (hs : 0 < s) (hx : ‖x-p‖ + 5/4*s ≤ b) (m : ℕ) :
    Clip m p b (jetPeak (gate s) m) (move (-x) (gate s)) := by
  refine ⟨move_smooth (gate_smooth _) _,(jetPeak_pos ..).le,?_,?_⟩
  · intro y hy
    rw [mem_closedBall,dist_eq_norm,not_le] at hy
    have hh := norm_sub_le (y-x) (p-x)
    rw [sub_sub_sub_cancel_right,norm_sub_rev p x] at hh
    change gate s (y + -x) = 0
    exact gate_outside hs (by rw [← sub_eq_add_neg]; linarith)
  intro w hw y
  rw [move_jet (gate_smooth _)]
  exact jetPeak_bound (contDiff_infty.mp (gate_smooth _) m) (gate_compact hs) w hw _


end Wave
end Vacuum.Repair
