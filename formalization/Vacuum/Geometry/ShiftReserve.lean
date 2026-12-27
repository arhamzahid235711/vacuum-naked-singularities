module

public import Vacuum.Geometry.SlopePrice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The remaining derivative of the moving origin and the lower
tilt bound. The latter does not require a derivative of the tilt
from the collar. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical

open Calc MeasureTheory Filter Set Complex

namespace Calc

variable {x : Vec} {n : ℕ} {F : Scalar}

theorem front_assemble (hx : x 0 = 0) (hf : ContDiffAt ℝ (↑(n+1:ℕ)) F x) :
    sumSq (n+1) F x ≤ (bundle (n+1)).card *
      (sumSq n F x + sumSq n (du 1 F) x + angularSum n F x) := by
  let Q := sumSq n F x + sumSq n (du 1 F) x + angularSum n F x
  have ha : sumSq n F x ≤ Q := (le_add_of_nonneg_right (sumSq_nonneg ..)).trans
      (le_add_of_nonneg_right (angularSum_nonneg ..))
  have hb : sumSq n (du 1 F) x ≤ Q := (le_add_of_nonneg_left (sumSq_nonneg ..)).trans
      (le_add_of_nonneg_right (angularSum_nonneg ..))
  have hu : angularSum n F x ≤ Q := le_add_of_nonneg_left
    (add_nonneg (sumSq_nonneg ..) (sumSq_nonneg ..))
  apply (Finset.sum_le_sum (s:=bundle (n+1)) (g:=fun _ => Q) ?_).trans_eq
  · rw [Finset.sum_const,nsmul_eq_mul]
  intro I hI
  have hi := (mem_bundle _ _).mp hI
  cases I with
  | nil => exact (sumSq_ge (I:=[]) (Nat.zero_le _) _ _).trans ha
  | cons i I =>
    obtain ⟨w,hw,he,he'⟩ := iter_outer hf hi (List.mem_cons_self)
    have hh := sumSq_ge (Nat.le_of_succ_le_succ hw) (du i F) x
    fin_cases i
    · rw [he]
      change normSq (du 0 (iter w F) x) ≤ Q
      rw [du,conormal,ite_eq_left rfl,hx,zero_smul,D,map_zero,normSq_zero]
      exact (sumSq_nonneg ..).trans ha
    · exact (congrArg normSq he').trans_le (hh.trans hb)
    · exact (congrArg normSq he').trans_le
        (hh.trans ((le_add_of_nonneg_right (sumSq_nonneg ..)).trans hu))
    · exact (congrArg normSq he').trans_le
        (hh.trans ((le_add_of_nonneg_left (sumSq_nonneg ..)).trans hu))

theorem angular_by_high (n : ℕ) (f : Scalar) (x : Vec) :
    angularSum n f x ≤ (2*(bundle n).card) * sumSq (n+1) f x := by
  rw [mul_assoc,two_mul]
  exact add_le_add (sumSq_direction ..) (sumSq_direction ..)

end Calc

namespace Round

variable {M : Lorentz} {E : Tetrad} {f : Vec → ℝ} {z : Slopes}
    {n : ℕ} {a b e B A D : ℝ}

theorem StepBudget.shift_reserve (h : StepBudget n M E f z (RatioBand.strip a b) e B)
    (hs : SignedBand a b) (hc : ClockGain n M E f z (RatioBand.strip a b) A)
    (hf : ShiftBound n f D) :
    cutMass 0 (sumSq (n+1) (liftReal f)) ≤ (bundle (n+1)).card *
      (D+A+cutMass 0 (angularSum n (liftReal f))) := by
  have hu := h.front_shift hs.zero
  have hl := (hu.lower (Nat.le_succ n)).finite
  have hd := (hu.direction 1).finite
  have ha := h.angle_cont hs le_rfl
  have ht : cutMass 0 (sumSq n (du 1 (liftReal f))) ≤ A := by
    rw [lift_du (fun _ hv _ hy => (h.tilted _ (hs.front hv hy)).shift)]
    have hh : FrontContinuous (sumSq n (liftReal (Vacuum.Geometry.D (axis 1) f))) :=
      fun _ hv _ hy => sumSq_cont (h.tilted _ (hs.front hv hy)).time_regular
    exact (hh.compare (h.front_cont hs) fun _ _ _ _ =>
      le_add_of_nonneg_right (sumSq_nonneg ..)).trans hc.tilt
  refine (hu.finite.compare (((hl.add hd).add ha).scale _) (fun v hv y hy =>
    front_assemble rfl (hu _ hv _ hy))).trans ?_
  rw [scale_cut,add_cut (hl.add hd) ha,add_cut hl hd]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hf.full ht) le_rfl)
    (Nat.cast_nonneg _)

theorem slope_low (n : ℕ) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧
    ∀ {a b M E f z e B A D}, SignedBand a b →
      StepBudget (n+1) M E f z (RatioBand.strip a b) e B →
      ClockGain (n+1) M E f z (RatioBand.strip a b) A → ShiftBound (n+1) f D →
      B^2 ≤ η →
      cutMass 0 (sumSq n (slope z)) ≤ C*(A+5*B^4+2*(bundle n).card*D) := by
  obtain ⟨η,C,_,hη,hC,_,he⟩ := slope_recovery (Nat.le_succ n)
  refine ⟨η,C,hη,hC,?_⟩
  intro a b M E f z e B A D hs h hc hf hb
  refine (he hs h hc hb).1.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC)
  have hu := ((h.front_shift hs.zero).lower (Nat.le_succ (n+1))).finite
  apply ((h.angle_cont hs (Nat.le_succ n)).compare (hu.scale (2*(bundle n).card))
    (fun _ _ _ _ => angular_by_high ..)).trans
  rw [scale_cut]
  exact mul_le_mul_of_nonneg_left hf.full (by positivity)

end Round

end Vacuum.Geometry.Spin.Spherical
