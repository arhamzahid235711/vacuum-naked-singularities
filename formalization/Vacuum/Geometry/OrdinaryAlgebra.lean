module

public import Vacuum.Geometry.OrdinaryBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Algebra of the coordinate estimates used to invert the frame
in a regular annulus. The reciprocal only requires a zeroth-order
lower bound. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.Ordinary

open Filter Set
open scoped Topology

variable {S : Set Vec} {f g : ℕ → Vec → ℝ} {k : ℕ}

theorem constant (c : ℝ) : Ordinary k (fun _ _ => c) S := by
  induction k generalizing c with
  | zero =>
    exact assemble (Eventually.of_forall fun _ _ _ => contDiffAt_const)
      ⟨|c|,abs_nonneg _,Eventually.of_forall fun _ _ _ => le_rfl⟩ fun _ h => by omega
  | succ k ih =>
    refine assemble (Eventually.of_forall fun _ _ _ => contDiffAt_const)
      ⟨|c|,abs_nonneg _,Eventually.of_forall fun _ _ _ => le_rfl⟩ ?_
    rintro m hm i
    obtain rfl : m = k := by omega
    exact (ih 0).congr (Eventually.of_forall fun _ _ _ => Eventually.of_forall fun _ => D_const ..)

theorem add (h : Ordinary k f S) (h' : Ordinary k g S) :
    Ordinary k (fun j x => f j x + g j x) S := by
  induction k generalizing f g <;> apply assemble
  all_goals try
    filter_upwards [h.regular,h'.regular] with j hj hj' x hx
    exact (hj x hx).add (hj' x hx)
  all_goals try
    obtain ⟨A,hA,ha⟩ := h.value
    obtain ⟨B,hB,hb⟩ := h'.value
    refine ⟨A+B,add_nonneg hA hB,?_⟩
    filter_upwards [ha,hb] with j hj hj' x hx
    exact (abs_add_le ..).trans (add_le_add (hj x hx) (hj' x hx))
  · intro m hm; omega
  case succ.hd k ih =>
    rintro m hm i
    obtain rfl : m = k := by omega
    apply (ih (h.dir i) (h'.dir i)).congr
    filter_upwards [h.regular,h'.regular] with j hj hj' x hx
    filter_upwards [(hj x hx).eventually (Inputs.finite _),
      (hj' x hx).eventually (Inputs.finite _)] with y hy hy'
    exact D_add _ (hy.differentiableAt (by simp)) (hy'.differentiableAt (by simp))

theorem mul (h : Ordinary k f S) (h' : Ordinary k g S) :
    Ordinary k (fun j x => f j x * g j x) S := by
  induction k generalizing f g <;> apply assemble
  all_goals try
    filter_upwards [h.regular,h'.regular] with j hj hj' x hx
    exact (hj x hx).mul (hj' x hx)
  all_goals try
    obtain ⟨A,hA,ha⟩ := h.value
    obtain ⟨B,hB,hb⟩ := h'.value
    refine ⟨A*B,mul_nonneg hA hB,?_⟩
    filter_upwards [ha,hb] with j hj hj' x hx
    rw [abs_mul]
    exact mul_le_mul (hj x hx) (hj' x hx) (abs_nonneg _) hA
  · intro m hm; omega
  case succ.hd k ih =>
    rintro m hm i
    obtain rfl : m = k := by omega
    apply ((ih (h.lower (Nat.le_succ _)) (h'.dir i)).add
      (ih (h'.lower (Nat.le_succ _)) (h.dir i))).congr
    filter_upwards [h.regular,h'.regular] with j hj hj' x hx
    filter_upwards [(hj x hx).eventually (Inputs.finite _),
      (hj' x hx).eventually (Inputs.finite _)] with y hy hy'
    exact DFunLike.congr_fun (fderiv_fun_mul (hy.differentiableAt (by simp))
      (hy'.differentiableAt (by simp))) _

theorem sub (h : Ordinary k f S) (h' : Ordinary k g S) :
    Ordinary k (fun j x => f j x - g j x) S := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add ((constant (-1)).mul h')

theorem D_recip {a : Vec → ℝ} {x : Vec} (ha : DifferentiableAt ℝ a x)
    (hn : a x ≠ 0) (i : Slot) :
    D (axis i) (fun y => (a y)⁻¹) x = -1 * ((a x)⁻¹ * ((a x)⁻¹ * D (axis i) a x)) := by
  rw [show (fun y => (a y)⁻¹) = (fun r : ℝ => r⁻¹) ∘ a from rfl,
    D_comp _ (show DifferentiableAt ℝ (fun r : ℝ => r⁻¹) (a x) from differentiableAt_id.inv hn) ha]
  rw [D,fderiv_inv]
  simp only [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,← inv_pow]
  ring

theorem inverse {a : ℝ} (h : Ordinary k f S) (ha : 0 < a)
    (hl : ∀ᶠ j in atTop, ∀ x ∈ S, a ≤ |f j x|) :
    Ordinary k (fun j x => (f j x)⁻¹) S := by
  induction k <;> apply assemble
  all_goals try
    filter_upwards [h.regular,hl] with j hj hj' x hx
    exact (hj x hx).inv (abs_pos.mp (ha.trans_le (hj' x hx)))
  all_goals try
    refine ⟨a⁻¹,by positivity,?_⟩
    filter_upwards [hl] with j hj x hx
    rw [abs_inv]
    exact inv_anti₀ ha (hj x hx)
  · intro m hm; omega
  case succ.hd k ih =>
    rintro m hm i
    obtain rfl : m = k := by omega
    have hi := ih (h.lower (Nat.le_succ _))
    apply ((constant (-1)).mul (hi.mul (hi.mul (h.dir i)))).congr
    filter_upwards [h.regular,hl] with j hj hj' x hx
    have hn := (hj x hx).continuousAt.eventually_ne (abs_pos.mp (ha.trans_le (hj' x hx)))
    filter_upwards [(hj x hx).eventually (Inputs.finite _),hn] with y hy hy'
    exact D_recip (hy.differentiableAt (by simp)) hy' _

end Vacuum.Geometry.Spin.Spherical.Calc.Ordinary
