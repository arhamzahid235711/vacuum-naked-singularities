module

public import Vacuum.Exterior.AxisODE

/-!
# Uniqueness without bounds on a competing affine solution
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Sheet
open Vacuum.Exterior.ODE

variable {Y : ℝ} (h : 0 ≤ Y) {M : ODE.Path Y Screen} {g : Screen} {C : ℝ}

def action (M : ODE.Path Y Screen) : Coeff Y Screen :=
  ContinuousLinearMap.compLeftContinuous ℝ _
    (ContinuousLinearMap.compL ℝ Screen Screen Screen ((2:ℝ) • average)) (left M)

theorem action_budget (M : ODE.Path Y Screen) :
    mass h (action M) ≤ 2 * budget h M := by
  rw [budget,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on h ((lift_cont h (action M)).norm.intervalIntegrable _ _)
    ((continuous_const.mul (continuous_const.add
      ((lift_cont h M).norm.pow 2))).intervalIntegrable _ _) ?_
  intro t _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro G
  change ‖(2:ℝ) • sym (lift h M t * G)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (norm_sym _).trans ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
  nlinarith [sq_nonneg (‖lift h M t‖ - 1/2)]

theorem sym_smul (r : ℝ) (A : Screen) : sym (r • A) = r • sym A := by
  simp only [sym,Matrix.transpose_smul,← smul_add,smul_comm r (1/2:ℝ)]

variable {h} {G : ℝ → Screen} {θ : ℝ → ℝ}

namespace Regime
variable (R : Regime h M g C)
include R

theorem unique_shape {F : ℝ → Screen} (hi : F 0 = g)
    (hd : ∀ t ∈ Icc 0 Y, HasDerivWithinAt F
      ((2:ℝ) • sym (lift h M t * F t)) (Icc 0 Y) t)
    {t : ℝ} (ht : t ∈ Icc 0 Y) : F t = lift h (shape h M g) t := by
  have hm : mass h (action M) < 1 := (action_budget h M).trans_lt (by linarith [R.little])
  have he := eq_solution h hm (f := F) hd ht
  have hs := eq_solution h hm (f := lift h (shape h M g))
    (fun _ hx => shape_deriv h (trans g R.metric) R.short_shape hx) ht
  have hi' : lift h (shape h M g) 0 = g :=
    (lift_val h _ ⟨0,le_rfl,h⟩).trans (shape_initial h R.short_shape _)
  rw [he,hi,hs,hi']

end Regime

namespace Equations
variable (A : Equations h M g C G θ)

def profile (A : Equations h M g C G θ) : ODE.Path Y ℝ :=
  ⟨fun t => θ t, continuousOn_iff_continuous_domRestrict.mp
    (show ContinuousOn θ (Icc 0 Y) from fun t ht => (A.focus t ht).continuousWithinAt)⟩

def p (A : Equations h M g C G θ) := primitive h A.profile

theorem dp {t : ℝ} (ht : t ∈ Icc 0 Y) : HasDerivAt A.p (θ t) t := by
  have he := primitive_deriv h A.profile t
  rw [lift_val h _ (⟨t,ht⟩ : Icc (0:ℝ) Y)] at he
  exact he

theorem start_p : A.p 0 = 0 := by simp [p,primitive]

theorem normalized (R : Regime h M g C) {t : ℝ} (ht : t ∈ Icc 0 Y) :
    Real.exp (-A.p t) • G t = lift h (shape h M g) t := by
  refine R.unique_shape (F := fun x => Real.exp (-A.p x) • G x)
    (by simp [A.start_p,A.start]) ?_ ht
  intro x hx
  have hd := (A.dp hx).neg.exp.hasDerivWithinAt.smul (A.metric x hx)
  convert! hd using 1
  rw [Matrix.mul_smul,sym_smul,smul_comm (2:ℝ),smul_add,mul_neg,neg_smul]
  simp only [Pi.neg_apply,smul_smul]
  abel


include A
theorem equal_cost (R : Regime h M g C) {x : ℝ} (hx : x ∈ Icc 0 Y) :
    cost (lift h M x) (G x) = lift h (density h M g) x := by
  rw [← cost_scale _ (A.positive x hx) (Real.exp_pos (-A.p x)),A.normalized R hx]
  exact (density_val h R.short_shape R.trace _ _).symm

def r (A : Equations h M g C G θ) (x : ℝ) := Real.exp (A.p x / 2)

theorem dr {x : ℝ} (hx : x ∈ Icc 0 Y) : HasDerivAt A.r (A.r x * (θ x / 2)) x :=
  ((A.dp hx).div_const 2).exp

theorem same_state (R : Regime h M g C) {t : ℝ} (ht : t ∈ Icc 0 Y) :
    (A.r t,A.r t * (θ t / 2)) = lift h (state h M g C) t := by
  let f : ℝ → State := fun t => (A.r t,A.r t * (θ t / 2))
  have hd : ∀ x ∈ Icc 0 Y, HasDerivWithinAt f (lift h (system h M g) x (f x)) (Icc 0 Y) x := by
    intro x hx
    have ds := A.focus x hx
    rw [A.equal_cost R hx] at ds
    have d := (A.dr hx).hasDerivWithinAt (s := Icc 0 Y)
    refine d.prodMk ?_
    change HasDerivWithinAt (fun t => A.r t * (θ t / 2))
      ((-lift h (density h M g) x/2) * A.r x) (Icc 0 Y) x
    convert! d.fun_mul (ds.div_const 2) using 1
    ring
  have hi : f 0 = (1,C/2) := by simp [f,r,A.start_p,A.value]
  have he := eq_solution h R.short hd ht
  rw [hi] at he
  exact he.trans (lift_val h _ ⟨t,ht⟩).symm

theorem unique (R : Regime h M g C) (t : ℝ) (ht : t ∈ Icc 0 Y) :
    G t = cut h M g C t ∧ θ t = expansion h M g C t := by
  have he := A.same_state R ht
  have hr : rad h M g C t = A.r t := congrArg Prod.fst he.symm
  have hs : speed h M g C t = A.r t * (θ t / 2) := congrArg Prod.snd he.symm
  have hp := R.rad_pos t
  rw [hr] at hp
  constructor
  · rw [cut,hr,← A.normalized R ht,smul_smul,r,pow_two,← Real.exp_add,← Real.exp_add]
    simp
  · rw [expansion,hr,hs]
    field_simp

end Equations
end Sheet
end Vacuum.Exterior
