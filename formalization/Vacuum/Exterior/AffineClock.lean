module

public import Vacuum.Exterior.AxisUnique
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# From the optical variable to the affine equation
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

/-- κ stays fixed during the approximation. The exponent 1/2 below is
only a common margin for the change of variables. -/
structure Clock where
  κ : ℝ
  a : ℝ
  tilt : 0 ≤ κ
  slow : κ ≤ 1/4
  positive : 0 < a

namespace Clock
variable (c : Clock)

def α := 1 - 2*c.κ
def y (v : ℝ) := v^c.α / c.α
def v (t : ℝ) := (c.α * t)^(c.α⁻¹)
def length := c.y c.a

theorem lower : 1/2 ≤ c.α := by unfold α; linarith [c.slow]
theorem upper : c.α ≤ 1 := by unfold α; linarith [c.tilt]
theorem pos : 0 < c.α := lt_of_lt_of_le (by norm_num) c.lower

theorem y_pos {t : ℝ} (ht : 0 < t) : 0 < c.y t :=
  div_pos (Real.rpow_pos_of_pos ht _) c.pos

theorem length_pos : 0 < c.length := c.y_pos c.positive

theorem cont : Continuous c.y := (Real.continuous_rpow_const c.pos.le).div_const _

theorem back : Continuous c.v :=
  (Real.continuous_rpow_const (inv_nonneg.mpr c.pos.le)).comp (continuous_const.mul continuous_id)

theorem deriv {t : ℝ} (ht : 0 < t) : HasDerivAt c.y (t^(-2*c.κ)) t := by
  convert! (Real.hasDerivAt_rpow_const (p := c.α) (.inl ht.ne')).div_const c.α using 1
  rw [show c.α - 1 = -2*c.κ by unfold α; ring]
  field_simp [c.pos.ne']

theorem zero : c.y 0 = 0 := by simp [y, Real.zero_rpow c.pos.ne']

theorem inverse {t : ℝ} (ht : 0 ≤ t) : c.v (c.y t) = t := by
  rw [v,y,mul_div_cancel₀ _ c.pos.ne',← Real.rpow_mul ht,mul_inv_cancel₀ c.pos.ne',
    Real.rpow_one]

theorem right {t : ℝ} (ht : 0 ≤ t) : c.y (c.v t) = t := by
  rw [v,y,← Real.rpow_mul (mul_nonneg c.pos.le ht),inv_mul_cancel₀ c.pos.ne',
    Real.rpow_one,mul_div_cancel_left₀ _ c.pos.ne']

theorem image : MapsTo c.y (Icc 0 c.a) (Icc 0 c.length) := by
  intro t ht
  exact ⟨div_nonneg (Real.rpow_nonneg ht.left _) c.pos.le,div_le_div_of_nonneg_right
    (Real.rpow_le_rpow ht.left ht.right c.pos.le) c.pos.le⟩

theorem inverse_image : MapsTo c.v (Icc 0 c.length) (Icc 0 c.a) := by
  intro t ht
  refine ⟨Real.rpow_nonneg (mul_nonneg c.pos.le ht.1) _,?_⟩
  calc
    _ ≤ c.v c.length :=
      Real.rpow_le_rpow (mul_nonneg c.pos.le ht.1) (mul_le_mul_of_nonneg_left ht.2 c.pos.le)
        (inv_nonneg.mpr c.pos.le)
    _ = c.a := c.inverse c.positive.le

def atAffine : C(Icc (0:ℝ) c.length,Icc (0:ℝ) c.a) :=
  ⟨fun t => ⟨c.v t,c.inverse_image t.2⟩,
    Continuous.subtype_mk (c.back.comp continuous_subtypeVal) _⟩

def matrix (H : ODE.Path c.a Screen) (g : Screen) : ODE.Path c.length Screen :=
  H.comp c.atAffine * ContinuousMap.const _ g⁻¹


theorem convert_power {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) :
    c.v t ^ (-(1:ℝ)/1000) ≤ 2 * t ^ (-(1:ℝ)/500) := by
  have ha := c.pos
  have hh := mul_pos ha ht
  have hu : c.α * t ≤ 1 := (mul_le_of_le_one_left ht.le c.upper).trans h1
  rw [v,← Real.rpow_mul hh.le]
  calc
    _ ≤ (c.α*t) ^ (-(1:ℝ)/500) := by
      apply Real.rpow_le_rpow_of_exponent_ge hh hu
      field_simp
      linarith [c.lower]
    _ = c.α ^ (-(1:ℝ)/500) * t ^ (-(1:ℝ)/500) :=
      Real.mul_rpow ha.le ht.le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ht.le _)
      refine (Real.rpow_le_rpow_of_exponent_ge ha c.upper (by norm_num :
        -(1:ℝ) ≤ -1/500)).trans ?_
      rw [Real.rpow_neg_one]
      exact (inv_le_iff_one_le_mul₀ ha).mpr (by linarith [c.lower])

variable {H : ODE.Path c.a Screen} {g : Screen} {B : ℝ}

def Power (H : ODE.Path c.a Screen) (g : Screen) (B : ℝ) :=
  ∀ v : Icc (0:ℝ) c.a, 0 < v.val → ‖H v * g⁻¹‖ ≤ B * v.val ^ (-(1:ℝ)/1000)

theorem comparison (hl : c.length ≤ 1) (hb : 0 ≤ B) (hp : c.Power H g B)
    {t : ℝ} (ht : t ∈ Ioc 0 c.length) :
    ‖lift c.length_pos.le (c.matrix H g) t‖^2 ≤
      4 * B^2 * t ^ (-(1:ℝ)/250) := by
  have hu := c.convert_power ht.1 (ht.2.trans hl)
  let x : Icc (0:ℝ) c.length := ⟨t,ht.1.le,ht.2⟩
  rw [lift_val _ _ x]
  have he : 0 < c.v t := Real.rpow_pos_of_pos (mul_pos c.pos ht.1) _
  have hn := (hp (c.atAffine x) he).trans (mul_le_mul_of_nonneg_left hu hb)
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast ht.1.le]
  apply le_of_eq
  norm_num
  ring

def integralBound (B : ℝ) := 5 * B^2 * c.length^((249:ℝ)/250)

theorem loss_bound (hl : c.length ≤ 1) (hb : 0 ≤ B) (hp : c.Power H g B) :
    (∫ t in (0:ℝ)..c.length, ‖lift c.length_pos.le (c.matrix H g) t‖^2) ≤
      c.integralBound B := by
  have hw : (-1:ℝ) < -1/250 := by norm_num
  have h₁ := c.length_pos.le
  have he : IntervalIntegrable (fun t : ℝ => t ^ (-(1:ℝ)/250)) volume 0 c.length :=
    intervalIntegral.intervalIntegrable_rpow' hw
  refine (intervalIntegral.integral_mono_on_of_le_Ioo h₁
    (((lift_cont h₁ (c.matrix H g)).norm.pow 2).intervalIntegrable _ _)
    (he.const_mul (4 * B^2)) (fun _ ht => c.comparison hl hb hp
      ⟨ht.1,ht.2.le⟩)).trans ?_
  rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl hw),Real.zero_rpow
    (by norm_num : -(1:ℝ)/250 + 1 ≠ 0),sub_zero,integralBound]
  rw [show -(1:ℝ)/250 + 1 = 249/250 by norm_num]
  nlinarith [mul_nonneg (sq_nonneg B) (Real.rpow_nonneg h₁ ((249:ℝ)/250))]


theorem trace (ht : ∀ x, (g⁻¹ * H x).trace = 0) (t : Icc (0:ℝ) c.length) :
    (c.matrix H g t).trace = 0 :=
  (Matrix.trace_mul_comm _ _).trans (ht _)

theorem solve {C : ℝ} (hg : g.PosDef) (hc : C ∈ Icc (1:ℝ) 3)
    (hl : c.length ≤ 1) (hb : 0 ≤ B) (hp : c.Power H g B)
    (ht : ∀ x, (g⁻¹ * H x).trace = 0)
    (hsmall : (1 + distortion g) * (c.length + c.integralBound B) ≤ 1/8) :
    Regime c.length_pos.le (c.matrix H g) g C := by
  refine ⟨c.trace ht,hg,hc,?_⟩
  have hd : 0 ≤ distortion g := sq_nonneg _
  apply le_trans _ hsmall
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [budget,intervalIntegral.integral_add (f := fun _ => (1:ℝ))
    (g := fun t => ‖lift c.length_pos.le (c.matrix H g) t‖ ^ 2) intervalIntegrable_const
    (((lift_cont _ _).norm.pow 2).intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
  exact add_le_add le_rfl (c.loss_bound hl hb hp)

theorem at_y {t : ℝ} (ht : t ∈ Icc 0 c.a) :
    lift c.length_pos.le (c.matrix H g) (c.y t) = H ⟨t,ht⟩ * g⁻¹ := by
  let x : Icc (0:ℝ) c.length := ⟨c.y t,c.image ht⟩
  rw [lift_val c.length_pos.le _ x]
  change H (c.atAffine x) * g⁻¹ = _
  rw [show c.atAffine x = ⟨t,ht⟩ from Subtype.ext (c.inverse ht.1)]

end Clock
end Sheet
end Vacuum.Exterior
