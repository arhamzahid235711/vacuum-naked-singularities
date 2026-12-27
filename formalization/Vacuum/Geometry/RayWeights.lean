module

public import Vacuum.Geometry.ConormalTame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Arbitrary signed-front powers. Factoring a differentiated |u/v|^a
leaves only a smooth coefficient for the ordinary conormal words,
even when a is negative and the patch contains both signs of u.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter Shell Complex
open scoped Topology ContDiff

def mag (a : ℝ) (x : Vec) := |x 0/x 1| ^ a

def radial (a : ℝ) (x : Vec) : ℂ := ↑(mag a x)

def signedRatio (x : Vec) : ℝ := x 0/x 1

def radialFactor (a : ℝ) (i : Slot) (x : Vec) : ℂ :=
  ↑(if i=0 then a else if i=1 then -a/x 1 else (0:ℝ))

variable {x : Vec} {n : WithTop ℕ∞} {a b : ℝ}

theorem mag_nonneg (a : ℝ) (x : Vec) : 0 ≤ mag a x := Real.rpow_nonneg (abs_nonneg _) _

theorem mag_pos (hx : Annular x) (a : ℝ) : 0 < mag a x := Real.rpow_pos_of_pos hx.band.pos _

theorem mag_add (hx : Annular x) (a b : ℝ) :
    mag (a+b) x = mag a x * mag b x := Real.rpow_add hx.band.pos _ _

theorem mag_anti (hx : Annular x) (hab : a ≤ b) : mag b x ≤ mag a x :=
  Real.rpow_le_rpow_of_exponent_ge hx.band.pos hx.band.unit hab

@[simp] theorem mag_zero (x : Vec) : mag 0 x = 1 := Real.rpow_zero _

theorem ratio_reg (hx : x ∈ patch) : ContDiffAt ℝ n signedRatio x :=
  ((coord 0).contDiff.contDiffAt.div (coord 1).contDiff.contDiffAt hx.2.ne')

theorem mag_reg (a : ℝ) (hx : x ∈ patch) (hu : x 0 ≠ 0) : ContDiffAt ℝ n (mag a) x := by
  have hs : signedRatio x ≠ 0 := div_ne_zero hu hx.2.ne'
  have hr := ratio_reg (n:=n) hx
  have ha : ContDiffAt ℝ n (fun y => |signedRatio y|) x := by
    rcases lt_or_gt_of_ne hs with h|h
    · exact hr.neg.congr_of_eventuallyEq
        ((hr.continuousAt.eventually (gt_mem_nhds h)).mono fun _ hy => abs_of_neg hy)
    · exact hr.congr_of_eventuallyEq
        ((hr.continuousAt.eventually (lt_mem_nhds h)).mono fun _ hy => abs_of_pos hy)
  exact (Real.contDiffAt_rpow_const_of_ne (p:=a) (abs_ne_zero.mpr hs)).comp x ha

theorem radial_reg (a : ℝ) (hx : x ∈ patch) (hu : x 0 ≠ 0) :
    ContDiffAt ℝ n (radial a) x :=
  ofRealCLM.contDiff.contDiffAt.comp x (mag_reg a hx hu)

theorem radial_factor_reg (a : ℝ) (i : Slot) : coeff (radialFactor a i) := by
  apply coeff.real
  intro x hx
  by_cases hi : i=0
  · simp only [hi,↓reduceIte]
    exact contDiffAt_const
  · by_cases hj : i=1
    · simp only [hj,↓reduceIte]
      exact contDiffAt_const.div (coord 1).contDiff.contDiffAt hx.2.ne'
    · simp only [hi,hj,↓reduceIte]
      exact contDiffAt_const

theorem ratio_direction (hx : x ∈ patch) (v : Vec) :
    x 1 * D v signedRatio x = v 0 - v 1 * signedRatio x := by
  have he : (fun y => coord 1 y * signedRatio y) =ᶠ[𝓝 x] (coord 0) := by
    filter_upwards [patch_open.eventually_mem hx] with y hy
    exact mul_div_cancel₀ (y 0) hy.2.ne'
  have hd := D_congr he v
  rw [D_product (coord 1).differentiableAt ((ratio_reg (n:=1) hx).differentiableAt one_ne_zero)] at hd
  simp only [D,ContinuousLinearMap.fderiv] at hd
  change v 1 * signedRatio x + x 1 * D v signedRatio x = v 0 at hd
  linear_combination hd

theorem mag_direction (a : ℝ) (hx : x ∈ patch) (hu : x 0 ≠ 0) (v : Vec) :
    D v (mag a) x = a * mag a x / signedRatio x * D v signedRatio x := by
  have hs : signedRatio x ≠ 0 := div_ne_zero hu hx.2.ne'
  have hr := (ratio_reg (n:=1) hx).differentiableAt one_ne_zero
  have ha := (abs_deriv hs).rpow_const (p:=a) (Or.inl (abs_ne_zero.mpr hs))
  have he := DFunLike.congr_fun (ha.comp_hasFDerivAt x hr.hasFDerivAt).fderiv v
  have hc : side (signedRatio x) * a * |signedRatio x| ^ (a-1) =
      a * mag a x / signedRatio x := by
    rw [Real.rpow_sub_one (abs_ne_zero.mpr hs)]
    change _ = a * |signedRatio x| ^ a / signedRatio x
    field_simp
    rw [mul_comm (side _),mul_assoc,mul_comm (side _),side_mul]
  rw [hc] at he
  exact he

theorem radial_step (a : ℝ) (i : Slot) (hx : x ∈ patch) (hu : x 0 ≠ 0) :
    du i (radial a) x = radialFactor a i x * radial a x := by
  have ht := (mag_reg (n:=1) a hx hu).differentiableAt one_ne_zero
  have he : du i (radial a) x = ↑(D (conormal i x) (mag a) x) :=
    DFunLike.congr_fun (ofRealCLM.hasFDerivAt.comp x ht.hasFDerivAt).fderiv _
  have hv := hx.2.ne'
  have hb := ratio_direction hx (conormal i x)
  rw [mul_comm,← eq_div_iff hv] at hb
  rw [he,mag_direction a hx hu,hb,radialFactor,radial,← ofReal_mul]
  apply congrArg ofReal
  fin_cases i <;> simp [conormal,signedRatio] <;> field_simp

end Vacuum.Geometry.Spin.Spherical.Calc
