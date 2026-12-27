module

public import Vacuum.Geometry.OpticalClocks
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The scalar weights of the annular current in MS-2b,d. The ratio s=u/v
is signed. The constants are fixed independently of the repair scale.
The factor λ in the signed multiplier is 1/32.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Shell

open Set Filter Real
open scoped Topology ContDiff

/-- A smooth signed cutoff χ, with μ chosen after χ. -/
structure Cutoff where
  χ : ℝ → ℝ
  μ : ℝ
  smooth : ContDiff ℝ ∞ χ
  even : ∀ s, χ (-s) = χ s
  range : ∀ s, χ s ∈ Icc (0:ℝ) 1
  plateau : ∀ s, |s| ≤ 1/16 → χ s = 1
  vanish : ∀ s, 1/8 ≤ |s| → χ s = 0
  size : μ ∈ Ioc (0:ℝ) (1/65536)
  slope : ∀ s, |s| ≤ 1 → μ * |deriv χ s| ≤ 1/65536

theorem cutoff_exists : Nonempty Cutoff := by
  let χ : ContDiffBump (0:ℝ) := ⟨1/16,1/8,by norm_num,by norm_num⟩
  have h : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1:ℝ) 1) (h.continuous_deriv (by simp)).continuousOn
  let μ := 1/65536/(1+|C|)
  have hm : 0 < μ := by unfold μ; positivity
  have he : μ*(1+|C|) = 1/65536 := div_mul_cancel₀ _ (by positivity)
  refine ⟨⟨χ,μ,h,χ.neg,fun _ => ⟨χ.nonneg,χ.le_one⟩,?_,?_,⟨hm,?_⟩,?_⟩⟩
  · intro s hs
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
    exact hs
  · intro s hs
    apply χ.zero_of_le_dist
    rw [Real.dist_eq,sub_zero]
    exact hs
  · nlinarith [mul_nonneg hm.le (abs_nonneg C)]
  · intro s hs
    have hb := hC s (abs_le.mp hs)
    rw [Real.norm_eq_abs] at hb
    exact (mul_le_mul_of_nonneg_left (show |deriv (χ:ℝ→ℝ) s| ≤ 1+|C| by
      linarith [le_abs_self C]) hm.le).trans he.le

/-- The signed shell from the fixed outer collar s=−1 to the interior join
s=1/3. The current is differentiated away from the common front. -/
structure Band (s : ℝ) : Prop where
  ne : s ≠ 0
  upper : s ≤ 1/3
  magnitude : |s| ≤ 1

def singular (s : ℝ) := |s| ^ (-(1/2):ℝ)

def power (s : ℝ) := |s| ^ (4/3:ℝ)

def H (s : ℝ) := 1 - s * singular s / 32

def dH (s : ℝ) := -singular s / 64

def side (s : ℝ) : ℝ := if s < 0 then -1 else 1

def dPower (s : ℝ) := side s * (4/3) * |s| ^ (1/3:ℝ)

theorem side_unit (s : ℝ) : |side s| = 1 := by unfold side; split <;> simp

theorem side_mul (s : ℝ) : s * side s = |s| := by
  unfold side
  split
  · rename_i h
    rw [abs_of_neg h,mul_neg_one]
  · rename_i h
    rw [abs_of_nonneg (le_of_not_gt h),mul_one]

theorem abs_deriv {s : ℝ} (hs : s ≠ 0) : HasDerivAt (fun x : ℝ => |x|) (side s) s := by
  rcases lt_or_gt_of_ne hs with h | h
  · have e : (fun x : ℝ => |x|) =ᶠ[𝓝 s] fun x => -x :=
      (isOpen_Iio.eventually_mem h).mono fun _ hy => abs_of_neg hy
    rw [show side s = -1 by simp [side,h]]
    exact (hasDerivAt_id' s).neg.congr_of_eventuallyEq e
  · have e : (fun x : ℝ => |x|) =ᶠ[𝓝 s] fun x => x :=
      (isOpen_Ioi.eventually_mem h).mono fun _ hy => abs_of_pos hy
    rw [show side s = 1 by simp [side,h.not_gt]]
    exact (hasDerivAt_id' s).congr_of_eventuallyEq e

theorem power_deriv {s : ℝ} (hs : s ≠ 0) : HasDerivAt power (dPower s) s := by
  have he := (abs_deriv hs).rpow_const (p:=4/3) (Or.inl (abs_ne_zero.mpr hs))
  rw [show (4/3:ℝ) - 1 = 1/3 by norm_num] at he
  exact he

theorem H_deriv {s : ℝ} (hs : s ≠ 0) : HasDerivAt H (dH s) s := by
  have hd := (abs_deriv hs).rpow_const (p:=-(1/2)) (Or.inl (abs_ne_zero.mpr hs))
  have he := (((hasDerivAt_id' s).fun_mul hd).div_const 32).const_sub 1
  convert he using 1
  · rfl
  unfold dH singular
  have hp := Real.rpow_add_one (abs_ne_zero.mpr hs) (-(1/2)-1)
  rw [sub_add_cancel] at hp
  linear_combination -1/64 * (hp.symm) - (|s| ^ (-(1/2:ℝ)-1))/64 * side_mul s

theorem power_factor {s : ℝ} (hs : s ≠ 0) :
    power s = |s| ^ (1/3:ℝ) * |s| := by
  unfold power
  rw [show (4/3:ℝ) = (1/3:ℝ)+1 by norm_num,Real.rpow_add_one (abs_ne_zero.mpr hs)]

theorem scale_power {s : ℝ} (hs : s ≠ 0) : s * dPower s = (4/3) * power s := by
  unfold dPower
  rw [power_factor hs]
  linear_combination (4/3)*|s| ^ (1/3:ℝ) * side_mul s

namespace Cutoff

variable (C : Cutoff)

def bump (s : ℝ) := C.μ * C.χ s

def increment (s : ℝ) := C.bump s * power s

def derivative (s : ℝ) := C.μ * deriv C.χ s * power s + C.bump s * dPower s

theorem bump_deriv (s : ℝ) : HasDerivAt C.bump (C.μ * deriv C.χ s) s :=
  ((C.smooth.differentiable (by simp) s).hasDerivAt).const_mul C.μ

theorem increment_deriv {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt C.increment (C.derivative s) s :=
  (C.bump_deriv s).fun_mul (power_deriv hs)

end Cutoff
end Vacuum.Geometry.Spin.Shell
