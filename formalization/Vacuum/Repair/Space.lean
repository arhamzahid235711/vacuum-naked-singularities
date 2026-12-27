module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Euclidean slice and weights for the puncture repair
All tensor entries are Cartesian. The scale parameter is never fixed in a
constant in the homogeneous estimates.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Vacuum.Repair

abbrev Index := Fin 3
abbrev Space := EuclideanSpace ℝ Index
abbrev Tensor := Index → Index → ℝ
abbrev Shift := Index → ℝ
abbrev Scalar := Space → ℝ
abbrev Word := List Index

structure Data where
  g : Space → Tensor
  K : Space → Tensor

abbrev Potential := Space → ℝ × Shift

def axis (i : Index) : Space := EuclideanSpace.single i 1

@[simp] theorem axis_eval (i j : Index) :
    axis i j = if j = i then 1 else 0 := by
  simp [axis, eq_comm]

@[simp] theorem axis_norm (i : Index) : ‖axis i‖ = 1 := by simp [axis]

theorem axis_sum (x : Space) : ∑ i : Index, x i • axis i = x := by
  ext j
  simp

def diff (i : Index) (f : Scalar) : Scalar := fun x => fderiv ℝ f x (axis i)

def jet : Word → Scalar → Scalar
  | [], f => f
  | i :: w, f => diff i (jet w f)

@[simp] theorem jet_nil (f : Scalar) : jet [] f = f := rfl

@[simp] theorem jet_cons (i : Index) (w : Word) (f : Scalar) :
    jet (i :: w) f = diff i (jet w f) := rfl

theorem jet_append (u v : Word) (f : Scalar) :
    jet (u ++ v) f = jet u (jet v f) := by
  induction u <;> simp [*]

def lap (f : Scalar) : Scalar := fun x => ∑ i, diff i (diff i f) x

def radius (a : ℝ) (x : Space) : ℝ := a + ‖x‖

variable {a b d : ℝ} {x y : Space}

theorem radius_pos (ha : 0 < a) (x : Space) : 0 < radius a x :=
  add_pos_of_pos_of_nonneg ha (norm_nonneg _)

theorem le_radius (a : ℝ) (x : Space) : a ≤ radius a x :=
  le_add_of_nonneg_right (norm_nonneg _)

theorem norm_le_radius (ha : 0 < a) (x : Space) : ‖x‖ ≤ radius a x :=
  le_add_of_nonneg_left ha.le

theorem radius_triangle (a : ℝ) (x y : Space) :
    radius a x ≤ radius a y + ‖x-y‖ := by
  unfold radius
  linarith [norm_sub_norm_le x y]

theorem radius_lower (h : ‖x-y‖ ≤ radius a x / 2) : radius a x / 2 ≤ radius a y := by
  linarith [radius_triangle a x y]

theorem radius_upper (h : ‖x-y‖ ≤ radius a x / 2) : radius a y ≤ 2 * radius a x := by
  rw [norm_sub_rev] at h
  linarith [radius_triangle a y x, norm_nonneg (y-x)]

/-- Negative powers of comparable weights. -/
theorem rpow_down {r t c : ℝ} (hr : 0 < r) (ht : 0 < t) (hc : 0 < c)
    (h : r ≤ c * t) (hb : 0 ≤ b) :
    t ^ (-b) ≤ c ^ b * r ^ (-b) := by
  calc
    _ = c ^ b * (c * t) ^ (-b) := by
      rw [Real.mul_rpow hc.le ht.le, ← mul_assoc, ← Real.rpow_add hc]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr h (neg_nonpos.mpr hb)) (by positivity)

theorem radius_pow (ha : 0 < a) (h : ‖x-y‖ ≤ radius a x / 2) (hb : 0 ≤ b) :
    radius a y ^ (-b) ≤ (2:ℝ) ^ b * radius a x ^ (-b) :=
  rpow_down (radius_pos ha x) (radius_pos ha y) (by norm_num)
    (by linarith [radius_lower h]) hb

/-- The pointwise derivative and difference formulation on balls of
radius one eighth of the local scale. All orders through m are included. -/
structure Weighted (m : ℕ) (α β a K : ℝ) (f : Scalar) : Prop where
  nonneg : 0 ≤ K
  regular : ContDiff ℝ m f
  bound : ∀ (w : Word), w.length ≤ m → ∀ x,
    |jet w f x| ≤ K * radius a x ^ (-(β + (w.length : ℝ)))
  holder : ∀ (w : Word), w.length ≤ m → ∀ x y, ‖x-y‖ ≤ radius a x / 8 →
    |jet w f x - jet w f y| ≤ K * ‖x-y‖ ^ α * radius a x ^ (-(β + (w.length : ℝ) + α))

end Vacuum.Repair
