module

public import Vacuum.Geometry.RoundModes
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
An explicit angular partition, equal to one for r ≤ 1/2 and zero
for r ≥ 2. Each weight has a fixed positive lower bound on the
closed unit square used in the two-tile estimates.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Real Filter Set
open scoped Topology

def angularSize (x : Vec) := radialSq (angles x)

def partition (x : Vec) :=
  smoothTransition ((4-angularSize x)/(3*(1+angularSize x)))

def collar := angularSize ⁻¹' Icc (1/4:ℝ) 4

theorem size_reg (x : Vec) (n : WithTop ℕ∞) : ContDiffAt ℝ n angularSize x :=
  (radialSq_reg _ _).comp x angles.contDiff.contDiffAt

theorem size_continuous : Continuous angularSize :=
  continuous_iff_continuousAt.mpr fun x => (size_reg x 1).continuousAt

theorem size_nonneg (x : Vec) : 0 ≤ angularSize x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem collar_closed : IsClosed collar := isClosed_Icc.preimage size_continuous

theorem partition_reg (x : Vec) : ContDiffAt ℝ 1 partition x := by
  have hs := size_reg x 1
  have hp : 3 * (1 + angularSize x) ≠ 0 := by
    have := size_nonneg x
    positivity
  exact (smoothTransition.contDiffAt (n:=1)).comp x
    ((contDiffAt_const.sub hs).div (contDiffAt_const.mul (contDiffAt_const.add hs)) hp)

theorem partition_diff (x : Vec) : DifferentiableAt ℝ partition x :=
  (partition_reg x).differentiableAt one_ne_zero

theorem partition_continuous : Continuous partition :=
  continuous_iff_continuousAt.mpr fun x => (partition_reg x).continuousAt

theorem partition_range (x : Vec) : partition x ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

variable {x : Vec}

theorem partition_inner (h : angularSize x ≤ 1/4) : partition x = 1 := by
  have := size_nonneg x
  apply smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem partition_outer (h : 4 ≤ angularSize x) : partition x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) (by have := size_nonneg x; positivity))

theorem partition_base : 0 < smoothTransition (2/9) :=
  smoothTransition.pos_of_pos (by norm_num)

theorem partition_bound (h : angles x ∈ disk) :
    smoothTransition (2/9) ≤ partition x := by
  have ha (i : Fin 2) : angles x i ^ 2 ≤ 1 := by
    have hi : |angles x i| ≤ 1 := abs_le.mpr ⟨h.1 i,h.2 i⟩
    nlinarith [sq_abs (angles x i),abs_nonneg (angles x i)]
  apply smoothTransition.monotone
  rw [le_div_iff₀ (by have := size_nonneg x; positivity)]
  unfold angularSize radialSq
  linarith [ha 0,ha 1]

theorem partition_flat (h : x ∉ collar) (a : Vec) : D a partition x = 0 := by
  change ¬(1/4 ≤ angularSize x ∧ angularSize x ≤ 4) at h
  rcases lt_or_ge (angularSize x) (1/4) with hi|hi
  · have he : partition =ᶠ[𝓝 x] fun _ => 1 :=
      (size_continuous.continuousAt.eventually (gt_mem_nhds hi)).mono
        fun _ hy => partition_inner hy.le
    rw [D_congr he,D_const]
  · have ho : 4 < angularSize x := not_le.mp fun hy => h ⟨hi,hy⟩
    have he : partition =ᶠ[𝓝 x] fun _ => 0 :=
      (size_continuous.continuousAt.eventually (lt_mem_nhds ho)).mono
        fun _ hy => partition_outer hy.le
    rw [D_congr he,D_const]

theorem smooth_sum (a : ℝ) : smoothTransition a + smoothTransition (1-a) = 1 := by
  unfold smoothTransition
  rw [sub_sub_cancel,add_comm (expNegInvGlue (1-a)),← add_div,
    div_self (smoothTransition.pos_denom _).ne']

theorem partition_sum (h : angles x ∈ punctured) :
    partition x + partition (changeChart x) = 1 := by
  have hp : 0 < radialSq (angles x) := h
  unfold partition angularSize
  rw [change_angles,radialSq_invert h]
  have he : (4-(radialSq (angles x))⁻¹)/(3*(1+(radialSq (angles x))⁻¹)) =
      1 - (4-radialSq (angles x))/(3*(1+radialSq (angles x))) := by
    field_simp
    ring
  rw [he,smooth_sum]

theorem partition_derivative (h : angles x ∈ punctured) (a : Vec) :
    D a partition x + D (D a changeChart x) partition (changeChart x) = 0 := by
  have he : (fun y => partition y + (partition ∘ changeChart) y) =ᶠ[𝓝 x] fun _ => 1 :=
    (angles.continuous.continuousAt.eventually (punctured_open.eventually_mem h)).mono
      fun _ hy => partition_sum hy
  have hd := D_congr he a
  have hx := (chart_smooth h 1).differentiableAt one_ne_zero
  rwa [D_add _ (partition_diff _) ((partition_diff _).comp x hx),
    D_comp _ (partition_diff _) hx,D_const] at hd

end Vacuum.Geometry.Spin.Spherical.Round
