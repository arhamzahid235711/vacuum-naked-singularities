module

public import Vacuum.Exterior.Distortion

/-!
The axial angular equation on the entire stereographic plane
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior

namespace Rotation
open Axial Forward Geometry
open InnerProductSpace

variable {s : ℝ}

theorem r2_sub (x y : Label) :
    |r2 x - r2 y| ≤ 2*(‖x‖+‖y‖)*‖x-y‖ := by
  have h (i : Fin 2) : |x i ^ 2 - y i ^ 2| ≤ (‖x‖+‖y‖)*‖x-y‖ := by
    rw [sq_sub_sq,abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs]
    exact mul_le_mul ((norm_add_le _ _).trans
      (add_le_add (norm_le_pi_norm x i) (norm_le_pi_norm y i)))
      (norm_le_pi_norm (x-y) i) (norm_nonneg _) (by positivity)
  unfold r2
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (h 0) (h 1)).trans_eq (by ring))

theorem abs_sign (hs : s^2 = 1) : |s| = 1 := by
  rcases sq_eq_one_iff.mp hs with h|h <;> simp [h]

theorem lat_sub (hs : s^2 = 1) (x y : Label) :
    |lat s x - lat s y| * ‖x‖ ≤ 8 * ‖x-y‖ := by
  have hx : 0 < 4 + r2 x := by unfold r2; positivity
  have hy : 0 < 4 + r2 y := by unfold r2; positivity
  have he : lat s x - lat s y =
      -8*s*(r2 x-r2 y)/((4+r2 x)*(4+r2 y)) := by
    unfold lat w
    field_simp
    ring
  have h : 2*(‖x‖+‖y‖)*‖x‖ ≤ (4+r2 x)*(4+r2 y) := by
    nlinarith [sq_nonneg (‖x‖-‖y‖),sup_r2 x,sup_r2 y,show 0 ≤ r2 x * r2 y by
      unfold r2; positivity]
  rw [he,abs_div,abs_mul,abs_mul,abs_sign hs,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<8),
    mul_one,abs_of_pos (mul_pos hx hy),div_mul_eq_mul_div,div_le_iff₀ (mul_pos hx hy)]
  have ha := mul_le_mul_of_nonneg_right (r2_sub x y) (norm_nonneg x)
  linarith only [ha,mul_le_mul_of_nonneg_right h (norm_nonneg (x-y))]

theorem lat_range (hs : s^2 = 1) (x : Label) : lat s x ∈ Icc (-1:ℝ) 1 := by
  rw [← sky_height]
  exact range (unit_sky hs x)


theorem speed_control (hs : s^2 = 1) {p q : ℝ → ℝ}
    (hd : ∀ u ∈ Icc (-1:ℝ) 1, HasDerivWithinAt p (q u) (Icc (-1) 1) u)
    (hc : ContinuousOn q (Icc (-1:ℝ) 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Label, ∀ i, |p (lat s x) * x i - p (lat s y) * y i| ≤
      C * ‖x-y‖ := by
  have hu : ContinuousOn p (Icc (-1:ℝ) 1) := fun u h => (hd u h).continuousWithinAt
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|A|+8*|B|,by positivity,fun x y i => ?_⟩
  have hl := (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun u h => (hB u h).trans (le_abs_self B)) (lat_range hs y) (lat_range hs x)
  have he := mul_le_mul hl (norm_le_pi_norm x i) (norm_nonneg _) (by positivity)
  have he' := mul_le_mul ((hA _ (lat_range hs y)).trans (le_abs_self A))
    (norm_le_pi_norm (x-y) i) (norm_nonneg _) (abs_nonneg A)
  simp only [Real.norm_eq_abs,Pi.sub_apply] at he he'
  rw [show p (lat s x)*x i - p (lat s y)*y i =
    (p (lat s x)-p (lat s y))*x i + p (lat s y)*(x i-y i) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [he,he',mul_le_mul_of_nonneg_left (lat_sub hs x y) (abs_nonneg B)]

theorem drift_lipschitz {J : ℝ → Jet} {δ z : ℝ} (hs : s^2 = 1) (hp : Profile J δ z) :
    ∃ K, LipschitzWith K (drift s J) := by
  obtain ⟨A,hA,ha⟩ := speed_control hs hp.hp hp.dp
  obtain ⟨B,hB,hb⟩ := speed_control hs hp.hh hp.dh
  refine ⟨⟨A+B,by positivity⟩,lipschitzWith_iff_norm_sub_le.mpr ?_⟩
  intro x y
  change ‖_‖ ≤ (A+B)*‖x-y‖
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have h (i : Fin 2) : |-s*(J (lat s x)).p*x i - -s*(J (lat s y)).p*y i| ≤ A*‖x-y‖ := by
    rw [mul_assoc,mul_assoc,← mul_sub,abs_mul,abs_neg,abs_sign hs,one_mul]
    exact ha x y i
  rw [Real.norm_eq_abs,Pi.sub_apply,add_mul]
  fin_cases i
  · simp only [drift,Fin.zero_eta,Matrix.cons_val_zero]
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (h 0) (hb x y 1))
  · change |(-s*(J (lat s x)).p*x 1+(J (lat s x)).h*x 0) -
      (-s*(J (lat s y)).p*y 1+(J (lat s y)).h*y 0)| ≤ _
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (h 1) (hb x y 0))

end Rotation
end Vacuum.Exterior
