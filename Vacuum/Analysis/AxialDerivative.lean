module

public import Vacuum.Analysis.AxialProfile
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Differentiating the adapted metric

All velocities below are ambient derivatives. The variation need only
be tangent at the point of evaluation. The time coordinate of a block
is the elapsed time along the backward characteristic.
-/

@[expose] public section
noncomputable section
open InnerProductSpace Real

namespace Vacuum.Axial

def rate (L Λ z : ℝ) (y v u w : Space) :=
  scale Λ z (height y) *
    (change L (height y) ⟪turn y,v⟫_ℝ (height u)
      (⟪turn y,w⟫_ℝ + ⟪turn u,v⟫_ℝ) ⟪v,w⟫_ℝ -
     2 * Λ * (height y - z) * height u *
       compressed L (height y) ⟪turn y,v⟫_ℝ (‖v‖^2))

variable {L Λ z t δ : ℝ} {y v u w : Space}

theorem compressed_deriv {x D E : ℝ → ℝ} {X Z H : ℝ}
    (hx : HasDerivAt x X t) (hd : HasDerivAt D Z t)
    (he : HasDerivAt E (2*H) t)
    (hp : 0 < 1 + L*radius (x t)) :
    HasDerivAt (fun s => compressed L (x s) (D s) (E s))
      (2 * change L (x t) (D t) X Z H) t := by
  have hr := ((hx.fun_pow 2).const_sub 1).const_mul L
  have h := he.fun_sub (((hd.fun_pow 2).const_mul L).div (hr.const_add 1) hp.ne')
  convert h using 1
  · rfl
  unfold change radius at *
  norm_num
  field_simp
  ring

theorem metric_deriv {Y V : ℝ → Space} (hL : 0 ≤ L)
    (h : Tangent (Y t) (V t)) (hy : HasDerivAt Y u t) (hv : HasDerivAt V w t) :
    HasDerivAt (fun s => metric L Λ z (Y s) (V s))
      (2 * rate L Λ z (Y t) (V t) u w) t := by
  have hx := height_derivative hy
  have hr := h.range.2.1
  have hd := compressed_deriv hx ((turn_derivative hy).inner ℝ hv) hv.norm_sq
    (by positivity : 0 < 1 + L*radius (height (Y t)))
  have hf := ((((hx.sub_const z).fun_pow 2).const_mul (-2*Λ)).exp).fun_mul hd
  convert hf using 1
  · rfl
  unfold rate scale
  norm_num
  ring

theorem rate_add (L Λ z : ℝ) (y v u w a b : Space) :
    rate L Λ z y v (u+a) (w+b) = rate L Λ z y v u w + rate L Λ z y v a b := by
  simp only [rate,change,height,map_add,inner_add_left,inner_add_right]
  ring

theorem model_bound {J : Jet} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hj : Admissible J δ L Λ z (height y)) (h : Tangent y v) :
    rate L Λ z y v (J.velocity y) (J.variation y v) ≤ 2 * δ * metric L Λ z y v := by
  rw [rate, J.height_velocity, J.azimuthal h, J.radial h, metric, mul_left_comm (2*δ)]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  rw [← mul_assoc _ J.p (radius _)]
  exact rate_bound hL hδ hj h.range.2.1 (sq_nonneg _) h.decompose

variable {N η x D E X Z H : ℝ}

/-- An explicit error bound in ambient norms for the two rational
terms of the metric. It is independent of the distance to either pole. -/
theorem change_error (hL : 0 ≤ L) (hn : 0 ≤ N)
    (hx : |x| ≤ 1) (hd : |D| ≤ N)
    (hX : |X| ≤ η) (hZ : |Z| ≤ 2*η*N) (hH : |H| ≤ η*N^2) :
    |change L x D X Z H| ≤ (1 + 2*L + L^2)*η*N^2 := by
  have hr : 0 ≤ radius x := by
    unfold radius
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    nlinarith
  have ht : 1 ≤ 1 + L*radius x := le_add_of_nonneg_right (by positivity)
  have h₁ : |L * D * Z / (1+L*radius x)| ≤ L * N * (2*η*N) := by
    rw [abs_div,abs_mul,abs_mul,abs_of_nonneg hL,abs_of_pos (by linarith : 0 < 1+L*radius x)]
    apply (div_le_self (by positivity) ht).trans
    gcongr
  have h₂ : |L^2 * D^2 * x * X / (1+L*radius x)^2| ≤ L^2*N^2*1*η := by
    rw [abs_div,abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,
      abs_of_nonneg hL,abs_of_nonneg (sq_nonneg (1+L*radius x))]
    apply (div_le_self (by positivity) (one_le_pow₀ ht)).trans
    gcongr
  apply (abs_sub ..).trans
  exact (add_le_add ((abs_sub ..).trans (add_le_add hH h₁)) h₂).trans_eq (by ring)

theorem product_bound {a b : Space} {r s : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ s) :
    |⟪a,b⟫_ℝ| ≤ r*s := by
  rw [← Real.norm_eq_abs]
  exact (norm_inner_le_norm a b).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem rate_error (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (hz : |z| ≤ 1)
    (h : Tangent y v) (hv : ‖v‖ ≤ N) (hu : ‖u‖ ≤ η) (hw : ‖w‖ ≤ η*N) :
    |rate L Λ z y v u w| ≤ (1 + 2*L + L^2 + 4*Λ)*η*N^2 := by
  have hη := (norm_nonneg _).trans hu
  have hn := (norm_nonneg _).trans hv
  have hy := h.range
  have hx : |height u| ≤ η := by
    have haxis : ‖axis‖ ≤ 1 := by nlinarith [unit_axis]
    exact (product_bound haxis hu).trans_eq (one_mul _)
  have hd : |⟪turn y,v⟫_ℝ| ≤ N := (product_bound h.turn_bound hv).trans_eq (one_mul _)
  have ht : ‖turn u‖ ≤ η := by
    apply le_trans _ hu
    nlinarith [turn_norm u,norm_nonneg u,sq_nonneg (height u)]
  have hZ : |⟪turn y,w⟫_ℝ + ⟪turn u,v⟫_ℝ| ≤ 2*η*N := by
    exact (abs_add_le ..).trans ((add_le_add (product_bound h.turn_bound hw)
      (product_bound ht hv)).trans_eq (by ring))
  have hH : |⟪v,w⟫_ℝ| ≤ η*N^2 := (product_bound hv hw).trans_eq (by ring)
  have h₁ := change_error hL hn hy.1 hd hx hZ hH

  obtain ⟨h0,hE⟩ := comparison hL hy.2.1 hy.2.2 (sq_nonneg _) h.decompose
  have hb : |height y - z| ≤ 2 := (abs_sub ..).trans (by linarith [hy.1])
  have hc : |compressed L (height y) ⟪turn y,v⟫_ℝ (‖v‖^2)| ≤ N^2 := by
    rw [abs_of_nonneg ((show 0 ≤ ‖v‖^2/(1+L) by positivity).trans h0)]
    exact hE.trans (by gcongr)
  have h₂ : |2 * Λ * (height y - z) * height u *
      compressed L (height y) ⟪turn y,v⟫_ℝ (‖v‖^2)| ≤ 2*Λ*2*η*N^2 := by
    simp only [abs_mul, abs_of_nonneg hΛ, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    gcongr
  rw [rate,abs_mul,abs_of_pos (show 0 < scale Λ z (height y) from exp_pos _)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (scale_bounds hΛ hz hy.1).2).trans
  exact (abs_sub ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Vacuum.Axial
