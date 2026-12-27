module

public import Vacuum.Global.CentreJet
public import Vacuum.Global.AdapterMetric

/-!
# Explicit centre margins in the homogeneous Cartesian chart (MS-R2)

The cone margin and connection tilt on a slightly off-axis ray
follow from a zeroth-order metric bound and a weighted bound on its
first derivative. All matrix and vector norms are operator and sup
norms in these coordinates. No choice of parallel frame is needed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global
open Geometry
local notation "η" => Geometry.minkowski
local instance : NormedAddCommGroup (R4 →L[ℝ] Bilinear4) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := R4) (F := Bilinear4)
local instance : NormedSpace ℝ (R4 →L[ℝ] Bilinear4) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := R4) (F := Bilinear4)

theorem timeAxis_norm : ‖timeAxis‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  fin_cases i <;> simp [timeAxis]

theorem minkowski_dual_lower (v : R4) : ‖v‖ ≤ ‖η v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (η v))]
  intro i
  have h : ‖Geometry.axis i‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    by_cases h : j = i
    · simp [Geometry.axis,h]
    simp [Geometry.axis,h]
  have he : ‖η v (Geometry.axis i)‖ = ‖v i‖ := by
    fin_cases i <;> simp [minkowski_eq_mink,mink,Geometry.axis]
  exact he.ge.trans (((η v).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg (η v)) h))

theorem near_dual_lower {g : Bilinear4} (h : ‖g-η‖ ≤ 1/8) (v : R4) :
    ‖v‖ ≤ 2 * ‖g v‖ := by
  have hb : ‖g v - η v‖ ≤ 1/8 * ‖v‖ :=
    ((g-η).le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [norm_sub_rev] at hb
  linarith only [minkowski_dual_lower v,norm_le_norm_sub_add (η v) (g v),hb,norm_nonneg v]

theorem near_metric_above {g : Bilinear4} {x y : R4}
    (h : ‖g-η‖ ≤ 1/8) (hx : ‖x‖ ≤ 9/8) (hy : ‖y‖ ≤ 9/8) :
    g x y ≤ η x y + 81/512 := by
  have hb : ‖g x y - η x y‖ ≤ 1/8 * (9/8) * (9/8) :=
    ((g-η).le_opNorm₂ x y).trans
      (mul_le_mul (mul_le_mul h hx (norm_nonneg _) (by norm_num)) hy (norm_nonneg _)
        (by norm_num))
  rw [Real.norm_eq_abs] at hb
  linarith only [(abs_le.mp hb).2]

theorem near_timelike {g : Bilinear4} {x : R4} (h : ‖g-η‖ ≤ 1/8)
    (hx : ‖x-timeAxis‖ ≤ 1/8) : FutureTimelike g (-timeAxis) (-x) := by
  have he : ‖x‖ ≤ 9/8 := by linarith only [norm_le_norm_sub_add x timeAxis,hx,timeAxis_norm]
  have hh (i : Fin 4) : |x i - timeAxis i| ≤ 1/8 := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using (norm_le_pi_norm _ i).trans hx
  have h₀ : 7/8 ≤ x 0 := by
    have h' : |x 0 - 1| ≤ 1/8 := hh 0
    linarith only [(abs_le.mp h').1]
  have hsq (i : Fin 4) (hi : timeAxis i = 0) : x i ^ 2 ≤ (1/8 : ℝ)^2 := by
    have h' := hh i
    rw [hi,sub_zero] at h'
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h' 2
  have hx' := near_metric_above h he he
  have ht := near_metric_above h (show ‖timeAxis‖ ≤ 9/8 by linarith only [timeAxis_norm]) he
  rw [minkowski_eq_mink,mink] at hx'
  rw [minkowski_eq_mink,mink_time_left] at ht
  unfold FutureTimelike
  simp only [map_neg]
  change - -(g x x) < 0 ∧ - -(g timeAxis x) < 0
  rw [neg_neg,neg_neg]
  constructor
  · linarith only [hx',pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7/8) h₀ 2,
      hsq 1 rfl,hsq 2 rfl,hsq 3 rfl]
  linarith only [ht,h₀]

namespace CoordinateData.LeviAt
variable {A : CoordinateData} {x : R4} (h : A.LeviAt x)
include h

theorem connection_axis (r v : R4) :
    2 * A.g x (A.Γ x r r) v = 2 * fderiv ℝ A.g x r r v - fderiv ℝ A.g x v r r := by
  rw [h.compat,h.compat,h.symm v r,h.signature.symm r (A.Γ x r v)]
  ring

theorem connection_bound {r : R4} (hg : ‖A.g x - η‖ ≤ 1/8) (hr : ‖r‖ ≤ 2) :
    ‖A.Γ x r r‖ ≤ 12 * ‖fderiv ℝ A.g x‖ := by
  let J := fderiv ℝ A.g x
  have h₀ : ‖A.g x (A.Γ x r r)‖ ≤ 6 * ‖J‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have H (u w y : R4) : |J u w y| ≤ ‖J‖ * ‖u‖ * ‖w‖ * ‖y‖ := by
      rw [← Real.norm_eq_abs]
      exact ((J u w).le_opNorm y).trans (mul_le_mul_of_nonneg_right
        (J.le_opNorm₂ _ _) (norm_nonneg _))
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg r) hr 2)
      (mul_nonneg (norm_nonneg J) (norm_nonneg v))
    have he : 2 * A.g x (A.Γ x r r) v = 2 * J r r v - J v r r := h.connection_axis r v
    rw [Real.norm_eq_abs,abs_le]
    obtain ⟨h₁,h₂⟩ := abs_le.mp (H r r v)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (H v r r)
    constructor <;> linarith only [he,hh,h₁,h₂,h₃,h₄]
  change ‖A.Γ x r r‖ ≤ 12 * ‖J‖
  linarith only [near_dual_lower hg (A.Γ x r r),h₀]

end CoordinateData.LeviAt

theorem axisAt_of_metric {A : CoordinateData} {r : R4} {t : ℝ}
    (ht : 0 < t) (h : A.LeviAt (t • r)) (hr : ‖r-timeAxis‖ ≤ 1/16)
    (hg : ‖A.g (t • r) - η‖ ≤ 1/8) (hd : t * ‖fderiv ℝ A.g (t • r)‖ ≤ 1/768)
    (hs : A.g (t • r) (A.T (t • r)) (-timeAxis) < 0) : AxisAt A r (1/16) t := by
  constructor
  · intro u hu
    have hx : ‖r + u - timeAxis‖ ≤ 1/8 := by
      rw [add_sub_right_comm]
      linarith only [norm_add_le (r-timeAxis) u,hr,hu]
    have hm := near_timelike hg hx
    have h₀ := near_timelike (x := timeAxis) hg (by simp)
    exact ⟨hm.1,h.signature.timelike_pair h₀.1
      ⟨h.orient,(h.signature.symm _ _).trans_lt hs⟩ hm⟩
  have hr' : ‖r‖ ≤ 2 := by linarith only [norm_le_norm_sub_add r timeAxis,hr,timeAxis_norm]
  linarith only [mul_le_mul_of_nonneg_left (h.connection_bound hg hr') ht.le,hd]

end Vacuum.Global
