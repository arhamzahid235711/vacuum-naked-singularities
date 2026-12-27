module

public import Vacuum.Global.CommonGerm
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# One-sided radial speed and an increasing cone height

The forward derivative of ‖x‖ at the axis is ‖x'‖. This handles
the entire axis without any differentiability of the radius there.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace Vacuum.Global.Cone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def speed (x v : E) : ℝ :=
  if ‖x‖ = 0 then ‖v‖ else ⟪x,v⟫ / ‖x‖

theorem speed_deriv {x : ℝ → E} {v : E} {s : ℝ} (h : HasDerivAt x v s) :
    HasDerivWithinAt (fun r => ‖x r‖) (speed (x s) v) (Ioi s) s := by
  unfold speed
  split_ifs with hs
  · rw [hasDerivWithinAt_iff_tendsto_slope]
    have ht := (hasDerivWithinAt_iff_tendsto_slope.mp
      (h.hasDerivWithinAt (s := Ioi s))).norm
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hp : 0 < r - s := sub_pos.mpr hr.1
    rw [slope_def_module,slope_def_field,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      norm_eq_zero.mp hs,sub_zero,norm_zero,sub_zero,div_eq_mul_inv,mul_comm]
  have hsq := h.norm_sq.sqrt (pow_ne_zero 2 hs)
  have he : (fun r => √(‖x r‖ ^ 2)) = fun r => ‖x r‖ := by
    funext r
    exact Real.sqrt_sq (norm_nonneg _)
  rw [he,Real.sqrt_sq (norm_nonneg _),mul_div_mul_left _ _ (show (2:ℝ) ≠ 0 by norm_num)] at hsq
  exact hsq.hasDerivWithinAt

def height (C t : ℝ) (x : E) := (t - ‖x‖) * Real.exp ((C+1)*t)

theorem height_deriv {x : ℝ → E} {v : E} {t : ℝ → ℝ} {s C d : ℝ}
    (hx : HasDerivAt x v s) (ht : HasDerivAt t d s) (hd : 0 < d) (hτ : ‖x s‖ < t s)
    (h : speed (x s) v ≤ (1 + C*(t s - ‖x s‖))*d) :
    ∃ b : ℝ, 0 < b ∧ HasDerivWithinAt (fun r => height C (t r) (x r)) b (Ioi s) s := by
  have hp := (ht.hasDerivWithinAt.sub (speed_deriv hx)).mul
    ((ht.const_mul (C+1)).exp.hasDerivWithinAt)
  refine ⟨_,?_,hp⟩
  have h' := mul_pos (mul_pos (sub_pos.mpr hτ) hd) (Real.exp_pos ((C+1)*t s))
  refine h'.trans_le ?_
  apply sub_nonneg.mp
  convert mul_nonneg (sub_nonneg.mpr h) (Real.exp_pos ((C+1)*t s)).le using 1
  simp only [Pi.sub_apply]
  ring

theorem grows {f : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) (hc : ContinuousOn f (Icc s t))
    (h : ∀ u ∈ Ico s t, ∃ b, 0 < b ∧ HasDerivWithinAt f b (Ioi u) u) :
    f s ≤ f t := by
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst) hc
  rcases hu.2.eq_or_lt with rfl|hu'
  · exact hm (left_mem_Icc.mpr hst)
  obtain ⟨b,hb,hd⟩ := h u ⟨hu.1,hu'⟩
  have ht := hasDerivWithinAt_iff_tendsto_slope.mp hd
  have hs : Ioi u \ {u} = Ioi u := by ext z; simp
  rw [hs] at ht
  obtain ⟨z,hz,h'⟩ := ((ht.eventually (eventually_gt_nhds hb)).and
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT hu'))).exists
  rw [slope_def_field] at hz
  have hp := (lt_div_iff₀ (sub_pos.mpr h'.1)).mp hz
  have hl : f z ≤ f u := hm ⟨hu.1.trans h'.1.le,h'.2⟩
  linarith

end Vacuum.Global.Cone
