module

public import Vacuum.Global.AffineBounds

/-!
# Scale decay from a scalar differential inequality at the centre (MS-R2)

The parameter t increases into the past. For a bounded time coordinate s,
write w = s' > 0. The linear coefficient in the inequality for w' is
controlled at the source, independent of the choice of extension chart.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

def SmallScale (f : ℝ → ℝ) := Tendsto (fun t => t * f t ^ 3) (𝓝[>] 0) (𝓝 0)

theorem scale_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin

theorem scale_zero : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

namespace SmallScale
variable {f g : ℝ → ℝ}

theorem of_fourth {B : ℝ} (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ f t ∧ t * f t ^ 4 ≤ B) :
    SmallScale f := by
  refine tendsto_order.mpr ⟨fun r hr => ?_,fun r hr => ?_⟩
  · filter_upwards [scale_pos,h] with t ht hf
    exact hr.trans_le (mul_nonneg ht.le (pow_nonneg hf.1 _))
  have hl : Tendsto (fun t : ℝ => t * B ^ 3) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using scale_zero.mul_const (B ^ 3)
  filter_upwards [scale_pos,h,hl.eventually (eventually_lt_nhds (pow_pos hr 4))] with t ht hf hlt
  apply lt_of_pow_lt_pow_left₀ 4 hr.le
  have he : (t * f t ^ 3) ^ 4 = t * (t * f t ^ 4)^3 := by ring
  rw [he]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg ht.le (by positivity)) hf.2 3) ht.le) hlt

theorem of_bound (h : SmallScale f) {C : ℝ}
    (hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ g t ∧ g t ≤ C * f t) : SmallScale g := by
  have ht : Tendsto (fun t => C ^ 3 * (t * f t ^ 3)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (show Tendsto _ _ _ from h).const_mul (C ^ 3)
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [scale_pos,hb] with t ht' hg
    exact mul_nonneg ht'.le (pow_nonneg hg.1 _)
  filter_upwards [scale_pos,hb] with t ht' hg
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.1 hg.2 3) ht'.le)
    (le_of_eq (by ring))

theorem one_add (h : SmallScale f) (hf : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ f t) :
    SmallScale (fun t => 1 + f t) := by
  have ht : Tendsto (fun t => 8 * (t + t * f t ^ 3)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [add_zero,mul_zero] using (scale_zero.add h).const_mul 8
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [scale_pos,hf] with t ht' hg
    exact mul_nonneg ht'.le (pow_nonneg (add_nonneg zero_le_one hg) _)
  filter_upwards [scale_pos,hf] with t ht' hg
  have he : (1 + f t)^3 ≤ 8 * (1 + f t ^ 3) := by
    rcases le_total (f t) 1 with ha|ha
    · have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + f t) (add_le_add_right ha 1) 3
      linarith only [h₁,pow_nonneg hg 3]
    have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + f t) (add_le_add_left ha (f t)) 3
    linarith only [h₁]
  exact le_trans (mul_le_mul_of_nonneg_left he ht'.le) (le_of_eq (by ring))

theorem linear (h : SmallScale f) (hf : ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 ≤ f t) :
    Tendsto (fun t => t * f t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [scale_pos,hf] with t ht' hg
    exact mul_nonneg ht'.le (zero_le_one.trans hg)
  filter_upwards [scale_pos,hf] with t ht' hg
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ hg (by norm_num)) ht'.le

end SmallScale

structure CentreSpeed (s w : ℝ → ℝ) (C t : ℝ) : Prop where
  positive : 0 < w t
  time : HasDerivAt s (w t) t
  acceleration : ∃ r : ℝ, HasDerivAt w r t ∧ 0 ≤ 4 * t * r + w t + 4 * t * C * w t ^ 2

namespace CentreSpeed
variable {s w : ℝ → ℝ} {C t : ℝ}

theorem log_bound (h : CentreSpeed s w C t) (ht : 0 < t) :
    ∃ d : ℝ, HasDerivAt
      (fun u => -(4 * Real.log (w u) + Real.log u + 4 * C * s u)) d t ∧ d ≤ 0 := by
  obtain ⟨r,hr,ha⟩ := h.acceleration
  refine ⟨_, ((((hr.log h.positive.ne').const_mul 4).add
    ((hasDerivAt_id' t).log ht.ne')).add (h.time.const_mul (4 * C))).neg,?_⟩
  rw [neg_nonpos]
  have hp := h.positive
  field_simp
  linarith only [ha]

theorem small {L : ℝ} (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), CentreSpeed s w C t ∧ L ≤ C * s t) :
    SmallScale w := by
  obtain ⟨b,hb,hb'⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp h
  have hm := antitone_of_slope (convex_Ioc 0 b) (fun _ ht => (hb' ht).1.log_bound ht.1)
  have hb₀ := right_mem_Ioc.mpr hb
  let B := Real.exp (4 * Real.log (w b) + Real.log b + 4 * C * s b - 4 * L)
  apply SmallScale.of_fourth (B := B)
  filter_upwards [Ioc_mem_nhdsGT hb] with t ht
  have hw := (hb' ht).1.positive
  refine ⟨hw.le,(Real.log_le_iff_le_exp (mul_pos ht.1 (pow_pos hw 4))).mp ?_⟩
  rw [Real.log_mul ht.1.ne' (pow_pos hw 4).ne',Real.log_pow,Nat.cast_ofNat]
  linarith only [hm ht hb₀ ht.2,(hb' ht).2]

end CentreSpeed
end Vacuum.Global
