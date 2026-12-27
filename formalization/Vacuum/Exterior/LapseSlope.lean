module

public import Vacuum.Exterior.IncomingExpansion

/-!
Eliminating a bounded logarithmic lapse correction
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Incoming
open Vacuum.Instability

/-- No limit of the derivative of the split error is assumed. -/
theorem bounded_slope {f d : ℝ → ℝ} {B L : ℝ}
    (hd : ∀ᶠ v in below, HasDerivAt f (d v) v)
    (hb : ∀ᶠ v in below, |f v| ≤ B)
    (ht : Tendsto (fun v => v * d v) below (𝓝 L)) : L = 0 := by
  by_contra hn
  have hl : 0 < |L| := abs_pos.mpr hn
  have he := (hd.and hb).and (ht.abs.eventually_const_lt (half_lt_self hl))
  obtain ⟨r,hr,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
  obtain ⟨a,ha,ha'⟩ := exists_between (show r < 0 from hr)
  have hf := Real.tendsto_log_nhdsNE_zero.mono_left (nhdsLT_le_nhdsNE 0)
  have hmem : ∀ᶠ b in below, b ∈ Ioo a 0 := Ioo_mem_nhdsLT ha'
  obtain ⟨b,hb',ht'⟩ := (hmem.and
    (hf.eventually (eventually_lt_atBot (Real.log a - 2*B/(|L|/2))))).exists
  have hab := hb'.1
  have hs : Icc a b ⊆ Ioo r 0 :=
    fun _ hv => ⟨ha.trans_le hv.1,hv.2.trans_lt hb'.2⟩
  have hg (v : ℝ) (hv : v ∈ Icc a b) : HasDerivAt Real.log v⁻¹ v :=
    Real.hasDerivAt_log (hs hv).2.ne
  obtain ⟨c,hc,hq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f d hab
    (fun _ hv => (h (hs hv)).1.1.continuousAt.continuousWithinAt)
    (fun _ hv => (h (hs (Ioo_subset_Icc_self hv))).1.1)
    Real.log Inv.inv
    (fun _ hv => (hg _ hv).continuousAt.continuousWithinAt)
    (fun _ hv => hg _ (Ioo_subset_Icc_self hv))
  have heq : (Real.log b - Real.log a) * (c*d c) = f b - f a := by
    rw [mul_left_comm,hq,mul_left_comm,mul_inv_cancel₀
      (hs (Ioo_subset_Icc_self hc)).2.ne,mul_one]
  have hu := (h (hs (Ioo_subset_Icc_self hc))).2
  have h₀ := (h (hs (left_mem_Icc.mpr hab.le))).1.2
  have h₁ := (h (hs (right_mem_Icc.mpr hab.le))).1.2
  have hp : 2*B/(|L|/2) < |Real.log b - Real.log a| := by
    change Real.log b < _ at ht'
    linarith [neg_le_abs (Real.log b - Real.log a)]
  have hz : |f b - f a| ≤ 2*B := (abs_sub _ _).trans (by linarith)
  rw [← heq,abs_mul] at hz
  exact (not_le.mpr ((div_lt_iff₀ (half_pos hl)).mp hp)) <|
    (mul_le_mul_of_nonneg_left hu.le (abs_nonneg _)).trans hz

theorem vanish_product {u b : ℝ → ℝ} {B : ℝ} (hu : Tendsto u below (𝓝 0))
    (hb : ∀ᶠ v in below, |b v| ≤ B) :
    Tendsto (fun v => u v * b v) below (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun v => ‖u v‖ * B) below (𝓝 0) by simpa using hu.norm.mul_const B)
  filter_upwards [hb] with v hv
  rw [norm_mul,Real.norm_eq_abs (b v)]
  exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)


variable {I : InteriorInput} {M : Lorentz} {o : Sky} {v : ℝ}

theorem split_regular (hs : I.split) (hv : v ∈ Ioo (-1:ℝ) 0) :
    HasDerivAt I.splitError (deriv I.spherical v + I.κ/v) v := by
  have hh := ((hasDerivAt_id' v).neg.log (by simpa using hv.2.ne)).const_mul I.κ
  have he : HasDerivAt (fun z => I.κ * Real.log (-z)) (I.κ / v) v := by
    convert! hh using 1
    simp [div_eq_mul_inv]
  exact (hs v hv).1.hasDerivAt.add he

/-- Convert the nonaffine coefficient in the measured lapse gauge.
The coefficient of κ is two because m is the squared lapse. -/
theorem lapse_term (h : Homogeneous (I.A o) M) (hs : I.split)
    (hv : v ∈ Ioo (-1:ℝ) 0) (y : Label) :
    v * dvAt (read (Real.log ∘ (I.A o).m)) v y +
      Angular.act (I.b o v) (read (Real.log ∘ (I.A o).m) v) y =
      2 * (v * deriv I.splitError v - I.κ - I.advected o v y) := by
  let f := Real.log ∘ (I.A o).m
  have hd := h.log_diff hv y
  have ha : deriv (fun w => I.h o w y) v =
      dvAt (read f) v y / 2 - deriv I.spherical v :=
    (((v_deriv hd).differentiableAt.hasDerivAt.div_const 2).sub (hs v hv).1.hasDerivAt).deriv
  have ht : DifferentiableAt ℝ (read f v) y :=
    hd.comp y (point_derivative v y).differentiableAt
  have hb : Angular.act (I.b o v) (I.h o v) y =
      Angular.act (I.b o v) (read f v) y / 2 := by
    have he : I.h o v = fun z => ((1/2:ℝ) • read f v) z - I.spherical v := by
      funext z
      change read f v z / 2 - _ = _
      rw [Pi.smul_apply,smul_eq_mul];ring
    rw [he,Angular.act,D,fderiv_sub_const,Angular.act,D]
    rw [fderiv_const_smul ht]
    exact show (1/2:ℝ) * (fderiv ℝ (read f v) y) (I.b o v y) = _ from by ring
  rw [(split_regular hs hv).deriv,InteriorInput.advected,ha,hb]
  change v * dvAt (read f) v y + Angular.act (I.b o v) (read f v) y = _
  have hv' := hv.2.ne
  field_simp
  ring

end Incoming
end Vacuum.Exterior
