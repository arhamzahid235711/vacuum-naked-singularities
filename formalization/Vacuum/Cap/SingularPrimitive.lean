module

public import Vacuum.Cap.TransverseGap

/-! The signed transverse weight is recovered by the zero-trace
primitive with the integrable t^(-1/2) source on the positive side. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison.Line

open Geometry Spin Shell Complex Spherical Calc Round Filter Set MeasureTheory

variable {L : Line} {t : ℝ}

theorem negative_power (L : Line) (ht : t ∈ L.ray) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 2) :
    t^(-a) ≤ mag (-a) (L.point t) ∧ mag (-a) (L.point t) ≤ 4*t^(-a) := by
  have hv := zero_lt_one.trans_le L.scale.1
  have hh : 1 ≤ L.v^a := Real.one_le_rpow L.scale.1 ha
  have hk : L.v^a ≤ 4 := by
    have he := Real.rpow_le_rpow_of_exponent_le L.scale.1 hb
    rw [Real.rpow_two] at he
    exact he.trans (L.annular ht).v_bound
  change t^(-a) ≤ |t/L.v|^(-a) ∧ |t/L.v|^(-a) ≤ _
  rw [abs_of_pos (div_pos ht.1 hv),Real.div_rpow ht.1.le hv.le,Real.rpow_neg hv.le,
    div_inv_eq_mul,mul_comm]
  exact ⟨le_mul_of_one_le_left (Real.rpow_nonneg ht.1.le _) hh,
    mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg ht.1.le _)⟩

def singularWeight (x : Vec) := x 0 ^ (-(1/2):ℝ)

theorem singular_cost (L : Line) : L.Cost singularWeight := by
  refine ⟨?_,fun _ ht => Real.rpow_nonneg ht.1.le _⟩
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le L.top_pos.le).mp
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -(1/2)))

theorem singular_total (L : Line) : L.integrate singularWeight ≤ 2 := by
  change (∫ t in Icc 0 L.top, t^(-(1/2):ℝ)) ≤ _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le L.top_pos.le,
    integral_rpow (.inl (by norm_num)),show -(1/2:ℝ)+1 = 1/2 by norm_num,
    Real.zero_rpow (by norm_num)]
  have hs := Real.rpow_le_one L.top_pos.le L.top_small (by norm_num : (0:ℝ) ≤ 1/2)
  linarith

theorem Cost.scale {U : Vec → ℝ} (h : L.Cost U) {a : ℝ} (ha : 0 ≤ a) :
    L.Cost (fun x => a*U x) :=
  ⟨Integrable.const_mul h.finite a,fun _ ht => mul_nonneg ha (h.nonneg _ ht)⟩

theorem integrate_scale (L : Line) (a : ℝ) (U : Vec → ℝ) :
    L.integrate (fun x => a*U x) = a*L.integrate U := integral_const_mul ..

theorem Cost.singular {f : Scalar} {U : Vec → ℝ} (h : L.Cost U)
    (hf : L.regular f) (hz : L.zeroTrace f)
    (he : ∀ s ∈ L.ray,
      s^(-(1/2):ℝ) * normSq (normal f (L.point s)) ≤ U (L.point s)) (ht : t ∈ L.ray) :
    mag (-(3/2)) (L.point t) * normSq (f (L.point t)) ≤ 4 * L.integrate U := by
  obtain ⟨hi,hm⟩ := h.control (c:=1) hf (fun s hs =>
    (he _ hs).trans_eq (one_mul (U (L.point s))).symm)
  obtain ⟨ha,hb⟩ := hf.close hz
  have hr := ha.outgoing ht.1 ht.2 hb hi
  rw [Function.update_self,Function.update_of_ne ht.1.ne',sub_zero,Function.comp_apply,
    ← normSq_eq_norm_sq] at hr
  have hv := (L.negative_power ht (a:=3/2) (by norm_num) (by norm_num)).2
  linarith only [hr,hm,h.total,mul_le_mul_of_nonneg_right hv (normSq_nonneg (f (L.point t)))]

end Line

namespace Face.Along

open Geometry Spin Shell Complex Spherical Calc Round Filter Set MeasureTheory

variable {P : Face} {n : ℕ} {ε : ℝ} {L : Line} {t : ℝ}

theorem transverse (h : P.Along n ε L) (ht : t ∈ L.ray) :
    mag (-(3/2)) (L.point t) * normSq (P.entry .CL (L.point t)) ≤
      10^9 * L.integrate (P.exposure ε) := by
  let a := 64*16384*36 * L.integrate (P.exposure ε)
  have ha : 0 ≤ a := mul_nonneg (by norm_num) h.exposure_cost.total
  have hb := h.exposure_cost.scale (show (0:ℝ) ≤ 36 by norm_num)
  have hc := L.singular_cost.scale ha
  have he (s : ℝ) (hs : s ∈ L.ray) :
      s^(-(1/2):ℝ) * normSq (normal (P.entry .CL) (L.point s)) ≤
        36*P.exposure ε (L.point s) + a*Line.singularWeight (L.point s) := by
    obtain ⟨hg,hv⟩ := L.negative_power hs (a:=1/2) (by norm_num) (by norm_num)
    apply (mul_le_mul_of_nonneg_right hg (normSq_nonneg _)).trans
    apply (h.samples s hs).transverse_rate.trans
    apply add_le_add le_rfl
    have hm := mul_le_mul hv (h.boost hs) (normSq_nonneg _) (by
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg hs.1.le _))
    change 16*(mag (-(1/2)) (L.point s)*_) ≤ a*s^(-(1/2):ℝ)
    unfold a
    linarith only [hm]
  have hw := (hb.plus hc).singular (f:=P.entry .CL) (fun s hs => (h.samples s hs).entry_reg .CL)
    h.seam.transverse he ht
  rw [hb.add hc,L.integrate_scale,L.integrate_scale] at hw
  have hu := mul_le_mul_of_nonneg_left L.singular_total ha
  unfold a at hu hw
  linarith only [hu,hw,h.exposure_cost.total]

end Face.Along
end Vacuum.Cap.Comparison
