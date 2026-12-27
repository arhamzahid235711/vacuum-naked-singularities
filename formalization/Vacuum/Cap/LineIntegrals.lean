module

public import Vacuum.Cap.IncomingLine

/-! Dominating primitives on the measured incoming interval. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison.Line

open Geometry Spin Spherical Calc Primitive Filter Set MeasureTheory Complex

structure Cost (L : Line) (U : Vec → ℝ) : Prop where
  finite : L.finite U
  nonneg : ∀ t ∈ L.ray, 0 ≤ U (L.point t)

variable {L : Line} {U V : Vec → ℝ} {f : Scalar} {σ c : ℝ}

theorem Cost.total (h : L.Cost U) : 0 ≤ L.integrate U :=
  integral_nonneg_of_ae (L.positive_ae.mono h.nonneg)

theorem Cost.plus (h : L.Cost U) (g : L.Cost V) : L.Cost (fun x => U x + V x) :=
  ⟨Integrable.add h.finite g.finite,fun t ht => add_nonneg (h.nonneg t ht) (g.nonneg t ht)⟩

theorem Cost.add (h : L.Cost U) (g : L.Cost V) :
    L.integrate (fun x => U x + V x) = L.integrate U + L.integrate V :=
  integral_add h.finite g.finite

theorem Cost.plus_constant (h : L.Cost U) (hc : 0 ≤ c) : L.Cost (fun x => U x + c) :=
  h.plus (V:=fun _ => c) ⟨integrableOn_const isCompact_Icc.measure_lt_top.ne,fun _ _ => hc⟩

theorem Cost.add_constant (h : L.Cost U) (hc : 0 ≤ c) :
    L.integrate (fun x => U x + c) ≤ L.integrate U + c := by
  rw [h.add (V:=fun _ => c) ⟨integrableOn_const isCompact_Icc.measure_lt_top.ne,fun _ _ => hc⟩]
  apply add_le_add le_rfl
  rw [integrate,setIntegral_const,segment,Real.volume_real_Icc_of_le L.top_pos.le,sub_zero,
    smul_eq_mul]
  exact mul_le_of_le_one_left hc L.top_small

theorem Cost.control (h : L.Cost U) (hf : L.regular f)
    (he : ∀ t ∈ L.ray,
      t^σ * normSq (normal f (L.point t)) ≤ c * U (L.point t)) :
    IntegrableOn (energy σ (normal f ∘ L.point)) L.segment ∧
      Primitive.total L.top σ (normal f ∘ L.point) ≤ c * L.integrate U := by
  have ht : ∀ᵐ t ∂volume.restrict L.segment,
      energy σ (normal f ∘ L.point) t ≤ c * (U ∘ L.point) t :=
    by
      filter_upwards [L.positive_ae] with t ht
      simpa only [energy,Function.comp_apply,normSq_eq_norm_sq] using he t ht
  have hu : IntegrableOn (energy σ (normal f ∘ L.point)) L.segment := by
    apply (Integrable.const_mul h.finite c).mono' (aux_integrable hf)
    filter_upwards [ht,L.positive_ae] with t hb hp
    rw [Real.norm_of_nonneg (energy_nonneg _ _ hp.1.le)]
    exact hb
  exact ⟨hu,(integral_mono_ae hu (Integrable.const_mul h.finite c) ht).trans_eq
    (integral_const_mul ..)⟩

theorem loss_cancel (L : Line) {t : ℝ} (ht : t ∈ L.ray) :
    t^(1/3:ℝ) * loss (L.point t) ≤ 2 := by
  have hv : 0 < L.v := zero_lt_one.trans_le L.scale.1
  have hh : 0 < t^(1/3:ℝ) := Real.rpow_pos_of_pos ht.1 _
  change t^(1/3:ℝ) * |t/L.v|^(-(1/3:ℝ)) ≤ _
  rw [abs_of_pos (div_pos ht.1 hv),Real.rpow_neg (div_pos ht.1 hv).le,
    Real.div_rpow ht.1.le hv.le,inv_div,mul_div_cancel₀ _ hh.ne']
  exact small_power hv.le L.scale.2

theorem cost_kernel (L : Line) {t : ℝ} (ht : t ∈ L.ray) :
    (∫ s in Icc 0 t, s^(-(1/3):ℝ)) ≤ 2 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.1.le,
    integral_rpow (.inl (by norm_num)),show -(1/3:ℝ)+1 = 2/3 by norm_num,
    Real.zero_rpow (by norm_num)]
  have hs := Real.rpow_le_one ht.1.le (ht.2.trans L.top_small) (by norm_num : (0:ℝ) ≤ 2/3)
  linarith

theorem Cost.primitive (h : L.Cost U) (hf : L.regular f) (hz : L.zeroTrace f)
    (hc : 0 ≤ c) (he : ∀ t ∈ L.ray,
      normSq (normal f (L.point t)) ≤ c * (loss (L.point t) * U (L.point t)))
    {t : ℝ} (ht : t ∈ L.ray) :
    normSq (f (L.point t)) ≤ 4*c * L.integrate U := by
  have hv (s : ℝ) (hs : s ∈ L.ray) :
      s^(1/3:ℝ) * normSq (normal f (L.point s)) ≤ (2*c) * U (L.point s) := by
    apply (mul_le_mul_of_nonneg_left (he s hs) (Real.rpow_nonneg hs.1.le _)).trans
    have hh := mul_le_mul_of_nonneg_right (L.loss_cancel hs)
      (mul_nonneg hc (h.nonneg s hs))
    linarith only [hh]
  obtain ⟨hi,hm⟩ := h.control hf hv
  obtain ⟨ha,hb⟩ := hf.close hz
  have hk := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).mp
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -(1/3)))
  have hr := ha.comparison le_rfl ht.2 ht.1.le (by norm_num : (0:ℝ)<2)
    (hb.mono (Icc_subset_Icc le_rfl ht.2)) hi hk (L.cost_kernel ht)
  rw [Function.update_self,Function.update_of_ne ht.1.ne',sub_zero,Function.comp_apply,
    ← normSq_eq_norm_sq] at hr
  linarith only [hr,hm]

end Vacuum.Cap.Comparison.Line
