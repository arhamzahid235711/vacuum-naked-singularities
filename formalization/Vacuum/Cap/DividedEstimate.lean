module

public import Vacuum.Cap.LineFactors

/-! Division by u follows integration of the true screen and shift
equations, without assuming a trace for either divided velocity. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison.Line

open Geometry Spin Spherical Calc Round Filter Set MeasureTheory Complex

variable {L : Line} {U : Vec → ℝ} {t c A : ℝ} {f : Scalar}

theorem Cost.divided (h : L.Cost U) (hf : L.regular f) (hz : L.zeroTrace f)
    (hc : 0 ≤ c) (he : ∀ s ∈ L.ray,
      normSq (normal f (L.point s)) ≤ c*(A + s^2 * U (L.point s)))
    (ht : t ∈ L.ray) :
    normSq (f (L.point t)) ≤ c * t^2 * (A + L.integrate U) := by
  let R := Icc 0 t
  let B := fun s => A + t * (U ∘ L.point) s
  have hr : R ⊆ L.segment := Icc_subset_Icc le_rfl ht.2
  have hp : ∀ᵐ s ∂volume.restrict R, s ∈ Ioc 0 t := by
    rw [show R = Icc 0 t from rfl,← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  have hg : IntegrableOn (U ∘ L.point) R := h.finite.mono_set hr
  have hb : IntegrableOn B R :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).add (hg.const_mul _)
  have hd : ∀ᵐ s ∂volume.restrict R,
      Primitive.energy 0 (normal f ∘ L.point) s ≤ c * B s := by
    filter_upwards [hp] with s hs
    have hu : s ∈ L.ray := ⟨hs.1,hs.2.trans ht.2⟩
    have hs' : s^2 ≤ t := by
      have hh : s ≤ 1 := hs.2.trans (ht.2.trans L.top_small)
      nlinarith [hs.1,hs.2]
    simp only [Primitive.energy,Real.rpow_zero,one_mul,Function.comp_apply,← normSq_eq_norm_sq]
    exact (he s hu).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_right hs' (h.nonneg s hu)) A) hc)
  have hi : IntegrableOn (Primitive.energy 0 (normal f ∘ L.point)) R := by
    apply (hb.const_mul c).mono' ((aux_integrable hf).mono_set hr)
    filter_upwards [hp,hd] with s hs hd'
    rw [Real.norm_of_nonneg (Primitive.energy_nonneg _ _ hs.1.le)]
    exact hd'
  have hm : Primitive.total t 0 (normal f ∘ L.point) ≤ c*(t*A + t*L.integrate U) := by
    apply (integral_mono_ae hi (hb.const_mul _) hd).trans
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ hc
    unfold B R
    rw [integral_add (integrableOn_const isCompact_Icc.measure_lt_top.ne) (hg.const_mul t),
      setIntegral_const,integral_const_mul,Real.volume_real_Icc_of_le ht.1.le,sub_zero,smul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set h.finite (L.positive_ae.mono h.nonneg)
        (Eventually.of_forall hr)) ht.1.le)
  obtain ⟨hu,hv⟩ := hf.close hz
  have hcur : Primitive.Curve t (Function.update (f ∘ L.point) 0 0) (normal f ∘ L.point) :=
    ⟨hu.field.mono (Ioc_subset_Ioc le_rfl ht.2),hu.source.mono (Ioc_subset_Ioc le_rfl ht.2),
      fun s hs => hu.derivative s (Ioo_subset_Ioo le_rfl ht.2 hs)⟩
  have ha := hcur.ordinary le_rfl ht.1.le le_rfl (hv.mono hr) hi
  rw [Function.update_self,Function.update_of_ne ht.1.ne',sub_zero,sub_zero,Function.comp_apply,
    ← normSq_eq_norm_sq] at ha
  linarith only [ha,mul_le_mul_of_nonneg_left hm ht.1.le]

theorem Cost.divided_rate {k : ℂ} {w : Scalar} (h : L.Cost U) (hw : Factor k w)
    (hf : L.regular f) (hz : L.zeroTrace f) (hc : 0 ≤ c) (he : ∀ s ∈ L.ray,
      normSq (rate k f (L.point s)) ≤ c*(A + s^2 * U (L.point s)))
    (ht : t ∈ L.ray) :
    normSq (f (L.point t)) ≤ 4096*c * t^2 * (A + L.integrate U) := by
  have hm (s : ℝ) (hs : s ∈ L.ray) :
      normSq (normal (fun y => w y*f y) (L.point s)) ≤ (256*c)*(A+s^2*U (L.point s)) := by
    rw [hw.law (L.annular hs) ((hf s hs).differentiableAt one_ne_zero),normSq_mul,mul_assoc 256]
    exact mul_le_mul (hw.upper (L.annular hs)) (he _ hs) (normSq_nonneg _) (by norm_num)
  have hb := h.divided (hf.multiply hw) (hz.multiply hw) (by positivity) hm ht
  linarith only [remove_factor hw ht f,hb]

end Vacuum.Cap.Comparison.Line
