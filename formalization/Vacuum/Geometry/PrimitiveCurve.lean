module

public import Vacuum.Geometry.PrimitiveEnergy
import Mathlib.Tactic.Linarith

/-!
A ray on the positive half of a signed optical interval. At the
singular primitive exponent no continuity or integrability of the
source through the endpoint is assumed.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Primitive

open MeasureTheory Set Filter

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {a b R σ C : ℝ} {f g : ℝ → V}

structure Curve (R : ℝ) (f g : ℝ → V) : Prop where
  field : ContinuousOn f (Ioc 0 R)
  source : ContinuousOn g (Ioc 0 R)
  derivative : ∀ t ∈ Ioo 0 R, HasDerivAt f (g t) t

def total (R σ : ℝ) (g : ℝ → V) := ∫ t in Icc 0 R, energy σ g t

omit [NormedSpace ℝ V] [CompleteSpace V] in
theorem total_nonneg (R σ : ℝ) (g : ℝ → V) : 0 ≤ total R σ g :=
  setIntegral_nonneg measurableSet_Icc fun _ ht => energy_nonneg _ _ ht.1

omit [NormedSpace ℝ V] [CompleteSpace V] in
theorem total_bound (ha : 0 ≤ a) (hb : b ≤ R)
    (he : IntegrableOn (energy σ g) (Icc 0 R)) :
    (∫ t in Icc a b, energy σ g t) ≤ total R σ g := by
  apply setIntegral_mono_set he
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact energy_nonneg _ _ ht.1
  · exact Eventually.of_forall fun _ ht => Icc_subset_Icc ha hb ht

omit [NormedSpace ℝ V] [CompleteSpace V] in
theorem weighted_integrable (ha : 0 ≤ a)
    (hg : ContinuousOn g (Ioc a b)) (he : IntegrableOn (energy σ g) (Icc a b))
    (hk : IntegrableOn (fun t : ℝ => t^(-σ)) (Icc a b)) :
    IntegrableOn g (Icc a b) := by
  have hs : AEStronglyMeasurable g (volume.restrict (Icc a b)) := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact hg.aestronglyMeasurable measurableSet_Ioc
  apply (hk.add he).mono' hs
  have hm : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioc a b := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [hm] with t ht
  have hp := ha.trans_lt ht.1
  change ‖g t‖ ≤ t^(-σ) + energy σ g t
  unfold energy
  linarith only [young σ 1 1 hp ‖g t‖,norm_nonneg (g t)]

theorem Curve.comparison (h : Curve R f g) (ha : 0 ≤ a) (hb : b ≤ R) (hab : a ≤ b)
    (hc : 0 < C) (hf : ContinuousOn f (Icc a b))
    (he : IntegrableOn (energy σ g) (Icc 0 R))
    (hk : IntegrableOn (fun t : ℝ => t^(-σ)) (Icc a b))
    (hw : (∫ t in Icc a b, t^(-σ)) ≤ C) :
    ‖f b - f a‖^2 ≤ C * total R σ g := by
  have hd := he.mono_set (Icc_subset_Icc ha hb)
  have hg := weighted_integrable ha (h.source.mono (Ioc_subset_Ioc ha hb)) hd hk
  have hh := weighted ha hab hc hf (fun t ht =>
    h.derivative t (Ioo_subset_Ioo ha hb ht)) hg hd hk hw
  exact hh.trans (mul_le_mul_of_nonneg_left (total_bound ha hb he) hc.le)

end Vacuum.Geometry.Primitive
