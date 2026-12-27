module

public import Vacuum.Cap.Weight

/-!
The scale error is absorbed in the positive angular bulk.
The remaining signed integral is the flux against the gradient
of the spatial cutoff on a *fixed* regular strip.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Spherical Calc Round Filter Set MeasureTheory
open scoped Topology

variable {P Q : Face} {n : ℕ} {a b σ ε : ℝ}

namespace Face

def seam (P : Face) (C : Cutoff) (σ : ℝ) :=
  ∫ x, P.overlap C σ x ∂P.physical (31/169) (1/5)

theorem physical_shrink (P : Face) (ha : a ≤ 31/169) :
    (P.physical a (1/5)).restrict (RatioBand.strip (31/169) (1/5)) =
    P.physical (31/169) (1/5) := by
  have hm := (RatioBand.compact (31/169) (1/5)).measurableSet
  have hs : RatioBand.strip (31/169) (1/5) ⊆ RatioBand.strip a (1/5) := by
    intro x hx
    obtain ⟨hv,hh,hz⟩ := RatioBand.strip_iff.mp hx
    exact RatioBand.strip_iff.mpr ⟨hv,⟨ha.trans hh.1,hh.2⟩,hz⟩
  simp only [physical,blended,portion,extra,Lorentz.volumeOn,Measure.restrict_add,
    restrict_withDensity hm,Measure.restrict_restrict_of_subset hs]

theorem physical_ae (P : Face) (a b : ℝ) :
    ∀ᵐ x ∂P.physical a b, x ∈ RatioBand.strip a b :=
  (P.M.volume_mem (RatioBand.compact a b).measurableSet).filter_mono
    (ae_mono (blended_le _))

theorem seam_eq (P : Face) (C : Cutoff) (σ : ℝ) (ha : a ≤ 31/169) :
    (∫ x, P.overlap C σ x ∂P.physical a (1/5)) = P.seam C σ := by
  rw [seam,← P.physical_shrink ha,← integral_indicator
    (RatioBand.compact (31/169) (1/5)).measurableSet]
  apply integral_congr_ae
  filter_upwards [P.physical_ae a (1/5)] with x hx
  by_cases he : x ∈ RatioBand.strip (31/169) (1/5)
  · rw [indicator_of_mem he]
  rw [indicator_of_notMem he]
  obtain ⟨hv,hh,hz⟩ := RatioBand.strip_iff.mp hx
  exact P.overlap_off C σ (zero_lt_one.trans_le hv.1) (lt_of_not_ge fun hb =>
    he (RatioBand.strip_iff.mpr ⟨hv,⟨hb,hh.2⟩,hz⟩))

theorem Control.upper (h : P.Control a b n ε) (A : Multiplier) :
    (∫ x, P.weightedMass A x ∂P.physical a b) ≤
      256 * boxIntegral a b (P.weightedMass A) := by
  have hm := (RatioBand.compact a b).measurableSet
  have hv := (ae_restrict_mem (μ:=volume) hm).mono (fun _ hx => (h.bounds hx).2)
  have hn (x : Vec) (hx : x ∈ RatioBand.strip a b) : 0 ≤ P.weightedMass A x :=
    mul_nonneg (A.range x (h.samples x hx).region).1 (P.curvature_nonneg x)
  have hi : IntegrableOn (P.weightedMass A) (RatioBand.strip a b) :=
    (h.mass_cont A).integrableOn_compact (RatioBand.compact a b)
  obtain ⟨hi',he⟩ := annular_integral (RatioBand.compact a b) h.domain hv hi
    ((ae_restrict_mem hm).mono hn) le_rfl
  exact (integral_mono_measure (blended_le _) ((P.M.volume_mem hm).mono hn) hi').trans he

theorem Control.overlap_integrable (h : P.Control a b n ε) (C : Cutoff) (σ : ℝ) :
    Integrable (P.overlap C σ) (P.physical a b) :=
  h.integrate ((show ContinuousOn (power σ) (RatioBand.strip a b) from
    fun _ hx => (power_reg σ (h.samples _ hx).region.inside.2).continuousAt.continuousWithinAt
    ).mul (h.correction_cont C divider))

theorem Control.weighted (h : P.Control a (1/5) n ε) (C : Cutoff) (hs : σ ∈ Ioc 0 1)
    (ha : a ≤ 31/169) :
    remainder P C (scaled hs) a (1/5) ≤
      1024*σ*boxIntegral a (1/5) (P.weightedMass (scaled hs)) + P.seam C σ := by
  have hi := (h.integrate (h.mass_cont (scaled hs))).const_mul (4*σ)
  have hj := h.overlap_integrable C σ
  have ht : ∀ᵐ x ∂P.physical a (1/5), P.correctionFlux C (scaled hs) x ≤
      4*σ*P.weightedMass (scaled hs) x + P.overlap C σ x :=
    (P.physical_ae ..).mono fun _ hx =>
      scale_cost (h.samples _ hx).left.chart.toNormalizedAt (h.samples _ hx).region C hs
  apply (integral_mono_ae (h.integrate (h.correction_cont C (scaled hs))) (hi.add hj) ht).trans
  rw [integral_add' hi hj,integral_const_mul,P.seam_eq C σ ha]
  linarith only [mul_le_mul_of_nonneg_left (h.upper (scaled hs)) hs.1.le]

end Face
end Vacuum.Cap.Comparison
