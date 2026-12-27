module

public import Vacuum.Rough.Clock

/-!
# Loss of L² curvature on a full collar of the marked cut

The clock is allowed to depend on direction. The leading profile is
measured in a fixed angular metric and only its integrated square is
used. In particular no fixed generator is assumed to attain a pointwise
lower bound at all small scales.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace Vacuum.Rough

variable {D E W : Type*} [MeasurableSpace D] [NormedAddCommGroup E] [NormedAddCommGroup W]
    {ν : Measure D} [IsFiniteMeasure ν] {b κ c C : ℝ} {K : Set (ℝ × D)} {S : Set D}
    {Λ : D → ℝ → ℝ} {R : ℝ × D → E} {A : ℝ × D → W}

def weighted (A : ℝ × D → W) (κ : ℝ) (p : ℝ × D) : ℝ :=
  p.1^(-2*κ) * ‖A p‖^2

private theorem point {z v r w : ℝ} (hz : 0 < z) (hc : 0 < c)
    (hv : c * z ^ (-2*κ) ≤ v)
    (hw : |w| ≤ C * (r + z ^ (-(1:ℝ)/10))) :
    ‖z^(-2*κ) * w^2‖ ≤
       (2*C^2/c) * (|v| * r^2) + 2*C^2 * z^(-2*κ-1/5) := by
  let h := z^(-(1:ℝ)/10)
  have hz' := Real.rpow_pos_of_pos hz (-2*κ)
  have hsq : z^(-2*κ-1/5) = z^(-2*κ) * h^2 := by
    unfold h
    rw [← Real.rpow_mul_natCast hz.le, ← Real.rpow_add hz]
    congr 1
    norm_num [sub_eq_add_neg]
  have h₁ : w^2 ≤ 2*C^2*r^2 + 2*C^2*h^2 := by
    have h' : |w|^2 ≤ (C*(r+h))^2 := pow_le_pow_left₀ (abs_nonneg _) hw _
    rw [sq_abs] at h'
    nlinarith only [h',sq_nonneg (C*(r-h))]
  have h₂ : z^(-2*κ) * (2*C^2*r^2) ≤ (2*C^2/c) * (|v| * r^2) := by
    have h' := mul_le_mul_of_nonneg_right (hv.trans (le_abs_self _))
      (show 0 ≤ 2*C^2*r^2 from by positivity)
    field_simp
    simp only [neg_mul] at h' ⊢
    linarith only [h']
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hsq]
  nlinarith only [mul_le_mul_of_nonneg_left h₁ hz'.le,h₂]

/-- The one-sided leading norm is not assumed comparable pointwise to
the actual norm. Its possible pointwise excess of order z^(-1/10) is
absorbed in a finite integral. -/
theorem transfer (h : Clock S K Λ b κ c)
    (hs : ∀ᵐ y ∂ν, y ∈ S) (hk : MeasurableSet K)
    (hb : 0 < b) (he : 6*κ ≤ 1)
    (ha : AEStronglyMeasurable A ((volume.restrict (Ioo 0 b)).prod ν))
    (herr : ∀ y ∈ S, ∀ z, z ∈ Ioo 0 b →
      ‖A (z,y)‖ ≤ C * (‖R (Λ y z,y)‖ + z ^ (-(1:ℝ)/10)))
    (hi : IntegrableOn (fun p => ‖R p‖^2) K (volume.prod ν)) :
    Integrable (weighted A κ) ((volume.restrict (Ioo 0 b)).prod ν) := by
  have hm : AEStronglyMeasurable (weighted A κ) ((volume.restrict (Ioo 0 b)).prod ν) :=
    ((measurable_fst.pow_const (-2*κ)).aestronglyMeasurable).mul (ha.norm.pow 2)
  have hu : IntegrableOn (fun z => z ^ (-2*κ-1/5)) (Ioo 0 b) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hb).mpr (by linarith)
  refine h.dominated hs hk hi hm (hu.const_mul (2*C^2))
    (show 0 ≤ 2*C^2/c from div_nonneg (by positivity) h.rate.le) ?_
  intro y hy₀ z hz
  exact point hz.1 h.rate (h.speed y hy₀ z hz) ((abs_of_nonneg (norm_nonneg _)).trans_le (herr y hy₀ z hz))

theorem non_square {f : ℝ} (h : Clock S K Λ b κ c)
    (hs : ∀ᵐ y ∂ν, y ∈ S) (hk : MeasurableSet K)
    (hb : 0 < b) (he : 6*κ ≤ 1)
    (ha : AEStronglyMeasurable A ((volume.restrict (Ioo 0 b)).prod ν))
    (herr : ∀ y ∈ S, ∀ z, z ∈ Ioo 0 b →
      ‖A (z,y)‖ ≤ C * (‖R (Λ y z,y)‖ + z ^ (-(1:ℝ)/10)))
    (hf : 0 < f)
    (energy : ∀ z ∈ Ioo 0 b, (∫ y, ‖A (z,y)‖^2 ∂ν) = f * z^(-2+8*κ)) :
    ¬ IntegrableOn (fun p => ‖R p‖^2) K (volume.prod ν) := by
  intro hi
  have ht := (transfer h hs hk hb he ha herr hi).integral_prod_left
  have hn : IntegrableOn (fun z => z^(-2+6*κ)) (Ioo 0 b) := by
    refine (ht.div_const f).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    simp only [weighted,integral_const_mul,energy z hz]
    have eq : z^(-2+6*κ) = z^(-2*κ) * z^(-2+8*κ) := by
      rw [← Real.rpow_add hz.1]
      congr 1; ring
    rw [eq]
    field_simp
  exact (show -1 < -2 + 6*κ from (intervalIntegral.integrableOn_Ioo_rpow_iff hb).mp hn).not_ge
    (by linarith)

omit [IsFiniteMeasure ν] in
/-- Bounded variation of the angular area density transfers the
nonintegrability statement in the required direction. -/
theorem replace_area {μ : Measure D} [SFinite μ] {M : ENNReal}
    (h : ¬ IntegrableOn (fun p => ‖R p‖^2) K (volume.prod ν))
    (hm : M ≠ ⊤) (ha : ν ≤ M • μ) :
    ¬ IntegrableOn (fun p => ‖R p‖^2) K (volume.prod μ) := by
  intro hi
  apply h
  apply IntegrableOn.mono_measure _ (Measure.prod_mono (le_refl volume) ha)
  rw [Measure.prod_smul_right,IntegrableOn,Measure.restrict_smul]
  exact hi.smul_measure hm

end Vacuum.Rough
