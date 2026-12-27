module

public import Vacuum.Cap.ShiftRecovery

/-! Uniform recovery of the weighted incoming shear by averaging in
the interior. This uses only the unweighted integral obtained from
Codazzi. No value of this shear on the front is needed. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc Round Primitive Filter Set MeasureTheory

namespace Face

variable {P : Face} {x : Vec} {n : ℕ} {ε : ℝ}

theorem Germ.incoming_law (h : P.Germ x) :
    normal P.incoming x = -P.wave 0 x + 2*(rho x*P.incoming x) -
      2*change (connectionField P.M P.E .Bbar) (connectionField P.N P.F .Bbar)
        (Bm P.M P.E) (Bm P.N P.F) x := by
  have hd : normal P.incoming x =
      D (P.E 0 x) (Bm P.M P.E) x - D (P.F 0 x) (Bm P.N P.F) x := by
    rw [h.N_left,h.N_right]
    exact D_sub _ h.left.Bm_diff h.right.Bm_diff
  rw [hd,N_shear h.left h.vacuum_left,N_shear h.right h.vacuum_right,
    trace_entry h.left,trace_entry h.right]
  simp only [change,wave,incoming,Pi.sub_apply]
  ring

theorem Sample.incoming_rate (h : P.Sample n x ε) :
    power (x 0/x 1) * normSq (normal P.incoming x) ≤ 132*P.activated ε x := by
  have ht := h.linear .Bbar
  have hb : P.Linear ε x (Bm P.M P.E) (Bm P.N P.F) := h.linear .Bm
  have hw : power (x 0/x 1) * normSq (P.wave 0 x) ≤ P.activated ε x :=
    (density0 (x 0/x 1) (W P.M P.E x-W P.N P.F x)).trans
      ((P.exposure_curvature _ _).trans (P.activated_le _ _))
  have hp := h.region.band.pow_upper.trans h.region.band.unit
  have hh : normSq (P.incoming x) ≤ P.activated ε x :=
    (le_add_of_nonneg_left (angular_nonneg ..)).trans (P.activated_incoming _ _)
  have hc := mul_le_mul (radius_bounds h.region).1 hh (normSq_nonneg _) (by norm_num)
  have hs (a b c : ℂ) (he : normSq b ≤ 4*P.activated ε x)
      (hf : normSq c ≤ 4*P.activated ε x) :
      power (x 0/x 1)*normSq (-a+2*b-2*c) ≤
        4*(power (x 0/x 1)*normSq a + 32*P.activated ε x) := by
    apply (mul_le_mul_of_nonneg_left (norm_three _ _ _) (Band.pow_nonneg _)).trans
    rw [normSq_neg,norm_two_mul,norm_two_mul]
    linarith only [he,hf,mul_le_of_le_one_left (normSq_nonneg b) hp,
      mul_le_of_le_one_left (normSq_nonneg c) hp]
  rw [h.here.incoming_law]
  apply (hs _ _ _ (by rw [normSq_mul]; exact hc) ((ht.product hb h.region).trans
    (mul_le_mul_of_nonneg_left (P.activated_le _ _) (by norm_num)))).trans
  linarith only [hw]

end Face
theorem Line.incoming_weight (L : Line) {t : ℝ} (ht : t ∈ L.ray) :
    t^(4/3:ℝ) ≤ 4*power (L.point t 0 / L.point t 1) := by
  have hv := zero_lt_one.trans_le L.scale.1
  have hh : L.v^(4/3:ℝ) ≤ 4 := by
    have hp := Real.rpow_le_rpow_of_exponent_le L.scale.1 (by norm_num : (4/3:ℝ) ≤ 2)
    rw [Real.rpow_two] at hp
    exact hp.trans (L.annular ht).v_bound
  change _ ≤ 4*|t/L.v|^(4/3:ℝ)
  rw [← show t / L.v * L.v = t by field_simp] -- applied to both occurrences
  rw [abs_of_pos (div_pos (mul_pos (div_pos ht.1 hv) hv) hv),
    mul_div_cancel_right₀ _ hv.ne',Real.mul_rpow (div_pos ht.1 hv).le hv.le,mul_comm]
  exact mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg (div_pos ht.1 hv).le _)

theorem Line.Cost.square {L : Line} {U : Vec → ℝ} {f : Scalar}
    (h : L.Cost U) (hf : L.regular f) (he : ∀ t ∈ L.ray,
      normSq (f (L.point t)) ≤ U (L.point t)) :
    IntegrableOn (fun t => ‖(f ∘ L.point) t‖^2) L.segment ∧
    (∫ t in L.segment, ‖(f ∘ L.point) t‖^2) ≤ L.integrate U := by
  have hm : AEStronglyMeasurable (fun t => ‖(f ∘ L.point) t‖^2)
      (volume.restrict L.segment) := by
    rw [Line.segment,← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (hf.curve.field.norm.pow 2).aestronglyMeasurable measurableSet_Ioc
  have hd : ∀ᵐ t ∂volume.restrict L.segment, ‖(f ∘ L.point) t‖^2 ≤ (U ∘ L.point) t := by
    filter_upwards [L.positive_ae] with t ht
    rw [← normSq_eq_norm_sq]
    exact he t ht
  have hi : IntegrableOn (fun t => ‖(f ∘ L.point) t‖^2) L.segment := by
    apply (show Integrable (U ∘ L.point) (volume.restrict L.segment) from h.finite).mono' hm
    filter_upwards [hd] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact ht
  exact ⟨hi,integral_mono_ae hi h.finite hd⟩

theorem Face.Along.averaged {P : Face} {n : ℕ} {ε t : ℝ} {L : Line} (h : P.Along n ε L)
    (ht : t ∈ L.ray) :
    t^(1/3:ℝ)*normSq (P.incoming (L.point t)) ≤ 6400 * L.integrate (P.activated ε) := by
  have hr : L.regular P.incoming := fun _ hs => (h.samples _ hs).entry_reg .Bm
  have hh (s : ℝ) (hs : s ∈ L.ray) :
      s^(4/3:ℝ) * normSq (normal P.incoming (L.point s)) ≤ 528*P.activated ε (L.point s) := by
    have hu := mul_le_mul_of_nonneg_right (L.incoming_weight hs)
      (normSq_nonneg (normal P.incoming (L.point s)))
    linarith only [hu,(h.samples s hs).incoming_rate]
  obtain ⟨hi,hb⟩ := h.activated_cost.control hr hh
  obtain ⟨hf,hg⟩ := h.activated_cost.square hr
    (fun s _ => (le_add_of_nonneg_left (angular_nonneg P.incoming (L.point s))).trans
      (P.activated_incoming _ _))
  have hv := hr.curve.incoming_average L.top_pos (L.top_small.trans (by norm_num))
    (Ioc_subset_Icc_self ht) hf hi
  have hd : 8/L.top ≤ 40 := by
    rw [div_le_iff₀ L.top_pos]
    linarith only [L.length.1]
  have hu := mul_le_mul_of_nonneg_right hd h.activated_cost.total
  have hx := mul_le_mul_of_nonneg_left hg (div_nonneg (by norm_num : (0:ℝ) ≤ 8) L.top_pos.le)
  unfold Line.segment at hx
  rw [normSq_eq_norm_sq]
  simp only [Function.comp_apply] at hv hx
  linarith only [hv,hb,hx,hu,h.activated_cost.total]

end Vacuum.Cap.Comparison
