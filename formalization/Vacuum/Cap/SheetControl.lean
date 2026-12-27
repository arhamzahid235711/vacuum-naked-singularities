module

public import Vacuum.Cap.ComparisonSheet

/-! Integrability on a comparison sheet from the shell samples and
curvature. The measures used for the angular Hodge estimates and
the incoming primitives are the two Fubini iterates. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc Round Filter Set MeasureTheory

namespace Face.Sample

variable {P : Face} {n : ℕ} {x : Vec} {ε : ℝ}
variable (h : P.Sample n x ε)
include h

theorem envelope_kernel : bound x ε ≤ 2 * kernel (x 0) :=
  h.clock.trans ((weak_env h.region.band).trans h.region.kernel_le)

theorem first_size : P.first x ≤ 12 * bound x ε := by
  have hh := mul_le_mul_of_nonneg_right h.size (loss_pos x)
  have hu : normSq (P.boost x) ≤ P.difference x * loss x := h.boost_difference
  unfold first square bound
  linarith only [hu,h.gain,hh,P.drift_le x 2 0,P.drift_le x 3 0]

theorem price_size : P.spend ε x ≤ P.curvature x + 360*kernel (x 0) := by
  linarith only [P.price_cut ε h.region,P.activated_le ε x,h.activation_size,h.first_size,
    h.envelope_kernel]

theorem trace_angular_cont : ContinuousAt (angular P.traceN) x := by
  have hd : ContDiffAt ℝ (↑(0+1:ℕ)) P.traceN x := by simpa using h.traceN_reg
  rw [← base_angular]
  exact (sumSq_cont (du_reg hd 2)).add (sumSq_cont (du_reg hd 3))

theorem incoming_cont : ContinuousAt (full P.incoming) x :=
  (h.activated_cont.sub h.exposure_cont).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => (add_sub_cancel_left _ _).symm)

theorem trace_angular_size : angular P.traceN x ≤ 256*kernel (x 0) := by
  have hm : angular P.traceN x ≤ P.gradients x := by
    unfold gradients
    linarith only [angular_nonneg P.incoming x,angular_nonneg P.outgoing x,
      angular_nonneg P.traceL x]
  linarith only [h.gradient_size,h.envelope_kernel,hm]

end Face.Sample

namespace Sheet.Rows

variable {P : Face} {S : Sheet} {n : ℕ} {ε : ℝ} {U : Vec → ℝ}
variable (h : S.Rows P n ε)
include h

theorem sample {p : ℝ × Point} (hp : p ∈ S.domain) : P.Sample n (S.position p) ε :=
  h.samples _ hp.1 _ hp.2

theorem measurable (hc : ∀ x, P.Sample n x ε → ContinuousAt U x) :
    AEStronglyMeasurable (U ∘ S.position) S.measure := by
  have hd : ContinuousOn (U ∘ S.position) S.domain :=
    fun _ hp => ((hc _ (h.sample hp)).comp S.position_continuous.continuousAt).continuousWithinAt
  rw [measure,Measure.prod_restrict]
  exact hd.aestronglyMeasurable (measurableSet_Ioc.prod disk_measurable)

theorem dominated {c : ℝ} (hc : ∀ x, P.Sample n x ε → ContinuousAt U x)
    (hp : ∀ x, 0 ≤ U x)
    (hd : ∀ x, P.Sample n x ε → U x ≤ P.curvature x + c * kernel (x 0)) :
    S.finite U := by
  apply (Integrable.add h.finite (S.finite_kernel.const_mul c)).mono' (h.measurable hc)
  filter_upwards [S.included] with p hm
  rw [Function.comp_apply,Real.norm_of_nonneg (hp _)]
  exact hd _ (h.sample hm)

theorem exposure : S.finite (P.exposure ε) :=
  h.dominated (fun _ hs => hs.exposure_cont) (P.exposure_nonneg _)
    (fun x hs => (P.activated_le ε x).trans hs.activation_size)

theorem activated : S.finite (P.activated ε) :=
  h.dominated (fun _ hs => hs.activated_cont) (P.activated_nonneg _)
    (fun _ hs => hs.activation_size)

theorem spend : S.finite (P.spend ε) :=
  h.dominated (fun _ hs => hs.control_cont) (fun x => P.raw_nonneg x ε)
    (fun _ hs => hs.price_size)

theorem incoming : S.finite (full P.incoming) :=
  h.dominated (fun _ hs => hs.incoming_cont)
    (fun _ => add_nonneg (angular_nonneg ..) (normSq_nonneg _))
    (fun x hs => (P.activated_incoming ε x).trans hs.activation_size)

theorem traceN : S.finite (angular P.traceN) :=
  h.dominated (fun _ hs => hs.trace_angular_cont) (angular_nonneg _)
    (fun _ hs => le_add_of_nonneg_of_le (P.curvature_nonneg _) hs.trace_angular_size)

theorem initial :
    S.total (angular P.traceN) + S.total (P.spend ε) ≤
      (1+2*10^12) * S.total (P.exposure ε) := by
  rw [← h.traceN.add h.spend]
  apply h.by_rays (h.traceN.plus h.spend) h.exposure
  intro z hz L ha hf _
  refine Line.majorize ha.exposure_cost hf (by norm_num) ?_
  intro t ht
  linarith only [ha.trace_angle ht,P.price_cut ε (L.annular ht),ha.first ht,ha.exposure_cost.total]

end Sheet.Rows
end Vacuum.Cap.Comparison
