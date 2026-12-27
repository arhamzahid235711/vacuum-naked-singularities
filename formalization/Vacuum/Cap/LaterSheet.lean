module

public import Vacuum.Cap.LaterRates

/-! The outgoing estimates are integrated on the identical sheet and
with the same time and angular measures as the incoming estimates. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc Round Filter Set MeasureTheory

namespace Face.Sample

variable {P : Face} {n : ℕ} {x : Vec} {ε : ℝ}
variable (h : P.Sample n x ε)
include h

theorem outgoing_cont : ContinuousAt (full P.outgoing) x := by
  have hh : ContDiffAt ℝ (↑(0+1:ℕ)) P.outgoing x := by norm_num; exact h.entry_reg .Cbar
  have ha : ContinuousAt (angular P.outgoing) x := by
    rw [← base_angular]
    exact (sumSq_cont (du_reg hh 2)).add (sumSq_cont (du_reg hh 3))
  exact ha.add (continuous_normSq.continuousAt.comp hh.continuousAt)

theorem outgoing_size : full P.outgoing x ≤ 72*kernel (x 0) := by
  have ht : normSq (P.outgoing x) ≤ 4*bound x ε := by
    have he := mul_le_mul_of_nonneg_right h.size (loss_pos x)
    change normSq (P.entry .Cbar x) ≤ _
    unfold bound
    linarith only [h.conn .Cbar,he]
  have hs : angular P.outgoing x ≤ 32*bound x ε := h.angle_size (j:=.Cbar) (by simp)
  unfold full square
  linarith only [hs,ht,h.envelope_kernel]

theorem scalar_angular_cont : ContinuousAt (angular P.traceL) x := by
  have hd : ContDiffAt ℝ (↑(0+1:ℕ)) P.traceL x := by simpa using h.traceL_reg
  rw [← base_angular]
  exact (sumSq_cont (du_reg hd 2)).add (sumSq_cont (du_reg hd 3))

theorem scalar_angular_size : angular P.traceL x ≤ 256*kernel (x 0) := by
  have hm : angular P.traceL x ≤ P.gradients x := by
    unfold gradients
    linarith only [angular_nonneg P.incoming x,angular_nonneg P.outgoing x,
      angular_nonneg P.traceN x]
  linarith only [h.gradient_size,h.envelope_kernel,hm]

end Face.Sample

namespace Sheet.Rows

variable {S : Sheet} {P : Face} {n : ℕ} {ε : ℝ}
variable (h : S.Rows P n ε)
include h

theorem outgoing : S.finite (full P.outgoing) :=
  h.dominated (fun _ hs => hs.outgoing_cont)
    (fun _ => add_nonneg (angular_nonneg ..) (normSq_nonneg _))
    (fun _ hs => le_add_of_nonneg_of_le (P.curvature_nonneg _) hs.outgoing_size)

theorem traceL : S.finite (angular P.traceL) :=
  h.dominated (fun _ hs => hs.scalar_angular_cont) (angular_nonneg _)
    (fun _ hs => le_add_of_nonneg_of_le (P.curvature_nonneg _) hs.scalar_angular_size)

theorem gradients : S.finite P.gradients :=
  h.dominated (c:=256) (fun _ hs => hs.gradients_cont) P.gradients_nonneg
    (fun x hs => le_add_of_nonneg_of_le (P.curvature_nonneg _)
      (by linarith only [hs.gradient_size,hs.envelope_kernel]))

theorem outgoing_budget :
    S.total (full P.outgoing) ≤ (0+16384*720) * S.total (P.activated ε) := by
  apply h.by_rays h.outgoing h.activated
  intro z hz L ha hf _
  apply Line.majorize ha.activated_cost hf (by norm_num)
  intro t ht
  rw [zero_mul,zero_add]
  exact ha.outgoing_full ht

theorem gradient_budget :
    S.total P.gradients ≤ S.total (P.activated ε) + S.total (angular P.traceN) +
      S.total (full P.outgoing) + S.total (angular P.traceL) := by
  rw [← h.activated.add h.traceN,← (h.activated.plus h.traceN).add h.outgoing,
    ← ((h.activated.plus h.traceN).plus h.outgoing).add h.traceL]
  apply integral_mono_ae h.gradients (((h.activated.plus h.traceN).plus h.outgoing).plus h.traceL)
  apply Eventually.of_forall
  intro p
  simp only [Function.comp_apply,Face.gradients,Face.activated,full,square]
  linarith only [P.exposure_nonneg ε (S.position p),
    normSq_nonneg (P.incoming (S.position p)),normSq_nonneg (P.outgoing (S.position p))]

omit h
theorem spend_nonnegative (S : Sheet) (P : Face) (ε : ℝ) : 0 ≤ S.total (P.spend ε) :=
  S.total_nonneg _ (fun x => P.raw_nonneg x ε)

theorem exposure_nonnegative (S : Sheet) (P : Face) (ε : ℝ) : 0 ≤ S.total (P.exposure ε) :=
  S.total_nonneg _ (P.exposure_nonneg ε)

theorem trace_nonnegative (S : Sheet) (P : Face) : 0 ≤ S.total (angular P.traceN) :=
  S.total_nonneg _ (angular_nonneg _)

include h
theorem exposed : S.total (P.exposure ε) ≤ S.total (P.activated ε) :=
  integral_mono_ae h.exposure h.activated (Eventually.of_forall fun _ => P.activated_le ..)

theorem forces :
    S.total (full P.outgoing) + S.total (P.spend ε) ≤
      4*10^12 * S.total (P.activated ε) := by
  linarith only [h.outgoing_budget,h.initial,trace_nonnegative S P,h.exposed,exposure_nonnegative S P ε]

theorem principal :
    S.total (P.activated ε) + S.total P.gradients ≤
      4*10^12 * S.total (P.activated ε) + S.total (angular P.traceL) := by
  linarith only [h.gradient_budget,h.outgoing_budget,h.initial,spend_nonnegative S P ε,h.exposed,
    exposure_nonnegative S P ε]

end Sheet.Rows
namespace Sheet

theorem angular_recovery :
    ∃ C : ℝ, 0 < C ∧ ∀ S P Q n ε, Double S P Q n ε →
      S.pair (P.activated ε) (Q.activated ε) + S.pair P.gradients Q.gradients ≤
        C * S.pair (P.exposure ε) (Q.exposure ε) := by
  obtain ⟨A,hA,ha⟩ := incoming_gain
  obtain ⟨B,hB,hb⟩ := Face.Cut.outgoing
  have hpos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  refine ⟨4*10^12*(1+B)*A,by positivity,?_⟩
  intro S P Q n ε h
  have hn := h.north
  have hs := h.south
  have hg := by_cuts hn.traceL hs.traceL hn.outgoing hs.outgoing hn.spend hs.spend
    (fun u hu => hb P Q n u S.v ε (h.cut hu))
  have hp := ha S P Q n ε h
  have hd := mul_le_mul_of_nonneg_left hp (show 0 ≤ 4*10^12*(1+B) by positivity)
  unfold pair at hg hd ⊢
  linarith only [hg,hd,hn.principal,hs.principal,mul_le_mul_of_nonneg_left hn.forces hB,
    mul_le_mul_of_nonneg_left hs.forces hB]

end Sheet

end Vacuum.Cap.Comparison
