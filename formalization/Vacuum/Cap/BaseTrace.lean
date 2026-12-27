module

public import Vacuum.Cap.CommonTrace

/-! Quantitative control of the one-sided moving flux by the
matching corrected U1 data. The only other field needed is W₁
with its ordinary weighted estimate. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison.Face

open Geometry Spin Shell Spherical Calc Round Filter Set MeasureTheory Complex
open scoped Topology

variable {P : Face} {n : ℕ} {x : Vec} {ε s : ℝ}

def observed (P : Face) (i : Fin 3) (x : Vec) :=
  normSq (closedValue (P.observable (.curvature i)) x)

def edgeError (P : Face) (ε : ℝ) (x : Vec) :=
  4*ε^2*(x 0/x 1) + P.observed 0 x + P.observed 1 x + P.observed 2 x

theorem Common.edge_cont (h : P.Common) (ε : ℝ) :
    ContinuousOn (P.edgeError ε) working := by
  have hv : ContinuousOn (fun y : Vec => y 0 / y 1) working :=
    (continuous_apply 0).continuousOn.div (continuous_apply 1).continuousOn
      (fun _ hy => (zero_lt_one.trans_le (RatioBand.strip_iff.mp hy).1.1).ne')
  have ht (i : Fin 3) : ContinuousOn (P.observed i) working :=
    continuous_normSq.comp_continuousOn (h.value (.curvature i))
  exact (((continuousOn_const.mul hv).add (ht 0)).add (ht 1)).add (ht 2)

theorem edge_zero (P : Face) (ε : ℝ) (hx : x 0 = 0) : P.edgeError ε x = 0 := by
  simp [edgeError,observed,closedValue,hx]

theorem observed_eq (P : Face) (hx : x 0 ≠ 0) :
    P.incomingFlux x = power (x 0/x 1) * normSq (P.wave 1 x) +
      P.observed 0 x + P.observed 1 x + P.observed 2 x := by
  have he (i : Fin 3) : P.observed i x = normSq (P.second i.succ x) := by
    rw [observed,closedValue,ite_eq_right hx]
    apply congrArg normSq
    unfold observable second U1.value Calc.second right
    simp only [Pi.sub_apply]
    by_cases ht : i.succ = 1
    · rw [ite_eq_left ht,ite_eq_left ht,ite_eq_left ht]
      ring
    simp [ht]
  rw [he,he,he]
  simp [incomingFlux,incomingPower,delta,diffCorrection,wave,second,right]

theorem Sample.low_incoming (h : P.Sample n x ε) (hs : 0 < x 0/x 1)
    (hm : weightedLow n (W P.M P.E) x ≤ ε^2)
    (hn : weightedLow n (W P.N P.F) x ≤ ε^2) :
    P.incomingFlux x ≤ P.edgeError ε x := by
  have ht (Y : Vec → Pack) (hh : weightedLow n Y x ≤ ε^2) :
      normSq (Y x 1) ≤ ε^2 * weak (x 0/x 1) := by
    have he : sumSq n (fun y => Y y 1) x ≤ lighter n Y x :=
      Finset.single_le_sum (f := fun i : Slot => sumSq n (fun y => Y y i.succ) x)
        (fun _ _ => sumSq_nonneg ..) (Finset.mem_univ 0)
    have hw := mul_le_mul_of_nonneg_right hh (mag_nonneg (-(1/3)) x)
    rw [weightedLow,mul_comm (mag (1/3) x),mul_assoc,← mag_add h.region,add_neg_cancel,
      mag_zero,mul_one] at hw
    exact (sumSq_ge (I:=[]) (n:=n) (by simp) (fun y => Y y 1) x).trans (he.trans hw)
  have hu : normSq (P.wave 1 x) ≤ 4*ε^2*weak (x 0/x 1) := by
    apply (norm_sub (W P.M P.E x 1) (W P.N P.F x 1)).trans
    linarith only [ht _ hm,ht _ hn]
  have he : power (x 0/x 1)*weak (x 0/x 1) = x 0/x 1 := by
    unfold power weak
    rw [← Real.rpow_add (abs_pos.mpr hs.ne'),show (4/3:ℝ)+-(1/3:ℝ)=1 by norm_num,
      Real.rpow_one,abs_of_pos hs]
  have hh := mul_le_mul_of_nonneg_left hu (Band.pow_nonneg (x 0/x 1))
  rw [mul_left_comm,he] at hh
  rw [P.observed_eq h.region.off,edgeError]
  linarith only [hh]

theorem nearby (hx : x ∈ working) : ∃ y ∈ working, y 0 = 0 ∧ dist x y ≤ 2*(x 0/x 1) := by
  obtain ⟨hv,hs,ha⟩ := RatioBand.strip_iff.mp hx
  let y : Vec := ![0,x 1,x 2,x 3]
  refine ⟨y,RatioBand.strip_iff.mpr ⟨hv,by
      change (0:ℝ) / x 1 ∈ _
      rw [zero_div]
      exact ⟨le_rfl,by norm_num⟩,ha⟩,rfl,?_⟩
  have hh : 0 ≤ 2*(x 0/x 1) := mul_nonneg (by norm_num) hs.1
  have hu := mul_le_mul_of_nonneg_right hv.2 hs.1
  rw [mul_div_cancel₀ _ (zero_lt_one.trans_le hv.1).ne'] at hu
  rw [dist_pi_le_iff hh]
  intro i
  fin_cases i <;> simp [y,hh]
  exact (abs_of_nonneg (by nlinarith only [hs.1,
    (le_div_iff₀ (zero_lt_one.trans_le hv.1)).mp hs.1])).le.trans hu

theorem Common.small_edge (h : P.Common) (ε : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ working, x 0/x 1 = s → P.edgeError ε x ≤ r := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (working_compact.uniformContinuousOn_of_continuous (h.edge_cont ε)) r hr
  filter_upwards [Ioc_mem_nhdsGT (show 0 < δ/4 by positivity)] with s hs
  intro x hx ht
  obtain ⟨y,hy,he,hg⟩ := nearby hx
  have hu := hd x hx y hy (by linarith only [ht,hg,hs.2,hδ])
  rw [P.edge_zero ε he,Real.dist_eq,sub_zero] at hu
  exact (le_abs_self _).trans hu.le

structure Positive (P : Face) (n : ℕ) (ε : ℝ) : Prop where
  small : ε ≤ 1/32768
  sample : ∀ x ∈ working, x 0 ≠ 0 → P.Sample n x ε
  left : ∀ x ∈ working, x 0 ≠ 0 → weightedLow n (W P.M P.E) x ≤ ε^2
  right : ∀ x ∈ working, x 0 ≠ 0 → weightedLow n (W P.N P.F) x ≤ ε^2
  common : P.Common
  first : IntegrableOn (curvatureSum n (W P.M P.E)) working
  second : IntegrableOn (curvatureSum n (W P.N P.F)) working
  mixed : ∃ F, MixedLow F (ε^2) ∧
    ∀ᵐ x ∂volume.restrict working, P.major x ≤ F (x 1) (x 0)

theorem Positive.whole (h : P.Positive n ε) : P.Whole n ε := by
  refine ⟨h.sample,Eventually.of_forall fun v hv => Eventually.of_forall fun z hz => ?_,
    h.first,h.second,h.mixed⟩
  apply h.common.initial (n:=n) (ε:=ε)
  intro t ht
  obtain ⟨hw,hu⟩ := work_sample (v:=v) (hv:=hv) (u:=t) ht hz
  exact h.sample _ hw hu

theorem Positive.control (h : P.Positive n ε) {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1/5) :
    P.Control a b n ε := by
  have ho : ∀ y ∈ RatioBand.strip a b, y 0 ≠ 0 := by
    intro y hy he
    have ht := ha.trans_le (RatioBand.strip_iff.mp hy).2.1.1
    simp [he] at ht
  exact ⟨h.small,RatioBand.subset (by linarith only [ha]) (by linarith only [hb]),
    fun y hy => h.sample y (working_subset ha.le hb hy) (ho y hy),
    fun y hy => h.right y (working_subset ha.le hb hy) (ho y hy)⟩

theorem Positive.small_flux (h : P.Positive n ε) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ RatioBand.strip s (1/5),
      x 0 / x 1 = s → ∀ C A, P.angularFlux C A s x ≤ r := by
  filter_upwards [h.common.small_edge ε (show 0 < r/(256*48) by positivity),
    self_mem_nhdsWithin] with s hs ht
  have ha : 0 < s := ht
  intro x hx he C A
  have hw := working_subset ha.le (by norm_num : (1:ℝ)/5 ≤ 1/5) hx
  have hc := h.control ha (show (1:ℝ)/5 ≤ 1/5 from le_rfl)
  have hg := hc.samples x hx
  have hh := hs x hw he
  have hv := hg.low_incoming (he.symm ▸ ha) (h.left x hw hg.region.off)
    (h.right x hw hg.region.off)
  have hf := bottom_flux (P:=P) hg.left (by linarith only [h.small]) ha he C A
  unfold angularFlux
  have hu := mul_le_mul_of_nonneg_left hf (P.M.volume_pos (hc.domain hx)).le
  have hd := mul_le_mul_of_nonneg_right (hc.bounds hx).2 (P.incomingFlux_nonneg x)
  linarith only [hu,hd,hv,hh]

end Vacuum.Cap.Comparison.Face
