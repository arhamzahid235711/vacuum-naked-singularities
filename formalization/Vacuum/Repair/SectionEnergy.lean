module

public import Vacuum.Repair.UniformRate

/-!
# Recovering local section norms from the weighted characteristic energy
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι : Type*} [Fintype ι] {c T R t a b τ e : ℝ} {p : Space} {Y : Column ι}

def sectionSquare (p : Space) (b : ℝ) (f : Scalar) :=
  ∫ x in closedBall p b, f x * f x

def initialVolume (ι : Type*) [Fintype ι] (a : ℝ) :=
  volume.real (closedBall (0:Space) a) * Fintype.card ι

def innerWeight (a b c τ : ℝ) := expNegInvGlue ((a-c*τ)^2-b^2)

lemma innerWeight_pos (hb : 0 ≤ b) (ha : b+c*τ < a) : 0 < innerWeight a b c τ :=
  expNegInvGlue.pos_of_pos (sub_pos.mpr (pow_lt_pow_left₀ (by linarith : b < a-c*τ)
    hb (by decide)))

lemma initialVolume_nonneg (ι : Type*) [Fintype ι] (a : ℝ) : 0 ≤ initialVolume ι a :=
  mul_nonneg measureReal_nonneg (Nat.cast_nonneg _)

lemma mask_le_one (p : Space) (a c : ℝ) (z : Event) : mask p a c z ≤ 1 := by
  unfold mask expNegInvGlue
  split
  · exact zero_le_one
  next h => exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (not_le.mp h).le))

lemma energy_initial (h : ∀ i, Regular T p R (Y i)) (hT : 0 < T)
    (ha : a < R) (he : ∀ x, ‖x-p‖ < R → ∀ i, |Y i (0,x)| ≤ e) (c : ℝ) :
    energyIn p a (mask p a c * density Y) 0 ≤ initialVolume ι a * e^2 := by
  have hd : Regular T p R (density Y) :=
    fun z hz => density_smooth (fun i => h i z hz)
  have hi := (hd.masked a c).int (t:=0) (by simpa) ha
  have hs : IntegrableOn (fun _ => (Fintype.card ι:ℝ) * e^2) (closedBall p a) :=
    continuousOn_const.integrableOn_compact (isCompact_closedBall ..)
  apply (setIntegral_mono_on hi hs measurableSet_closedBall ?_).trans
  · rw [setIntegral_const,smul_eq_mul,initialVolume,measureReal_def,measureReal_def,
      Measure.addHaar_closedBall_center]
    exact le_of_eq (mul_assoc ..).symm
  intro x hx
  rw [mem_closedBall,dist_eq_norm] at hx
  apply (mul_le_of_le_one_left (total_nonneg _) (mask_le_one ..)).trans
  have hh : ∑ i, Y i (0,x) * Y i (0,x) ≤ ∑ _ : ι, e^2 :=
    Finset.sum_le_sum fun i _ => by
      rw [← sq]
      exact sq_le_sq.mpr ((he x (hx.trans_lt ha) i).trans (le_abs_self _))
  simpa [density,total,evaluate] using hh

lemma innerWeight_le (hb : 0 ≤ b) (ha : b+c*τ < a) (hc : 0 ≤ c)
    (ht : t ≤ τ) {x : Space} (hx : x ∈ closedBall p b) :
    innerWeight a b c τ ≤ mask p a c (t,x) := by
  rw [mem_closedBall,dist_eq_norm] at hx
  have h : 0 ≤ a-c*τ := by linarith
  apply expNegInvGlue.monotone
  exact sub_le_sub (pow_le_pow_left₀ h
    (sub_le_sub_left (mul_le_mul_of_nonneg_left ht hc) a) _)
      (pow_le_pow_left₀ (norm_nonneg _) hx _)


end Wave
end Vacuum.Repair
