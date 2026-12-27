module

public import Vacuum.Repair.Signal

/-!
# Finite propagation for smooth symmetric systems on local cylinders
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι : Type*} [Fintype ι] {M c T R t : ℝ} {p : Space}
    {A : Coefficients ι} {Y : Column ι} {z : Event}

structure LinearPatch (T : ℝ) (p : Space) (R c M : ℝ) (A : Coefficients ι) (Y : Column ι) :
    Prop where
  regular : ∀ i, Regular T p R (Y i)
  principal : ∀ k i j, Regular T p R (A k i j)
  symmetric : ∀ z ∈ cyl T p R, ∀ k i j, A k i j z = A k j i z
  speed : 0 ≤ c
  signal : ∀ z ∈ cyl T p R, Signal c (coefficientsAt A z)
  nonneg : 0 ≤ M
  varying : ∀ z ∈ cyl T p R, ∀ k i j, |sd k (A k i j) z| ≤ M
  lower : ∀ z ∈ cyl T p R, ∀ i, |remainder A Y i z| ≤ M * ‖evaluate Y z‖

def errorCost (ι : Type*) [Fintype ι] (M : ℝ) : ℝ :=
  Fintype.card ι * (2*M) + matrixCost ι M

namespace LinearPatch
variable (h : LinearPatch T p R c M A Y)
include h

lemma derivative_terms (hz : z ∈ cyl T p R) :
    |∑ k, Wave.varying A Y k z| ≤ matrixCost ι M * density Y z := by
  apply le_trans (b := matrixCost ι (M * density Y z))
  · apply triple_bound (fun k i j => sd k (A k i j) z * (Y i z * Y j z))
    intro k i j
    rw [abs_mul]
    exact mul_le_mul (h.varying _ hz k i j) (product_le_total (evaluate Y z) i j)
      (abs_nonneg _) h.nonneg
  simp only [matrixCost,mul_assoc,le_refl]

lemma lower_terms (hz : z ∈ cyl T p R) :
    |∑ i, 2 * Y i z * remainder A Y i z| ≤ Fintype.card ι * (2*M) * density Y z := by
  rw [mul_assoc (Fintype.card ι : ℝ)]
  apply full_sum_bound
  intro i
  have hm := h.nonneg
  rw [abs_mul,abs_mul,abs_of_pos zero_lt_two]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (state_component (evaluate Y z) i) zero_le_two)
    (h.lower z hz i) (abs_nonneg _) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (state_le_total (evaluate Y z))
    (mul_nonneg zero_le_two hm))
  exact le_of_eq (by ring)

lemma divergence (hz : z ∈ cyl T p R) :
    td (density Y) z ≤ (∑ k, sd k (transport A Y k) z) + errorCost ι M * density Y z := by
  have hh := balance (fun i => h.regular i z hz) (fun k i j => h.principal k i j z hz)
    (h.symmetric _ hz)
  have hd := (le_abs_self _).trans (h.lower_terms hz)
  have hv := (abs_le.mp (h.derivative_terms hz)).1
  unfold errorCost
  linarith

theorem current : Current T p R c (errorCost ι M) (density Y) (transport A Y) :=
  ⟨fun z hz => density_smooth (fun i => h.regular i z hz),fun k z hz =>
    transport_smooth (fun i => h.regular i z hz) (fun k i j => h.principal k i j z hz) k,
    fun _ _ => total_nonneg _, h.speed,
    fun z hz y => (le_abs_self _).trans (h.signal z hz y (evaluate Y z)),
    fun _ hz => h.divergence hz⟩

theorem forward (ht₀ : 0 ≤ t) (ht : t < T) {x : Space} (hx : ‖x-p‖ + c*t < R)
    (he : ∀ y, ‖y-p‖ < R → ∀ i, Y i (0,y) = 0) :
    ∀ i, Y i (t,x) = 0 := by
  apply total_eq_zero (u := evaluate Y (t,x))
  apply h.current.domain ht₀ ht hx
  intro y hy
  simp [density,total,evaluate,he y hy]

end LinearPatch


end Wave
end Vacuum.Repair
