module

public import Vacuum.Repair.Threshold

/-!
# Construction of a smooth vacuum solution on the filled ball
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

variable {m : ℕ} {a L ε d α : ℝ} {D E : Data}

structure WeightedRepair (m : ℕ) (α d a L C : ℝ) (D R : Data) : Prop where
  smooth : R.Smooth
  vacuum : ∀ x, ‖x‖ < L → R.VacuumAt x
  small : Data.Small m α a C R
  difference : Data.Bound m α d a (C*a^d) (R-Data.fill a L D)

def Prepared.problem (h : Prepared m α d a ε (Data.fill a L D) E)
    (hr : Raw m L ε D) (ha : 0 < a) (hL : a ≤ L)
    (hα : 0 < α) (hα' : α < 1) (hd : 0 < d) (hd' : d < 1)
    (hε : ε ≤ repairThreshold m α d) : Problem m α d a where
  D := E
  χ := gate L
  σ := inputCost m * ε
  δ := defectCost m d * ε
  M := cutCost m
  weight := hd
  weight_lt := hd'
  exponent := hα
  exponent_lt := hα'
  input := h.input hr ha hL hα hα' hd.le (input_small hr.size hε)
  cut := gate_weighted m ha hL hα hα'
  compact := gate_compact hr.outer
  defect := h.defect hr ha hL hα hα' hd.le (input_small hr.size hε)
  small := by rw [size_scaled]; exact repairCost_size hε
  contract := by rw [size_scaled]; exact repair_feedback hε

theorem Prepared.solves (h : Prepared m α d a ε (Data.fill a L D) E)
    (hr : Raw m L ε D) (ha : 0 < a) (hL : a ≤ L)
    (hα : 0 < α) (hα' : α < 1) (hd : 0 < d) (hd' : d < 1)
    (hε : ε ≤ repairThreshold m α d) :
    WeightedRepair m α d a L (repairCost m α d * ε) D
      (h.problem hr ha hL hα hα' hd hd' hε).repaired := by
  let P := h.problem hr ha hL hα hα' hd hd' hε
  have hp : P.RegularInput := ⟨h.regular,h.compact,gate_smooth _⟩
  obtain ⟨hs,hi,hδ,hv⟩ := hp.repair
  refine ⟨hs,fun x hx => hv x (gate_inside hr.outer hx.le) (h.symmetric x),?_,?_⟩
  · rw [← size_scaled]
    exact hi
  have hh := hδ.add h.error
  change Data.Bound _ _ _ _ _ ((P.repaired-E)+(E-Data.fill a L D)) at hh
  rw [Data.step,← add_mul] at hh
  exact hh.mono ha (mul_le_mul_of_nonneg_right
    (repair_difference m α d hr.size) (by positivity))

/-- No hypothesis on a filling, defect, Newton inverse or higher-order smallness. -/
theorem Raw.repair_weighted (h : Raw m L ε D) (ha : 0 < a) (hL : a ≤ L)
    (hα : 0 < α) (hα' : α < 1) (hd : 0 < d) (hd' : d < 1)
    (hε : ε ≤ repairThreshold m α d) :
    ∃ R : Data, WeightedRepair m α d a L (repairCost m α d * ε) D R := by
  obtain ⟨_,_,_,hh⟩ := h.prepare ha hL hα hα' hd.le
  exact ⟨_,hh.solves h ha hL hα hα' hd hd' hε⟩

end Vacuum.Repair
