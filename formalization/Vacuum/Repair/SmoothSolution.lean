module

public import Vacuum.Repair.Interpolation

/-!
# An actual smooth York repair from compact smooth prepared data
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

namespace Problem

variable {m : ℕ} {α d a : ℝ} {P : Problem m α d a} {F : Family}

lemma decay (h : ∀ n, Weighted (m+2) α d a (P.rate (n+1)) (F n)) : GeometricDecay F := by
  refine ⟨2⁻¹, by norm_num, by norm_num, P.radius/2*a^(-d), fun n x => ?_⟩
  apply ((h n).unweighted P.core P.weight.le [] (by simp) x).trans
  simp only [List.length_nil, Nat.cast_zero, add_zero, rate]
  exact le_of_eq (by ring)

lemma bounded_jets (ha : 0 < a) (hd : 0 ≤ d) (h : ∀ w : Word, ∃ B, ∀ n,
    Weighted (m+2) α d a B (jet w (F n))) : BoundedJets F := by
  intro w
  obtain ⟨B,hB⟩ := h w
  refine ⟨B*a^(-d),fun n x => ?_⟩
  simpa only [jet_nil, List.length_nil, Nat.cast_zero, add_zero] using
    (hB n).unweighted ha hd [] (by simp) x

lemma RegularInput.smooth_changes (h : P.RegularInput) (n : ℕ) :
    Potential.Smooth (P.changes n) :=
  ⟨(h.smooth_iterate (n+1)).1.sub (h.smooth_iterate n).1,
    fun i => ((h.smooth_iterate (n+1)).2 i).sub ((h.smooth_iterate n).2 i)⟩

theorem RegularInput.smooth_solution (h : P.RegularInput) : Potential.Smooth P.solution := by
  constructor
  · have he := decay (P := P) (F := fun n => Potential.scalar (P.changes n))
      (fun n => (P.increments n).h)
    apply he.smooth_total (fun n => (h.smooth_changes n).1)
    apply bounded_jets (m := m) (α := α) P.core P.weight.le
    intro w
    obtain ⟨B,hB⟩ := h.increments w
    exact ⟨B,fun n => (hB n).h⟩
  intro i
  have he := decay (P := P) (F := fun n => Potential.vector (P.changes n) i)
    (fun n => (P.increments n).X i)
  apply he.smooth_total (fun n => (h.smooth_changes n).2 i)
  apply bounded_jets (m := m) (α := α) P.core P.weight.le
  intro w
  obtain ⟨B,hB⟩ := h.increments w
  exact ⟨B,fun n => (hB n).X i⟩

theorem RegularInput.smooth_repaired (h : P.RegularInput) : P.repaired.Smooth :=
  h.smooth_data h.smooth_solution

theorem RegularInput.repair (h : P.RegularInput) :
    P.repaired.Smooth ∧ Data.Small m α a P.E P.repaired ∧
    Data.Bound m α d a (4*P.R*a^d) (P.repaired-P.D) ∧
    ∀ x, P.χ x = 1 → P.D.SymmAt x → P.repaired.VacuumAt x := by
  rw [mul_assoc 4]
  exact ⟨h.smooth_repaired,P.repaired_small,P.corrected_size,fun _ => P.vacuumAt⟩

end Problem
end Vacuum.Repair
