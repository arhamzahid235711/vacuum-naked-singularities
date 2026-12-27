module

public import Vacuum.Repair.MixedBounds

/-!
# Classical existence with uniform linear estimates for all spacetime derivatives
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι : Type*} [Fintype ι] {r T R C : ℝ} {L : Law ι r} {m : ℕ}
    {U : Field ι} {V : ℝ → Field ι}

lemma ClassicalSolution.level (h : ClassicalSolution L (m+2) R T C U V)
    (z : Event) (hz : z ∈ cyl T 0 (R/2)) : Level m C (liftColumn V) z :=
  fun i w hw => h.bounds z.1 hz.1.le i w (by omega) z.2

theorem smooth_launch (L : Law ι r) (hm : 5 ≤ m) (hR : 0 < R) (hT : 0 < T) :
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∀ e ≥ 0, e ≤ δ → ∀ U : Field ι,
      SmallSlice (m+2) R e U → ∃ V : ℝ → Field ι,
        V 0 = U ∧ Solves L T 0 (R/2) (liftColumn V) ∧
        ∀ z ∈ cyl T 0 (R/2), Level m r (liftColumn V) z ∧
          Level m (C*e) (liftColumn V) z ∧ Mixed m (C*e) (liftColumn V) z := by
  obtain ⟨δ,hδ,A,hA,ha⟩ := local_existence L (m:=m+2) (by omega) hR hT
  obtain ⟨B,hB,hb⟩ := mixed_size L m
  refine ⟨min δ (r/A),lt_min hδ (div_pos L.radius hA),A+B*A,by positivity,?_⟩
  intro e he he' F hF
  obtain ⟨Y,hY⟩ := ha e he (he'.trans (min_le_left ..)) F hF
  have h₀ : A * e ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ hA).mp (he'.trans (min_le_right ..))
  have hr := fun z hz => (hY.level z hz).mono le_rfl h₀
  refine ⟨Y,hY.initial,hY.solves,fun z hz => ⟨hr _ hz,?_,?_⟩⟩
  · exact (hY.level _ hz).mono le_rfl (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hB.le hA.le)) he)
  have hh := hb _ _ _ _ hY.solves hr z hz _ (mul_nonneg hA.le he) (hY.level z hz)
  intro i w hw
  rw [add_mul,mul_assoc B]
  exact (hh i w hw).trans (le_add_of_nonneg_left (mul_nonneg hA.le he))


end Wave
end Vacuum.Repair
