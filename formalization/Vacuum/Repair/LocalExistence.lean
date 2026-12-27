module

public import Vacuum.Repair.Continuum

/-!
# Uniform two-sided local existence on any fixed cylinder from small smooth data
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι : Type*} [Fintype ι] {m : ℕ} {R r T ε : ℝ} {U : Field ι} {L : Law ι r}

def SmallSlice (m : ℕ) (R ε : ℝ) (U : Field ι) : Prop :=
  Slice R U ∧ ∀ i (w : Word), w.length ≤ m → ∀ x, |jet w (U i) x| ≤ ε

omit [Fintype ι] in
lemma SmallSlice.square_bound (hR : 0 < R) (hε : 0 ≤ ε) (h : SmallSlice m R ε U)
    (i : ι) (w : Word) (hw : w.length ≤ m) :
    square (jet w (U i)) ≤ square (gate R) * ε^2 := by
  have hg : Test (gate R) := ⟨gate_smooth R,gate_compact hR⟩
  have hh := hg.bounded.smul ε
  have h₁ : L2Bound (|ε| * Real.sqrt (square (gate R))) (jet w (U i)) := by
    apply hh.majorize ((h.1.test i).jets w)
    intro x
    by_cases hx : ‖x‖ ≤ R
    · simpa [gate_inside hR hx,abs_of_nonneg hε] using h.2 i w hw x
    rw [(h.1.outside i).jet w x (not_le.mp hx),abs_zero]
    exact abs_nonneg _
  simpa only [mul_pow,sq_abs,Real.sq_sqrt (square_nonneg _),mul_comm (ε^2)] using h₁.bound

theorem slice_cost (ι : Type*) [Fintype ι] (m : ℕ) (hR : 0 < R) :
    ∃ K > (0:ℝ), ∀ ε ≥ 0, ∀ U : Field ι, SmallSlice m R ε U → size m U ≤ K*ε := by
  let A := ∑ _w ∈ words m, ∑ _i : ι, square (gate R)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => square_nonneg _
  refine ⟨1 + Real.sqrt A,by positivity,fun e he F h => ?_⟩
  apply le_trans (b := Real.sqrt A * e) _ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) he)
  apply le_of_sq_le_sq _ (by positivity)
  rw [size_sq,mul_pow,Real.sq_sqrt hA]
  unfold A
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro w hw
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => h.square_bound hR he i w (mem_words.mp hw)

structure ClassicalSolution (L : Law ι r) (m : ℕ) (R T C : ℝ) (U : Field ι)
    (V : ℝ → Field ι) : Prop where
  initial : V 0 = U
  regular : ∀ i (z : Event), z ∈ slab T →
    ContDiffAt ℝ ∞ (fun y : Event => V y.1 i y.2) z
  range : ∀ t, |t| ≤ T → ∀ x, ‖atPoint (V t) x‖ ≤ r
  equation : ∀ t, |t| < T → ∀ i x, ‖x‖ ≤ R/2 →
    HasDerivAt (fun s => V s i x) (L.system (V t) i x) t
  bounds : ∀ t, |t| ≤ T → ∀ i (w : Word), w.length+2 ≤ m →
    ∀ x, |jet w (V t i) x| ≤ C

theorem local_existence (L : Law ι r) (hm : 7 ≤ m) (hR : 0 < R) (hT : 0 < T) :
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∀ ε ≥ 0, ε ≤ δ → ∀ U : Field ι,
      SmallSlice m R ε U → ∃ V, ClassicalSolution L m R T (C*ε) U V := by
  obtain ⟨K,hK,hk⟩ := slice_cost ι m hR
  let c := embedding R * L.factor m R 1 T
  have hc : 0 ≤ c := mul_nonneg (embedding_nonneg _) (L.factor_positive _ _ _ _).le
  refine ⟨L.smallness m R T / K,div_pos (L.smallness_pos ..) hK,
    1+c*K,by positivity,fun e he hδ F h => ?_⟩
  have h₁ := hk e he F h
  have h₂ : Launch L m R T F := ⟨hm,hR,hT,h.1,h₁.trans
    (by rw [mul_comm]; exact (le_div_iff₀ hK).mp hδ)⟩
  refine ⟨L.profile R T F,h₂.profile_initial,fun i => h₂.smooth i [],
    fun _ => h₂.profile_range,fun _ ht i _ => h₂.interior ht i,fun t ht i w hw x => ?_⟩
  apply (h₂.profile_bound ht i w hw x).trans
  rw [add_mul,one_mul,mul_assoc c]
  exact (mul_le_mul_of_nonneg_left h₁ hc).trans (le_add_of_nonneg_left he)


end Wave
end Vacuum.Repair
