module

public import Vacuum.Repair.TwoSided

/-!
# Uniform comparison bounds with a shared nonnegative scale
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {Ω : Type*} {S : Set Ω} {e f g : Ω → ℝ}

def Dominated (S : Set Ω) (e f : Ω → ℝ) : Prop :=
  ∃ K ≥ (0:ℝ), ∀ q ∈ S, |f q| ≤ K*e q

abbrev Bounded (S : Set Ω) (f : Ω → ℝ) := Dominated S 1 f

namespace Dominated

lemma refl (h : ∀ q ∈ S, 0 ≤ e q) : Dominated S e e :=
  ⟨1,zero_le_one,fun q hq => by simp [abs_of_nonneg (h q hq)]⟩

lemma zero (S : Set Ω) (e : Ω → ℝ) : Dominated S e 0 :=
  ⟨0,le_rfl,fun _ _ => by simp⟩

lemma restrict (h : Dominated S e f) {S' : Set Ω} (hs : S' ⊆ S) : Dominated S' e f :=
  let ⟨K,hK,hk⟩ := h; ⟨K,hK,fun q hq => hk q (hs hq)⟩

lemma congr (h : Dominated S e f) (hg : ∀ q ∈ S, f q = g q) : Dominated S e g :=
  let ⟨K,hK,hk⟩ := h; ⟨K,hK,fun q hq => by rw [← hg q hq]; exact hk q hq⟩

lemma add (h : Dominated S e f) (k : Dominated S e g) : Dominated S e (f+g) := by
  obtain ⟨C,hC,hf⟩ := h
  obtain ⟨D,hD,hg⟩ := k
  refine ⟨C+D,add_nonneg hC hD,fun q hq => ?_⟩
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add (hf q hq) (hg q hq))

lemma neg (h : Dominated S e f) : Dominated S e (-f) := by
  obtain ⟨C,hC,hf⟩ := h
  exact ⟨C,hC,fun q hq => by rw [Pi.neg_apply,abs_neg]; exact hf q hq⟩

lemma sub (h : Dominated S e f) (k : Dominated S e g) : Dominated S e (f-g) :=
  sub_eq_add_neg f g ▸ h.add k.neg

lemma mul (h : Dominated S e f) (k : Bounded S g) : Dominated S e (f*g) := by
  obtain ⟨C,hC,hf⟩ := h
  obtain ⟨D,hD,hg⟩ := k
  refine ⟨D*C,mul_nonneg hD hC,fun q hq => ?_⟩
  rw [mul_assoc,Pi.mul_apply,abs_mul,mul_comm |f q|]
  have hb := hg q hq
  simp only [Pi.one_apply,mul_one] at hb
  exact mul_le_mul hb (hf q hq) (abs_nonneg _) hD

lemma mul_left (h : Dominated S e f) (k : Bounded S g) : Dominated S e (g*f) := by
  rw [mul_comm]; exact h.mul k

lemma trans (h : Dominated S e f) (k : Dominated S g e) : Dominated S g f := by
  obtain ⟨C,hC,hf⟩ := h
  obtain ⟨D,hD,hg⟩ := k
  refine ⟨C*D,mul_nonneg hC hD,fun q hq => ?_⟩
  rw [mul_assoc]
  exact (hf q hq).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hg q hq)) hC)

lemma sum {ι : Type*} [Fintype ι] (F : ι → Ω → ℝ) (h : ∀ i, Dominated S e (F i)) :
    Dominated S e (fun q => ∑ i, F i q) := by
  choose D hD hg using h
  refine ⟨∑ i, D i,Finset.sum_nonneg (fun i _ => hD i),fun q hq => ?_⟩
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => hg i q hq)

lemma uniform {ι : Type*} [Fintype ι] (F : ι → Ω → ℝ) (he : ∀ q ∈ S, 0 ≤ e q)
    (h : ∀ i, Dominated S e (F i)) :
    ∃ C ≥ (0:ℝ), ∀ i q, q ∈ S → |F i q| ≤ C*e q := by
  choose D hD hg using h
  refine ⟨∑ i, D i,Finset.sum_nonneg (fun i _ => hD i),fun i q hq => ?_⟩
  exact (hg i q hq).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := D) (fun i _ => hD i) (Finset.mem_univ i)) (he q hq))

end Dominated

lemma bounded_const (S : Set Ω) (c : ℝ) : Bounded S (fun _ => c) :=
  ⟨|c|,abs_nonneg _,fun _ _ => by simp⟩

lemma bounded_compact [TopologicalSpace Ω] (hc : IsCompact S) (h : ContinuousOn f S) :
    Bounded S f := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn h
  refine ⟨max C 0,le_max_right _ _,fun q hq => ?_⟩
  simp only [Pi.one_apply,mul_one]
  exact (hC q hq).trans (le_max_left _ _)


end Wave
end Vacuum.Repair
