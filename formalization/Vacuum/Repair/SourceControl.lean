module

public import Vacuum.Repair.TameJets

/-!
# The semilinear source vanishes at zero and hence has a homogeneous energy bound
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι : Type*} [Fintype ι] {p : ℕ} {R r M : ℝ}
    {f : State ι → ℝ} {U : Field ι}

lemma state_square (u : State ι) : ‖u‖^2 ≤ ∑ i, u i ^ 2 := by
  have hn : 0 ≤ ∑ i, u i^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [← Real.le_sqrt (norm_nonneg _) hn]
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs,Real.le_sqrt (abs_nonneg _) hn,sq_abs]
  exact Finset.single_le_sum (f := fun j => u j^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma word_zero_le (U : Field ι) (p : ℕ) : wordEnergy U [] ≤ energy p U :=
  Finset.single_le_sum (f := wordEnergy U) (fun _ _ => wordEnergy_nonneg _ _)
    (mem_words.mpr (by simp))

lemma Coeff.zero_test (h : Coeff r f) (h₀ : f 0 = 0) (hU : Slice R U)
    (hu : ∀ x, ‖atPoint U x‖ ≤ r) : Test (f ∘ atPoint U) := by
  refine ⟨h.comp hU hu, Newton.compact_of_exterior (R := R) (fun x hx => ?_)⟩
  have hi : atPoint U x = 0 := funext fun i => hU.outside i x hx
  rw [Function.comp_apply,hi,h₀]

lemma Coeff.zero_l2 (h : Coeff r f) (h₀ : f 0 = 0) :
    ∃ C ≥ (0:ℝ), ∀ (U : Field ι), Slice R U → (∀ x, ‖atPoint U x‖ ≤ r) →
      L2Bound (C*size p U) (f ∘ atPoint U) := by
  obtain ⟨C,hC,hb⟩ := h.lip
  refine ⟨C,hC,fun U hU hu => ?_⟩
  have ht := h.zero_test h₀ hU hu
  refine ⟨ht,mul_nonneg hC (size_nonneg _ _),?_⟩
  have hh : ‖(0:State ι)‖ ≤ r := by
    rw [norm_zero]
    exact (norm_nonneg _).trans (hu 0)
  have he (x : Space) : (f ∘ atPoint U) x ^ 2 ≤ C^2 * ∑ i, U i x^2 := by
    have hi := hb _ _ (hu x) hh
    rw [h₀,sub_zero,sub_zero] at hi
    apply (sq_le_sq.mpr (hi.trans (le_abs_self _))).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (state_square _) (sq_nonneg _)
  have hi : ∀ i ∈ (Finset.univ : Finset ι), Integrable (fun x => U i x^2) :=
    fun i _ => (hU.test i).sq
  have ha := integral_mono ht.sq
    ((integrable_finsetSum _ hi).const_mul (C^2)) he
  simp only [integral_const_mul,integral_finsetSum _ hi] at ha
  rw [mul_pow,size_sq]
  exact ha.trans (mul_le_mul_of_nonneg_left (word_zero_le U p) (sq_nonneg _))

namespace Batch

theorem eval_source (hp : 7 ≤ p) (h : Coeff r f) (h₀ : f 0 = 0) (w : Word)
    (hw : w.length ≤ p) :
    Controlled (Ω := Batch ι p R r M) energyScale (partJet w (eval f)) := by
  by_cases he : w = []
  · subst w
    obtain ⟨C,hC,hb⟩ := h.zero_l2 (R := R) (p := p) h₀
    exact ⟨C,hC,fun q => hb q.U q.slice q.range⟩
  exact eval_high hp h w hw (List.length_pos_of_ne_nil he)

end Batch

end Wave
end Vacuum.Repair
