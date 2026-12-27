module

public import Vacuum.Repair.TopCut

/-!
# Propagation of uniform higher derivative bounds through the nonlinear polynomial
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

namespace Problem

variable {m r : ℕ} {α d a : ℝ} (P : Problem m α d a)

/-- The bound on all strictly lower orders at the fixed filling radius a. -/
def Prior (r : ℕ) : Prop := ∀ w : Word, w.length < r → ∃ B, ∀ n,
  Potential.Bound (m+2) α d a B (Potential.prolong w (P.iterate n))

def stage (r : ℕ) : Stage m d where
  α := α
  a := a
  r := r
  E := P.E
  incoming n := 4 * P.rate (n+1)
  budget n z := 0 ≤ z ∧ ∀ w : Word, w.length = r →
    Potential.Bound (m+2) α d a (z/4) (Potential.prolong w (P.iterate n))
  core := P.core
  weight := P.weight.le
  size := P.E_nonneg
  small := P.E_one
  nonneg n := mul_nonneg (by norm_num) (P.rate_nonneg _)
  valid _ _ hz := hz.1

lemma stage_delta (r n : ℕ) :
    Data.Bound m α d a ((P.stage r).incoming n)
      (P.data (P.iterate (n+1)) - P.data (P.iterate n)) :=
  (P.bounded _).data_diff (P.bounded _) (P.increments n)

variable {P}

lemma RegularInput.stage_lower (h : P.RegularInput) (hp : P.Prior r)
    (w : Word) (hw : w.length < r) :
    ∃ C, ∀ n, Data.Bound m α d a C
      (Data.prolong w (P.data (P.iterate n)-Data.flat)) := by
  obtain ⟨A,_,hA⟩ := h.prolong_estimate w
  obtain ⟨B,hB⟩ := hp w hw
  exact ⟨A+4*B, fun n => hA n _ (hB n)⟩

lemma RegularInput.stage_top (h : P.RegularInput) (w : Word) (hw : w.length = r) :
    ∃ C, ∀ n z, (P.stage r).budget n z → Data.Bound m α d a (C+z)
      (Data.prolong w (P.data (P.iterate n)-Data.flat)) := by
  obtain ⟨A,_,hA⟩ := h.prolong_estimate w
  refine ⟨A, fun n z hz => ?_⟩
  have hh := hA n _ (hz.2 w hw)
  rwa [show (4:ℝ)*(z/4) = z by ring] at hh

lemma RegularInput.components (h : P.RegularInput) (hp : P.Prior r) :
    Components (P.stage r) (fun n => P.data (P.iterate n)) := by
  constructor
  · intro i j
    refine ⟨fun n => (P.bounded n).data_small.small.g i j,?_,fun _ n =>
      ((h.smooth_data (h.smooth_iterate n)).sub Data.smooth_flat).g i j,?_,?_⟩
    · intro n
      rw [add_zero, Data.met_sub,Data.met_sub, sub_sub_sub_cancel_right]
      exact (P.stage_delta r n).g i j
    · intro w _ hw
      obtain ⟨C,hC⟩ := h.stage_lower hp w hw
      rw [add_zero]
      exact ⟨C,fun n => (hC n).g i j⟩
    intro w _ hw
    obtain ⟨C,hC⟩ := h.stage_top (r := r) w hw
    rw [add_zero]
    exact ⟨C,fun n z hz => (hC n z hz).g i j⟩
  intro i j
  refine ⟨?_,fun n => (P.stage_delta r n).K i j,
    fun _ n => (h.smooth_data (h.smooth_iterate n)).K i j,?_,?_⟩
  · intro n
    simpa [stage] using (P.bounded n).data_small.small.K i j
  · intro w _ hw
    obtain ⟨C,hC⟩ := h.stage_lower hp w hw
    refine ⟨C,fun n => ?_⟩
    have hi := (hC n).K i j
    change Weighted _ _ _ _ _ (jet w ((P.data (P.iterate n)-Data.flat).curv i j)) at hi
    rw [Data.curv_sub, Data.curv_flat, sub_zero] at hi
    exact hi
  intro w _ hw
  obtain ⟨C,hC⟩ := h.stage_top (r := r) w hw
  refine ⟨C,fun n z hz => ?_⟩
  have hi := (hC n z hz).K i j
  change Weighted _ _ _ _ _ (jet w ((P.data (P.iterate n)-Data.flat).curv i j)) at hi
  rw [Data.curv_sub, Data.curv_flat, sub_zero] at hi
  exact hi

lemma RegularInput.rhs_top (h : P.RegularInput) (hp : P.Prior r)
    (w : Word) (hw : 0 < w.length) (he : w.length = r) :
    ∃ B ≥ (1:ℝ), ∀ n z, (P.stage r).budget n z →
      Potential.Bound m α (d+2) a (B+productCost m 0*P.M*(nonlinearCost m d*P.E)*z)
        (Potential.prolong w (P.rhs (P.iterate n))) :=
  (h.components hp).sample.nonlinear.affine_top P.exponent P.exponent_lt (by norm_num)
    P.compact h.cut P.cut w hw he h.data.linear

theorem RegularInput.progress (h : P.RegularInput) (hp : P.Prior r)
    (w : Word) (hw : 0 < w.length) (he : w.length = r) :
    ∃ B, ∀ n z, (P.stage r).budget n z →
      Potential.Bound (m+2) α d a (B+z/8) (Potential.prolong w (P.iterate (n+1))) := by
  obtain ⟨A,_,hA⟩ := h.rhs_top hp w hw he
  refine ⟨Newton.cost m d α*A,fun n z hz => ?_⟩
  apply ((h.smooth_rhs (h.smooth_iterate n)).newton_bound (P.compact_rhs _) P.core
    P.weight P.weight_lt P.exponent P.exponent_lt (hA n z hz)).mono P.core
  calc
    _ = Newton.cost m d α*A + feedback m α d P.M P.E * (z/4) := by unfold feedback; ring
    _ ≤ Newton.cost m d α*A + (1/2) * (z/4) :=
      add_le_add_right (mul_le_mul_of_nonneg_right P.contract
        (div_nonneg hz.1 (by norm_num))) _
    _ = _ := by ring

end Problem
end Vacuum.Repair
