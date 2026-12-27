module

public import Vacuum.Repair.SmoothYork

/-!
# Smooth prepared inputs and the iterates at each finite step
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

variable {m : ℕ} {α d a : ℝ}

lemma tensor_common_bound {P Q : Index → Index → ℝ → Prop}
    (hp : ∀ i j, ∃ C, P i j C) (hq : ∀ i j, ∃ C, Q i j C)
    (hP : ∀ i j C D, C ≤ D → P i j C → P i j D)
    (hQ : ∀ i j C D, C ≤ D → Q i j C → Q i j D) :
    ∃ C ≥ (1:ℝ), (∀ i j, P i j C) ∧ ∀ i j, Q i j C := by
  choose A hA using hp
  choose B hB using hq
  let L (F : Index → Index → ℝ) := ∑ i, ∑ j, |F i j|
  have hl (F) : 0 ≤ L F := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
    (fun _ _ => abs_nonneg _))
  have hu (F : Index → Index → ℝ) (i j) : F i j ≤ L F := by
    apply (le_abs_self _).trans
    exact (Finset.single_le_sum (f := fun k => |F i k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun k => ∑ l, |F k l|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i))
  refine ⟨1+L A+L B,by linarith [hl A,hl B],fun i j => hP i j _ _ ?_ (hA i j),
    fun i j => hQ i j _ _ ?_ (hB i j)⟩
  · linarith [hu A i j,hl B]
  linarith [hu B i j,hl A]

lemma Data.Bound.pack {D : Data} (ha : 0 < a)
    (hg : ∀ i j, ∃ C, Weighted (m+2) α d a C (D.met i j))
    (hK : ∀ i j, ∃ C, Weighted (m+1) α (d+1) a C (D.curv i j)) :
    ∃ C ≥ (1:ℝ), Bound m α d a C D := by
  obtain ⟨C,hC,hg',hK'⟩ := tensor_common_bound hg hK
    (fun _ _ _ _ hl h => h.mono ha hl) (fun _ _ _ _ hl h => h.mono ha hl)
  exact ⟨C,hC,hg',hK'⟩

lemma Data.Smooth.prolong_bound {D : Data} (h : D.Smooth) (hc : D.Compact)
    (ha : 0 < a) (hd : 0 ≤ d) (hα : 0 < α) (hα' : α < 1) (m : ℕ) (w : Word) :
    ∃ C ≥ (1:ℝ), Data.Bound m α d a C (Data.prolong w D) :=
  Data.Bound.pack ha
    (fun i j => smooth_jets_weighted ha hα hα' hd (h.g i j) (hc.1 i j) _ w)
    (fun i j => smooth_jets_weighted ha hα hα' (by positivity) (h.K i j) (hc.2 i j) _ w)

namespace Problem

structure RegularInput (P : Problem m α d a) : Prop where
  data : P.D.Smooth
  compact : (P.D-Data.flat).Compact
  cut : ContDiff ℝ ∞ P.χ

variable {P : Problem m α d a} {U : Potential}

lemma RegularInput.base (h : P.RegularInput) : (P.D-Data.flat).Smooth :=
  h.data.sub Data.smooth_flat

lemma RegularInput.smooth_data (h : P.RegularInput) (hu : Potential.Smooth U) :
    (P.data U).Smooth := h.data.add hu.correction

lemma RegularInput.smooth_rhs (h : P.RegularInput) (hu : Potential.Smooth U) :
    Potential.Smooth (P.rhs U) :=
  ((h.data.linear.add (h.smooth_data hu).nonlinear).product h.cut).neg

lemma RegularInput.smooth_iterate (h : P.RegularInput) (n : ℕ) :
    Potential.Smooth (P.iterate n) := by
  induction n with
  | zero => exact Potential.smooth_zero
  | succ n ih => exact (h.smooth_rhs ih).newton_smooth (P.compact_rhs _)

lemma RegularInput.prolong_data (h : P.RegularInput) (hu : Potential.Smooth U) (w : Word) :
    Data.prolong w (P.data U-Data.flat) = Data.prolong w (P.D-Data.flat) +
      Potential.york (Potential.prolong w U) := by
  have he : P.data U-Data.flat = (P.D-Data.flat)+Potential.york U := by
    apply Data.ext <;> intro i j <;> simp only [Problem.data,Data.met_add,Data.met_sub,
      Data.curv_add,Data.curv_sub] <;> abel
  rw [he, h.base.prolong_add hu.correction, hu.prolong_york]

lemma RegularInput.prolong_estimate (h : P.RegularInput) (w : Word) :
    ∃ C ≥ (1:ℝ), ∀ n B, Potential.Bound (m+2) α d a B (Potential.prolong w (P.iterate n)) →
      Data.Bound m α d a (C+4*B) (Data.prolong w (P.data (P.iterate n)-Data.flat)) := by
  obtain ⟨C,hC,hB⟩ := h.base.prolong_bound h.compact P.core P.weight.le P.exponent
    P.exponent_lt m w
  refine ⟨C,hC,fun n B hb => ?_⟩
  rw [h.prolong_data (h.smooth_iterate n)]
  exact hB.add (hb.correction P.core)

end Problem
end Vacuum.Repair
