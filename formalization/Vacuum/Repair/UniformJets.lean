module

public import Vacuum.Repair.IterationStage

/-!
# All derivative orders of the Picard iterates at a fixed filling radius
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

namespace Potential

@[simp] lemma prolong_zero (w : Word) : prolong w 0 = 0 := by
  funext x
  exact Prod.ext (congrFun (jet_zero w) x) (funext fun i => congrFun (jet_zero w) x)

lemma Smooth.prolong_sub {U V : Potential} (h : Smooth U) (k : Smooth V) (w : Word) :
    prolong w (U-V) = prolong w U - prolong w V := by
  funext x
  exact Prod.ext (congrFun (jet_sub_smooth h.1 k.1 w) x)
    (funext fun i => congrFun (jet_sub_smooth (h.2 i) (k.2 i) w) x)

end Potential

namespace Problem

variable {m r : ℕ} {α d a : ℝ} {P : Problem m α d a}

lemma RegularInput.step (h : P.RegularInput) (hp : P.Prior r) (hr : 0 < r) :
    ∃ B ≥ (1:ℝ), ∀ n, (P.stage r).budget n (8*B) := by
  have hh (w : Word) : ∃ B, w.length = r → ∀ n z, (P.stage r).budget n z →
      Potential.Bound (m+2) α d a (B+z/8) (Potential.prolong w (P.iterate (n+1))) := by
    by_cases he : w.length = r
    · obtain ⟨C,hC⟩ := h.progress hp w (he.symm ▸ hr) he
      exact ⟨C,fun _ => hC⟩
    exact ⟨0,fun hw => (he hw).elim⟩
  choose C hC using hh
  let B := wordMax r C
  have hb : 1 ≤ B := wordMax_one _ _
  have hb' : 0 ≤ B := by linarith
  refine ⟨B,hb,fun n => ?_⟩
  induction n with
  | zero =>
    refine ⟨by positivity,fun w _ => ?_⟩
    rw [iterate_zero,Potential.prolong_zero]
    exact (Potential.Bound.zero _ _ _ _).mono P.core (by positivity)
  | succ n ih =>
    refine ⟨by positivity,fun w hw => ?_⟩
    apply (hC w hw n _ ih).mono P.core
    have hw' : C w ≤ B := wordMax_ge C w hw.le
    linarith

theorem RegularInput.prior (h : P.RegularInput) (r : ℕ) : P.Prior r := by
  induction r with
  | zero => exact fun w hw => (Nat.not_lt_zero _ hw).elim
  | succ r ih =>
    intro w hw
    by_cases he : w.length = r
    · by_cases hr : 0 < r
      · obtain ⟨B,_,hB⟩ := h.step ih hr
        exact ⟨8*B/4,fun n => (hB n).2 w he⟩
      have hw' : w = [] := List.length_eq_zero_iff.mp (by omega)
      subst w
      exact ⟨P.radius, P.bounded⟩
    exact ih w (by omega)

theorem RegularInput.uniform (h : P.RegularInput) (w : Word) :
    ∃ B, ∀ n, Potential.Bound (m+2) α d a B (Potential.prolong w (P.iterate n)) :=
  h.prior (w.length+1) w (by omega)

theorem RegularInput.increments (h : P.RegularInput) (w : Word) :
    ∃ B, ∀ n, Potential.Bound (m+2) α d a B (Potential.prolong w (P.changes n)) := by
  obtain ⟨B,hB⟩ := h.uniform w
  refine ⟨B+B,fun n => ?_⟩
  rw [changes, (h.smooth_iterate (n+1)).prolong_sub (h.smooth_iterate n)]
  exact (hB _).sub (hB _)

end Problem
end Vacuum.Repair
