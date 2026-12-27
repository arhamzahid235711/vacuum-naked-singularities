module

public import Vacuum.Repair.TaylorSpace

/-!
# The common limit has every expected Cartesian derivative
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

open Direction

variable {T t : ℝ} {F : Fields (Tick T)}

namespace Steady

theorem space_taylor (h : Steady F) (w : Word) :
    ∃ A ≥ (0:ℝ), ∀ t, |t| ≤ T → ∀ x y,
      |extract (partJet w F) t x - extract (partJet w F) t y -
        spatialLinear (fun i => extract (partJet (i::w) F) t y) (x-y)| ≤ A*‖x-y‖^2 := by
  obtain ⟨A,hA,ha⟩ := h.taylor w
  refine ⟨A,hA,fun t ht x y => ?_⟩
  have hv := ((h w).extract_tends ht x).sub ((h w).extract_tends ht y)
  have hs : Tendsto (fun n => spatialLinear
      (fun i => partJet (i::w) F ((ofTime t).locate n ht) y) (x-y)) (refining : Filter ℕ)
      (𝓝 (spatialLinear (fun i => extract (partJet (i::w) F) t y) (x-y))) := by
    simp only [spatialLinear_apply]
    exact tendsto_finsetSum _ (fun i _ => ((h (i::w)).extract_tends ht y).mul_const _)
  exact le_of_tendsto' (hv.sub hs).abs (fun n => ha _ x y)

theorem space_derivative (h : Steady F) (ht : |t| ≤ T) (w : Word) (x : Space) :
    HasFDerivAt (extract (partJet w F) t)
      (spatialLinear (fun i => extract (partJet (i::w) F) t x)) x := by
  obtain ⟨A,_,ha⟩ := h.space_taylor w
  exact quadratic_derivative (A := A) (.of_forall fun y => ha t ht y x)

theorem space_diff (h : Steady F) (ht : |t| ≤ T) (w : Word) (i : Index) :
    diff i (extract (partJet w F) t) = extract (partJet (i::w) F) t := by
  funext x
  rw [diff,(h.space_derivative ht w x).fderiv,spatialLinear_axis]

theorem extract_jet (h : Steady F) (ht : |t| ≤ T) (w : Word) :
    jet w (extract F t) = extract (partJet w F) t := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [jet_cons,ih,h.space_diff ht]

theorem extract_smooth (h : Steady F) (ht : |t| ≤ T) :
    ContDiff ℝ ∞ (extract F t) := by
  have hd (w : Word) : Differentiable ℝ (jet w (extract F t)) := by
    rw [h.extract_jet ht]
    exact fun x => (h.space_derivative ht w x).differentiableAt
  exact contDiff_infty.mpr (fun _ => contDiff_of_jets (fun w _ => (hd w).continuous)
    (fun w _ => hd w))

lemma jet_tends (h : Steady F) (ht : |t| ≤ T) (w : Word) (x : Space) :
    Tendsto (fun n => jet w (F ((ofTime t).locate n ht)) x) (refining : Filter ℕ)
      (𝓝 (jet w (extract F t) x)) := by
  rw [h.extract_jet ht w]
  exact (h w).extract_tends ht x

lemma extract_lip (h : Steady F) (w : Word) :
    ∃ A ≥ (0:ℝ), ∀ t, |t| ≤ T → ∀ x y,
      |extract (partJet w F) t x-extract (partJet w F) t y| ≤ A*‖x-y‖ := by
  obtain ⟨C,hC,hb⟩ := h.space_lip w
  refine ⟨C,hC,fun t ht x y => ?_⟩
  exact le_of_tendsto'
    (((h w).extract_tends ht x).sub ((h w).extract_tends ht y)).abs (fun n => hb _ x y)

end Steady

end Wave
end Vacuum.Repair
