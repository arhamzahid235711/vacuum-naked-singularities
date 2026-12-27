module

public import Vacuum.Repair.CompactEstimates

/-!
# Conversion of compactly supported regular data to weighted inputs
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

variable {m : ℕ} {α a b K R : ℝ} {f : Scalar}

theorem compact_weighted (ha : 0 < a) (hα : 0 < α) (hα' : α < 1) (hb : 0 ≤ b)
    (hR : 1 ≤ R) (hk : 0 ≤ K) (hf : ContDiff ℝ m f)
    (hs : ∀ x, R < radius a x → f x = 0)
    (hv : ∀ w : Word, w.length ≤ m → ∀ x, |jet w f x| ≤ K)
    (hh : ∀ w : Word, w.length ≤ m → ∀ x y,
      |jet w f x - jet w f y| ≤ K * ‖x-y‖^α) :
    Weighted m α b a (K*compactCost m b R) f := by
  have hR' : 0 < R := by linarith
  have hC := compactCost_pos m b hR'
  refine ⟨by positivity,hf,?_,?_⟩
  · intro w hw x
    have hr := radius_pos ha x
    by_cases hx : R < radius a x
    · rw [Weighted.jet_exterior hs w x hx, abs_zero]
      positivity
    apply (hv w hw x).trans
    have hw' : (w.length:ℝ) ≤ m := by exact_mod_cast hw
    rw [mul_assoc]
    exact le_mul_of_one_le_right hk (compactCost_bound ha hR (by linarith)
      (by positivity) (by linarith))
  intro w hw x y hxy
  have hr := radius_pos ha x
  by_cases hx : 2*R < radius a x
  · have hy : R < radius a y := by linarith [radius_triangle a x y]
    rw [Weighted.jet_exterior hs w x (by linarith), Weighted.jet_exterior hs w y hy, sub_zero,
      abs_zero]
    positivity
  apply (hh w hw x y).trans
  have hw' : (w.length:ℝ) ≤ m := by exact_mod_cast hw
  rw [mul_right_comm K _ (‖x-y‖^α), mul_assoc (K * ‖x-y‖^α)]
  exact le_mul_of_one_le_right (by positivity) (compactCost_bound ha hR (by linarith)
    (by positivity) (by linarith))

theorem regular_weighted (ha : 0 < a) (hα : 0 < α) (hα' : α < 1) (hb : 0 ≤ b)
    (hf : ContDiff ℝ (m+1:ℕ) f) (hc : HasCompactSupport f) :
    ∃ K : ℝ, Weighted m α b a K f := by
  obtain ⟨R,hR,hs⟩ := compact_radius hc
  have hp := jetPeak_pos f (m+1)
  refine ⟨_,compact_weighted ha hα hα' hb (by linarith : 1 ≤ a+R)
    (show 0 ≤ 3*jetPeak f (m+1) by positivity)
    (hf.of_le (by exact_mod_cast Nat.le_succ m)) ?_ ?_ (jet_holder hα hα' hf hc)⟩
  · intro x hx
    exact hs x (by unfold radius at hx; linarith)
  intro w hw x
  exact (jetPeak_bound hf hc w (by omega) x).trans (by linarith)

theorem smooth_weighted (ha : 0 < a) (hα : 0 < α) (hα' : α < 1) (hb : 0 ≤ b)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (m : ℕ) :
    ∃ K : ℝ, Weighted m α b a K f :=
  regular_weighted ha hα hα' hb (contDiff_infty.mp hf _) hc

theorem smooth_jets_weighted (ha : 0 < a) (hα : 0 < α) (hα' : α < 1) (hb : 0 ≤ b)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (m : ℕ) (w : Word) :
    ∃ K : ℝ, Weighted m α b a K (jet w f) :=
  smooth_weighted ha hα hα' hb (jet_smooth hf w) (jet_compact hc w) m

end Vacuum.Repair
