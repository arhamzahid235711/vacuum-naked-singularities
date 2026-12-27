module

public import Vacuum.Fixed.HodgeInverse
public import Vacuum.Fixed.LowRow
import Mathlib.Tactic.Positivity

/-!
# Projected operator bounds from the physical angular coefficients

The estimate assumes the metric change in the high row and the
action on the finite auxiliary band. The low metric and relabelling
bounds then follow from the high-order scalar data, with constants
depending only on the fixed order and band length.
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal

def firstBudget := chartBound 0 + chartBound 1
def metricBudget (k n : ℕ) := bandWeight k n * (2*chartBound 1*firstBudget)
def relabelBudget (k n : ℕ) := bandWeight k n * firstBudget

theorem firstBudget_nonneg : 0 ≤ firstBudget :=
  add_nonneg (chartBound_nonneg _) (chartBound_nonneg _)

variable {k n : ℕ} {z : Twist} {x c : Coeff} {T : Charts}
    {g : Profile} {r : Relabel} {p t : ℝ}

theorem Target.curl_bounds (h : Target k x z) (hk : 3 ≤ k) :
    (∀ s ∈ strip, |z.A s| ≤ firstBudget * ‖x‖) ∧
    (∀ s ∈ strip, |z.A₁ s| ≤ firstBudget * ‖x‖) := by
  have h₀ := h.regular.a_cont
  have h₁ := (h.regular.even h.odd).1
  constructor
  · intro s hs
    have he := h.curl.uniform (by omega) h₀ h₁ s (Ioo_subset_Icc_self hs)
    rw [norm_addMeanZero] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (chartBound_nonneg 1)) (norm_nonneg _))
  intro s hs
  have he := h.curl.slope (by omega) h₀ h₁ h.regular.curl_slope s hs
  rw [norm_addMeanZero] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (chartBound_nonneg 0)) (norm_nonneg _))

theorem Profile.Regular.height_le (h : g.Regular) (he : g.Even)
    (hc : Represents (k+2) c g.φ) (hk : 3 ≤ k) :
    ∀ s ∈ heights, |g.φ₁ s| ≤ chartBound 1 * ‖c‖ := by
  have hw : EqOn g.φ₁ (series (k+2) 1 c) heights := by
    apply strip_dense h.one (series_cont (by omega) _)
    exact fun s hs => (h.d₀ _ hs).unique (hc.derivative (by omega) h.val he s hs)
  intro s hs
  rw [hw hs]
  exact series_bound (by omega) _ _ hs

/-- The geometric inputs. The metric logarithm uses its full
order k+2 array c. The label error only needs a sup bound here. -/
structure UpperRows (k n : ℕ) (T : Charts) (g : Profile) (r : Relabel)
    (p t : ℝ) : Prop where
  scalar : g.Regular
  even : g.Even
  labels : r.Regular
  metric : ∃ c, Represents (k+2) c g.φ ∧ metricBudget k n * ‖c‖ ≤ p
  angles : ∃ b, 0 ≤ b ∧ (∀ s ∈ heights, |r.F s-s| ≤ b) ∧ relabelBudget k n * b ≤ t
  metricB : ∀ x, ‖T.B x - roundB x‖ ≤ p * ‖x‖
  anglesL : ∀ l : Band (n+1), ‖T.back (extend l) - extend l‖ ≤ t * ‖l‖
  first : ∀ x, Represents k (T.back.symm (roundA x)) ((synthTwist k x).A ∘ r.F)
  changed : ∀ x, Represents k (T.back.symm (T.A x)) (g.A (synthTwist k x) ∘ r.F)

theorem UpperRows.high (h : UpperRows k n T g r p t) (hk : 7 ≤ k) :
    HighRows k n T g r p t firstBudget := by
  refine ⟨h.scalar,h.labels,firstBudget_nonneg,?_,?_,h.metricB,h.anglesL,?_⟩
  · obtain ⟨v,hv,hp⟩ := h.metric
    refine ⟨chartBound 1 * ‖v‖,mul_nonneg (chartBound_nonneg _) (norm_nonneg _),
      h.scalar.height_le h.even hv (by omega),?_⟩
    rw [← mul_assoc (2:ℝ),mul_right_comm _ ‖v‖,← mul_assoc]
    exact hp
  · obtain ⟨b,hb,hs,ht⟩ := h.angles
    exact ⟨b,hb,hs,by rw [← mul_assoc]; exact ht⟩
  intro x
  have hz := synth_target hk x
  exact ⟨_,⟨hz.regular,hz.curl,h.first x,h.changed x⟩,hz.curl_bounds (by omega)⟩

theorem UpperRows.near (h : UpperRows k n T g r p t) (hk : 7 ≤ k) :
    T.Near n p t := (h.high hk).near

end Vacuum.Fixed.Zonal
