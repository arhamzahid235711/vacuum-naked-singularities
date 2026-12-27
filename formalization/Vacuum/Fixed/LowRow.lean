module

public import Vacuum.Fixed.LowEstimate
public import Vacuum.Fixed.Perturbation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-row perturbation of the projected inverse

The metric error in the first curl only requires a height derivative
of the logarithmic conformal factor. The relabelling error needs
the displacement of the height, with no derivative of that change.
-/

@[expose] public section
noncomputable section
open Real Set
namespace Vacuum.Fixed.Zonal

/-- The two required recordings for a general argument of the
linear operator in the first row of Charts.Near. -/
structure LowRow (k : ℕ) (T : Charts) (g : Profile) (r : Relabel) (x : Coeff)
    (z : Twist) : Prop where
  regular : z.Regular
  input : Represents (k+2) (addMeanZero x) z.A
  transported : Represents k (T.back.symm (roundA x)) (z.A ∘ r.F)
  changed : Represents k (T.back.symm (T.A x)) (g.A z ∘ r.F)

variable {k n : ℕ} {T : Charts} {g : Profile} {r : Relabel} {x : Coeff}
    {z : Twist} {a b p t : ℝ}

namespace LowRow

theorem metric (n : ℕ) (h : LowRow k T g r x z) (hg : g.Regular)
    (hr : r.Regular) (ha : 0 ≤ a) (hz : ∀ t ∈ strip, |z.A t| ≤ a)
    (hd : ∀ t ∈ heights, |g.φ₁ t| ≤ b) :
    ‖project n (T.back.symm (T.A x - roundA x))‖ ≤ bandWeight k n * (2*b*a) := by
  rw [map_sub]
  apply low_estimate n ((hg.a_cont h.regular).comp hr.cont hr.maps)
    (h.regular.a_cont.comp hr.cont hr.maps) h.changed h.transported
  intro s hs
  have hb := (abs_nonneg _).trans (hd (r.F s) (hr.maps hs))
  rw [Function.comp_apply,Function.comp_apply,Profile.A,add_sub_cancel_left,
    mul_assoc (2*g.φ₁ _),abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hd _ (hr.maps hs)) (by norm_num))
    (h.regular.flux_le ha hz _ (hr.maps hs)) (abs_nonneg _) (by positivity)

theorem angle (n : ℕ) (h : LowRow k T g r x z) (hr : r.Regular)
    (ha : 0 ≤ a) (hz : ∀ t ∈ strip, |z.A₁ t| ≤ a)
    (hd : ∀ t ∈ heights, |r.F t - t| ≤ b) :
    ‖project n (T.back.symm (roundA x) - roundA x)‖ ≤ bandWeight k n * (a*b) := by
  apply low_estimate n (h.regular.a_cont.comp hr.cont hr.maps) h.regular.a_cont
    h.transported (roundA_represents h.input)
  intro s hs
  exact (segment_bound h.regular.a_cont h.regular.curl_slope hz hs (hr.maps hs)).trans
    (mul_le_mul_of_nonneg_left (hd s hs) ha)

end LowRow

/-- Chart estimates left after resolving both finite projections.
Here L bounds the C¹ height norm of the first round curl per unit
twist. The two remaining operator bounds are at order k. -/
structure HighRows (k n : ℕ) (T : Charts) (g : Profile) (r : Relabel)
    (p t L : ℝ) : Prop where
  scalar : g.Regular
  labels : r.Regular
  factor : 0 ≤ L
  metric : ∃ b, 0 ≤ b ∧ (∀ x ∈ heights, |g.φ₁ x| ≤ b) ∧ bandWeight k n * (2*b*L) ≤ p
  angles : ∃ b, 0 ≤ b ∧ (∀ x ∈ heights, |r.F x-x| ≤ b) ∧ bandWeight k n * (L*b) ≤ t
  metricB : ∀ h, ‖T.B h - roundB h‖ ≤ p * ‖h‖
  anglesL : ∀ l : Band (n+1), ‖T.back (extend l) - extend l‖ ≤ t * ‖l‖
  recording : ∀ h, ∃ z, LowRow k T g r h z ∧
    (∀ x ∈ strip, |z.A x| ≤ L*‖h‖) ∧ (∀ x ∈ strip, |z.A₁ x| ≤ L*‖h‖)

theorem HighRows.near {L : ℝ} (h : HighRows k n T g r p t L) : T.Near n p t := by
  obtain ⟨b,hb,hb₁,hb₂⟩ := h.metric
  obtain ⟨c,hc,hc₁,hc₂⟩ := h.angles
  have hw := bandWeight_pos k n
  have hL := h.factor
  refine ⟨le_trans (by positivity) hb₂,le_trans (by positivity) hc₂,h.metricB,?_,?_,h.anglesL⟩
  · intro x
    obtain ⟨_,hz,ha,_⟩ := h.recording x
    exact (hz.metric n h.scalar h.labels (by positivity) ha hb₁).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hb₂ (norm_nonneg x))
  intro x
  obtain ⟨_,hz,_,ha⟩ := h.recording x
  refine (hz.angle n h.labels (by positivity) ha hc₁).trans ?_
  rw [mul_right_comm L,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc₂ (norm_nonneg x)

end Vacuum.Fixed.Zonal
