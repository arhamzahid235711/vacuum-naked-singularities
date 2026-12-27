module

public import Vacuum.Geometry.DoubledCurrent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Closed energy inequality on the exterior half-annulus. The
factor 1+q on the later clock is strict for every positive admissible
q. Curvature at the front and in the bulk are both paid. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell

theorem single_payment (hn : 6 ≤ n) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ {a b B η h l}, SignedStep n a b B η h l →
      B ≤ δ → ∀ {C : Cutoff} {q : ℝ}, gain C q →
        c * h.normal n ≤ weightedSlope n C h.M h.E q 0 := by
  obtain ⟨δ,A,hδ,hA,ha⟩ := normal_payment hn
  refine ⟨δ,1/(1+A),hδ,by positivity,?_⟩
  intro a b B η h l s hb C q hg
  have hw := s.left.charts
  have hf := s.left.moving.front
  have ht := s.right.moving.front
  have hs := ha s.left.moving.toRayBudget s.band s.pos hb hw hf ht C
  have hd := normalFlux_nonneg hw s.band hf ht C
  apply le_trans _ (slope_compare hw s.band.zero hg (positive_front hw s.band hf ht C)).1
  rw [div_mul_eq_mul_div,one_mul]
  apply (div_le_iff₀ (by positivity : 0 < 1+A)).mpr
  exact hs.trans (by unfold normalFlux signedFlux at *; linarith only [hd])

theorem negative_current (hn : 8 ≤ n) :
    ∃ δ c d A : ℝ, 0 < δ ∧ 0 < c ∧ 0 < d ∧ 0 ≤ A ∧
      ∀ {a b B η h l}, SignedStep n a b B η h l → B ≤ δ →
      ∀ {C : Cutoff} {q : ℝ}, gain C q →
        c * (h.normal n + l.normal n) + (1+q)*topFlux h l n C a 0 2 +
          d*C.μ*annularEnergy h l n a 0 ≤ topFlux h l n C a 0 1 + A*(η^2+B^4) := by
  obtain ⟨δ,d,A,hδ,hd,hA,ha⟩ := doubled_current hn
  obtain ⟨ρ,c,hρ,hc,hk⟩ := single_payment (n:=n) (by omega)
  refine ⟨min δ ρ,c,d,A,lt_min hδ hρ,hc,hd,hA,?_⟩
  intro a b B η h l s hb C q hq
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb
  apply le_trans _ (ha s h₁ hq 0 (.inl rfl))
  rw [mul_add c]
  exact add_le_add_left (add_le_add_left (add_le_add (hk s h₂ hq) (hk s.reverse h₂ hq)) _) _

end Vacuum.Geometry.Spin.Spherical.Launch
