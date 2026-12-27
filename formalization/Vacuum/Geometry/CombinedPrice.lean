module

public import Vacuum.Geometry.FrontBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Joint strict gain for the incoming transport, frame, clock and
outgoing front channels, evaluated at the actual two-chart curvature
integrals. The small coefficient on the compensated channel is obtained
from the doubled contraction, without dropping its temporal derivatives. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch.Evolved

open Calc Set Round Shell

variable {n N : ℕ} {c B η A D : ℝ} {H J : ℕ → Side} {h : Side}

structure Improved (n : ℕ) (c : ℝ) (h : Side) (A : ℝ) : Prop extends Paid n (-c) (1/5) h A where
  front : ∀ t : Front.Channel, Front.Recovered n (FrontData.component t h.M h.E) A

theorem Improved.mono (hp : Improved n c h A) (ha : A ≤ D) : Improved n c h D :=
  ⟨hp.toPaid.mono ha,fun t =>
    ⟨fun v hv => ((hp.front t).1 v hv).trans ha,(hp.front t).2.trans ha⟩⟩

theorem combined (hn : 8 ≤ n) (C : Cutoff) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ {N c B η H J}, Evolved n N c B η H J →
      B ≤ δ → η ≤ δ → ∀ i ≤ N,
      Improved n c (H i) (K*(cost n N c η B H J + B^3)) := by
  obtain ⟨δ,K,hδ,hK,hk⟩ := assembled hn C
  have hf : 6 ≤ n := by omega
  obtain ⟨A,hA,ha⟩ := Front.physical_recovery hf .trace
  obtain ⟨D,hD,hd⟩ := Front.physical_recovery hf .shear
  obtain ⟨L,hL,hl⟩ := Front.physical_recovery hf .compensated
  let R := 1+A+D+L
  have hr : 1 ≤ R := by unfold R; linarith
  have hR : 0 ≤ R := zero_le_one.trans hr
  refine ⟨δ,R*(K+1),hδ,by positivity,?_⟩
  intro N c B η H J g hb he i hi
  obtain ⟨hp,Q,P,hp',heq⟩ := hk g hb he
  let X := cost n N c η B H J
  have hX : 0 ≤ X := (show 0 ≤ η^2+B^4 by positivity).trans (g.base_cost charge)
  have hB := (g.step i hi).pos
  have hu : K*X+B^3 ≤ (K+1)*(X+B^3) := by linarith only [hX,mul_nonneg hK (pow_nonneg hB 3)]
  have hv {u : ℝ} (h : u ≤ R) : u*(K*X+B^3) ≤ R*(K+1)*(X+B^3) := by
    rw [mul_assoc]
    exact mul_le_mul h hu (by positivity) hR
  refine ⟨(hp i hi).mono ?_,fun t => ?_⟩
  · apply le_trans _ (hv hr)
    rw [one_mul]
    exact le_add_of_nonneg_right (by positivity)
  have mono {u : ℝ} (h : u ≤ R) (hu : Front.Recovered n (t.field (Q i)) (u*(K*X+B^3))) :
      Front.Recovered n (FrontData.component t (H i).M (H i).E) (R*(K+1)*(X+B^3)) := by
    rw [← heq _ _ hi]
    exact ⟨fun v hh => (hu.1 v hh).trans (hv h),hu.2.trans (hv h)⟩
  cases t
  · exact mono (by unfold R; linarith : A ≤ R) (ha hp' i hi)
  · exact mono (by unfold R; linarith : D ≤ R) (hd hp' i hi)
  · exact mono (by unfold R; linarith : L ≤ R) (hl hp' i hi)

theorem strict (hn : 8 ≤ n) (C : Cutoff) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {N c B η H J}, Evolved n N c B η H J →
      B ≤ δ → η ≤ δ → cost n N c η B H J ≤ δ*B^2 →
      ∀ i ≤ N, Improved n c (H i) (B^2/4) := by
  obtain ⟨δ,K,hδ,hK,hk⟩ := combined hn C
  let ρ := 1/(8*(1+K))
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨min δ ρ,lt_min hδ hρ,?_⟩
  intro N c B η H J g hb he hc i hi
  apply (hk g (hb.trans (min_le_left ..)) (he.trans (min_le_left ..)) i hi).mono
  have hu : B^3 ≤ ρ*B^2 := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right
      (hb.trans (min_le_right ..)) (sq_nonneg _)
  have hv := hc.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg B))
  apply (mul_le_mul_of_nonneg_left (add_le_add hv hu) hK).trans
  have hm : (8*(1+K))*ρ = 1 := mul_div_cancel₀ _ (by positivity)
  calc
    _ ≤ (1+K)*(ρ*B^2+ρ*B^2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (8*(1+K))*ρ*(B^2/4) := by ring
    _ = _ := by rw [hm,one_mul]

end Vacuum.Geometry.Spin.Spherical.Launch.Evolved
