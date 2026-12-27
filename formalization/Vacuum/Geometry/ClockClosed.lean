module

public import Vacuum.Geometry.FrontClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! UE-002 estimate (D) directly from the original two-chart Step 1
inputs on the actual full signed ratio strip, without assuming any
improved incoming transport estimate. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical

open Calc Set Filter MeasureTheory

namespace Calc.RatioBand

theorem reaches {a b c : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1)
    (hc : 0 ≤ c) (hl : c ≤ -a) (hr : c ≤ b) : Reached (strip a b) c := by
  have h₁ : a ≤ 0 := by linarith
  have h₂ := hc.trans hr
  intro x hx hn
  obtain ⟨hv,hs,hu,hw⟩ := strip_iff.mp hx
  rcases le_total (x 0/x 1) 0 with h|h
  · have hh := (reached_negative ⟨ha,h₁⟩).lower hl
    obtain ⟨r,R,hR,t,ht,he,hm⟩ := hh _ (strip_iff.mpr ⟨hv,⟨hs.1,h⟩,hu,hw⟩) hn
    refine ⟨r,R,hR,t,ht,he,fun s hs' => ?_⟩
    obtain ⟨u,v,w,z⟩ := strip_iff.mp (hm hs')
    exact strip_iff.mpr ⟨u,⟨v.1,v.2.trans h₂⟩,w,z⟩
  have hh := (reached_positive ⟨h₂,hb⟩).lower hr
  obtain ⟨r,R,hR,t,ht,he,hm⟩ := hh _ (strip_iff.mpr ⟨hv,⟨h,hs.2⟩,hu,hw⟩) hn
  refine ⟨r,R,hR,t,ht,he,fun s hs' => ?_⟩
  obtain ⟨u,v,w,z⟩ := strip_iff.mp (hm hs')
  exact strip_iff.mpr ⟨u,⟨h₁.trans v.1,v.2⟩,w,z⟩

end Calc.RatioBand

namespace Round

structure ClockGain (n : ℕ) (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes)
    (S : Set Vec) (A : ℝ) : Prop where
  tilt : cutMass 0 (frontClock n f z) ≤ A
  nonaffinity : Attains S (sumSq n (liftReal (kappa M E))) A
  bulk : Attains S (clockSize n M E f z) A

theorem clocks_closed {n : ℕ} (hn : 1 ≤ n) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧
      ∀ {a b M N E F f g z w e B}, -1 ≤ a → a ≤ -(1/2) → 1/5 ≤ b → b ≤ 1/3 →
        (p q : InitialGraph (RatioBand.strip a b)) →
        IncomingAtlas (ratios a b) n M N E F f g →
        StepBudget n M E f z (RatioBand.strip a b) e B →
        StepBudget n N F g w (RatioBand.strip a b) e B →
        FrameMass n M E f z p e → q.mass (propagatedSize n N F g w) ≤ e^2 →
        (∀ x ∈ RatioBand.strip a b, x 0 = 0 → FrontAt M E x) → B^2 ≤ η →
        ClockGain n M E f z (RatioBand.strip a b) (C*(e^2+B^4)) := by
  have hc := RatioBand.compact (-1) (1/3)
  have hp : (0:ℝ) < 1/5 := by norm_num
  obtain ⟨δ,hδ,he⟩ := frame_closed hn hc RatioBand.included
  obtain ⟨A,hA,ha⟩ := he _ hp
  obtain ⟨η,D,hη,hD,hd⟩ := clock_mixed n hc RatioBand.included hp
  refine ⟨min δ η,5*A+D,lt_min hδ hη,by positivity,?_⟩
  intro a b M N E F f g z w e B hl hu hv hr p q hi h h' hm hm' hf hb
  have hreach := RatioBand.reaches hl (by linarith only [hr] : b ≤ 1) hp.le
    (by linarith only [hu]) hv
  have hgain := @ha (ratios a b) M N E F f g z w e B
  rw [tile_ratios] at hgain
  have hs := RatioBand.subset hl hr
  have ht := hgain p q hs hreach hi h h' hm hm' (le_min_iff.mp hb).1
  have hv' := hd hs hreach h ht (le_min_iff.mp hb).2
  have hz := hv'.mono (show 5*(A*(e^2+B^4))+D*B^4 ≤ (5*A+D)*(e^2+B^4) by
    linarith only [mul_nonneg hD (sq_nonneg e)])
  exact ⟨attained_clock h (by linarith only [hu]) (hp.le.trans hv) hf hz,
    nonaffinity_mixed hz,hz⟩

end Round

end Vacuum.Geometry.Spin.Spherical
