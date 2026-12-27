module

public import Vacuum.Geometry.FrameInitial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-!
MS-2g, first transport in Step 2. Bounds on the actual spherical
frame, skew connection, longitudinal connection and both shifts
relative to the tilted comparison follow from the same data and
bootstrap as for incoming recovery. No improved frame coefficient
or volume integral is supplied as a hypothesis.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Set MeasureTheory

variable {K : Set Vec} {n : ℕ}

theorem frame_closed (hn : 1 ≤ n) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ η : ℝ, 0 < η ∧ ∀ c : ℝ, 0 < c →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {T M N E F f g z w e B}, (a b : InitialGraph (tile T)) →
        tile T ⊆ K → Reached (tile T) c → IncomingAtlas T n M N E F f g →
        StepBudget n M E f z (tile T) e B → StepBudget n N F g w (tile T) e B →
        FrameMass n M E f z a e → b.mass (propagatedSize n N F g w) ≤ e^2 →
        B^2 ≤ η → FrameGain n M E f z (tile T) (C*(e^2+B^4)) := by
  obtain ⟨δ,hδ,hd⟩ := incoming_closed hn hc hk
  obtain ⟨η,hη,_,h0⟩ := tilt_threshold n hc hk
  have ht := kernelMass_nonneg
  refine ⟨min δ η,lt_min hδ hη,?_⟩
  intro c hc'
  obtain ⟨A,hA,ha⟩ := hd c hc'
  let H := 2*(A*kernelMass) + A
  have hH : 0 ≤ H := by unfold H; positivity
  obtain ⟨P,hP,hp⟩ := (SourcePoint.spin_step n hc hk).rate one_multiplier hc hk h0 hH
  obtain ⟨D,hD,hl⟩ := (SourcePoint.long_step n hc hk).rate no_multiplier hc hk h0 hH
  let L := H + 2*(D*kernelMass)
  have hL : 0 ≤ L := by unfold L; positivity
  choose X hX hx using fun j => (SourcePoint.coord_step n hc hk j).rate one_multiplier hc hk h0 hH
  choose Y hY hy using fun j => (SourcePoint.shift_step n hc hk j).rate no_multiplier hc hk h0 hL
  let C := max (max A P) (max D (max (∑ j, X j) (∑ j, Y j)))
  have h₁ : max A P ≤ C := le_max_left _ _
  have h₂ : max D (max (∑ j, X j) (∑ j, Y j)) ≤ C := le_max_right _ _
  refine ⟨C,hA.trans ((le_max_left _ _).trans h₁),?_⟩
  intro T M N E F f g z w e B a b hs hr hi h h' hm hb hw
  obtain ⟨hw₁,hw₂⟩ := le_min_iff.mp hw
  have hpos : 0 ≤ e^2+B^4 := by positivity
  obtain ⟨h₃,h₄,h₅⟩ := ha a b hs hr hi h h' hm.incoming hb hw₁
  have hg : IncomingGain n M E f z (tile T) (A*(e^2+B^4)) := ⟨h₃,h₄,h₅⟩
  obtain ⟨hu,hv⟩ := h.before_frame hg
  have hv' := hv.trans_eq (show _ = H*(e^2+B^4) by unfold H; ring)
  have hs' := hp hs h hw₂ h.spin_domain (graph_start a h.spin_domain hm.spin) hu hv'
  have hl' := hl hs h hw₂ h.long_domain (graph_start a h.long_domain hm.long) hu hv'
  obtain ⟨hu₂,hv₂⟩ := h.before_shift hg hl'
  have hv₂' := hv₂.trans_eq (show _ = L*(e^2+B^4) by unfold L H; ring)
  refine ⟨hg.mono (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans h₁) hpos),
    hs'.mono (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans h₁) hpos),
    hl'.mono (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans h₂) hpos),?_,?_⟩
  · intro j
    have hj := hx j hs h hw₂ (h.coord_domain j) (graph_start a (h.coord_domain j) (hm.coord j)) hu hv'
    apply hj.mono
    have hh : X j ≤ ∑ k, X k := Finset.single_le_sum (fun k _ => hX k) (Finset.mem_univ j)
    exact mul_le_mul_of_nonneg_right
      (hh.trans ((le_max_left _ _).trans ((le_max_right _ _).trans h₂))) hpos
  intro j
  have hj := hy j hs h hw₂ (h.shift_domain j) (graph_start a (h.shift_domain j) (hm.shift j)) hu₂ hv₂'
  apply hj.mono
  have hh : Y j ≤ ∑ k, Y k := Finset.single_le_sum (fun k _ => hY k) (Finset.mem_univ j)
  exact mul_le_mul_of_nonneg_right
    (hh.trans ((le_max_right _ _).trans ((le_max_right _ _).trans h₂))) hpos

end Vacuum.Geometry.Spin.Spherical.Round
