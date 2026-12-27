module

public import Vacuum.Geometry.ExteriorChain
public import Vacuum.Geometry.CollarMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Full signed incoming and frame estimates using only the geometric
collar, the true two-chart bootstrap and the measured curvature integral
on that same strip. In particular, no improved mass on an initial graph
or at the first front is supplied. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell

def sheetCost (h l : Side) (n : ℕ) (a b η B : ℝ) :=
  annularEnergy h l n a b + η^2 + B^4

structure Paid (n : ℕ) (a b : ℝ) (h : Side) (A : ℝ) : Prop where
  frame : FrameGain n h.M h.E h.f h.z (RatioBand.strip a b) A
  clock : ClockGain n h.M h.E h.f h.z (RatioBand.strip a b) A

variable {n : ℕ} {a b B η A D : ℝ} {h l : Side}

theorem SignedStep.cost_pos (s : SignedStep n a b B η h l) :
    0 ≤ sheetCost h l n a b η B :=
  add_nonneg (add_nonneg (s.volume_pos le_rfl) (sq_nonneg _)) (by positivity)

theorem Paid.mono (hp : Paid n a b h A) (he : A ≤ D) : Paid n a b h D :=
  ⟨⟨hp.frame.toIncomingGain.mono he,hp.frame.spin.mono he,hp.frame.long.mono he,
    fun j => (hp.frame.coord j).mono he,fun j => (hp.frame.shift j).mono he⟩,
    ⟨hp.clock.tilt.trans he,hp.clock.nonaffinity.mono he,hp.clock.bulk.mono he⟩⟩

theorem signed_frame (hn : 1 ≤ n) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ ∀ {a b B η h l},
      SignedStep n a b B η h l → 0 ≤ η → B^2 ≤ δ →
      IncomingAtlas (ratios a b) n h.M l.M h.E l.E h.f l.f →
      Paid n a b h (L*sheetCost h l n a b η B) := by
  obtain ⟨K,hK,hk⟩ := outer_frame n
  obtain ⟨δ,hδ,hd⟩ := frame_closed hn (RatioBand.compact (-1) (1/3)) RatioBand.included
  obtain ⟨A,hA,ha⟩ := hd (1/5) (by norm_num)
  obtain ⟨ρ,D,hρ,hD,hc⟩ := clocks_closed hn
  refine ⟨min δ ρ,(A+D)*(1+K^2),lt_min hδ hρ,by positivity,?_⟩
  intro a b B η h l s he hb ht
  have hm := s.volume_pos le_rfl
  let e := Real.sqrt (annularEnergy h l n a b + (K*η)^2)
  have he' : e^2 = annularEnergy h l n a b + (K*η)^2 := Real.sq_sqrt (by positivity)
  have hs : K*η ≤ e := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left hm)
  have hv : annularEnergy h l n a b ≤ e^2 := by rw [he']; exact le_add_of_nonneg_right (sq_nonneg _)
  have hL := s.left.moving.reduced
    ((le_add_of_nonneg_right (s.right.moving.mass_nonneg le_rfl le_rfl)).trans hv)
  have hR := s.right.moving.reduced
    ((le_add_of_nonneg_left (s.left.moving.mass_nonneg le_rfl le_rfl)).trans hv)
  have h₁ := hk hL s.band s.left.collar he s.small hs
  have h₂ := hk hR s.band s.right.collar he s.small hs
  have hs' := RatioBand.subset s.band.first s.band.last
  have h₃ := @ha (ratios a b) h.M l.M h.E l.E h.f l.f h.z l.z e B
  rw [tile_ratios] at h₃
  have h₄ := h₃ _ _ hs' s.band.reaches ht hL hR h₁ h₂.incoming (le_min_iff.mp hb).1
  have h₅ := hc s.band.first s.band.outer s.band.join s.band.last _ _ ht hL hR
    h₁ h₂.incoming s.left.moving.front (le_min_iff.mp hb).2
  have hr : e^2+B^4 ≤ (1+K^2)*sheetCost h l n a b η B := by
    unfold sheetCost
    rw [he']
    linarith only [mul_nonneg (sq_nonneg K) (add_nonneg hm (show 0 ≤ B^4 by positivity)),
      sq_nonneg η]
  have hu {X : ℝ} (hx : 0 ≤ X) (hy : X ≤ A+D) :
      X*(e^2+B^4) ≤ (A+D)*(1+K^2)*sheetCost h l n a b η B := by
    rw [mul_assoc]
    exact mul_le_mul hy hr (by positivity) (hx.trans hy)
  have hl := hu hA (le_add_of_nonneg_right hD)
  have hh := hu hD (le_add_of_nonneg_left hA)
  exact ⟨⟨h₄.toIncomingGain.mono hl,h₄.spin.mono hl,h₄.long.mono hl,
    fun j => (h₄.coord j).mono hl,fun j => (h₄.shift j).mono hl⟩,
    ⟨h₅.tilt.trans hh,h₅.nonaffinity.mono hh,h₅.bulk.mono hh⟩⟩

end Vacuum.Geometry.Spin.Spherical.Launch
