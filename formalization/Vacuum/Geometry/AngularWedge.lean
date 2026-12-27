module

public import Vacuum.Geometry.RoundCurrent
public import Vacuum.Geometry.AngularVolume
import Mathlib.Tactic.LinearCombination

/-!
One-sided vacuum curvature estimate through all angles. Only the
metric, dyad and marked normals are matched on the overlap. In
particular, neither the current flux nor a higher derivative of
the connection is supplied as an input.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc MeasureTheory Set Shell

structure AngularPiece (n : ℕ) (M N : Lorentz) (E F : Tetrad) (r : Wedge) (a b : Vec) : Prop where
  box : AngularBox a b
  range : r.Range a b
  front : SmoothPiece M E n (r.strip a b)
  back : SmoothPiece N F n (r.strip a b)
  vacuum : M.IsVacuum
  other : N.IsVacuum
  charts : ∀ x ∈ r.strip a b ∩ collar, TransitionAt M N E F changeChart changePhase x

def unitBulk (n : ℕ) (M : Lorentz) (E : Tetrad) (S : Set Vec) :=
  rawBulk n M E ((M.volumeOn S).restrict unitSquare)

variable {M N : Lorentz} {E F : Tetrad} {n : ℕ} {r : Wedge} {a b : Vec} {K : Set Vec} {D : ℝ}

theorem AngularPiece.covered (h : AngularPiece n M N E F r a b) {x : Vec}
    (hx : x ∈ r.strip a b ∩ collar) : Covered M N E F n x :=
  ⟨collar_point hx.2,h.charts _ hx,h.front.reserve hx.1,
    h.back.reserve (h.box.change_strip hx).1,h.vacuum⟩

theorem AngularPiece.gauss (h : AngularPiece n M N E F r a b)
    (hs : b 0 ≤ 0 ∨ 0 ≤ a 0) (C : Cutoff) :
    (∫ x, M.divergence (hierarchy n C M E) x ∂portion (M.volumeOn (r.strip a b))) +
      (∫ x, N.divergence (hierarchy n C N F) x ∂portion (N.volumeOn (r.strip a b))) =
      timeNet r M (hierarchy n C M E) a b + timeNet r N (hierarchy n C N F) a b :=
  round_gauss h.box (h.front.wedge h.range hs C) (h.back.wedge h.range hs C)
    (fun _ hx => (h.charts _ hx).isometry) (fun _ hx => (h.covered hx).hierarchy_transfer C)

theorem angular_estimate (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) (hD : 0 ≤ D) :
    ∃ δ H A : ℝ, 0 < δ ∧ 1 ≤ H ∧ 0 ≤ A ∧ ∀ {M N : Lorentz} {E F : Tetrad}
      {r : Wedge} {a b : Vec} {ε η : ℝ},
      AngularPiece n M N E F r a b → (b 0 ≤ 0 ∨ 0 ≤ a 0) →
      RecoveryNorms n M E (M.volumeOn (r.strip a b)) K D ε →
      RecoveryNorms n N F (N.volumeOn (r.strip a b)) K D η → ε ≤ δ → η ≤ δ →
      ∀ C : Cutoff,
      timeNet r M (hierarchy n C M E) a b + timeNet r N (hierarchy n C N F) a b +
        C.μ/(256*H) * (unitBulk n M E (r.strip a b) + unitBulk n N F (r.strip a b)) ≤
        A * (ε^4 + η^4) := by
  obtain ⟨δ,H,A,hδ,hH,hA,ha⟩ := portion_estimate n hc hk hD
  refine ⟨δ,H,A,hδ,hH,hA,?_⟩
  intro M N E F r a b ε η h hs hl hr he hf C
  rw [← h.gauss hs C]
  unfold unitBulk
  linear_combination ha h.front hl he C + ha h.back hr hf C

end Vacuum.Geometry.Spin.Spherical.Round
