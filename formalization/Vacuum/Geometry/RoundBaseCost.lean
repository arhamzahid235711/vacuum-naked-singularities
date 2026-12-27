module

public import Vacuum.Geometry.DriftDirections
public import Vacuum.Geometry.RoundTiltSeparation
import Mathlib.Tactic.NormNum

/-!
The part of (G10) depending only on the physical fields. The
right side contains (7), the product of a low and a high geometry
factor, and the product of a low geometry factor and the single
extra angular derivative of the incoming shapes.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Round Complex Set

theorem unshifted_control (n : ℕ) :
    DriftBound (fun s : Site n => s.connection .Bbar) (fun s => Bm s.M s.E)
      (fun s => unshifted s.M s.E) := by
  let f : Signal n := fun s => s.connection .Bbar
  let g : Signal n := fun s => Bm s.M s.E
  have hs := entry_geometry n .Bm (a:=-(1/3)) (by norm_num [Entry.exponent])
  have ht := entry_geometry n .Bbar (a:=-(1/3)) (by norm_num [Entry.exponent])
  have h₁ := ((boost_control n).cnj.quadratic hs).drift f g (by norm_num)
  have h₂ := ((boost_control n).quadratic ht).drift f g (by norm_num)
  have h₃ := ((spin_control n).quadratic hs).drift f g (by norm_num)
  have hm := (Advected.incoming n).md g
  have hb := (Advected.shear n).bar f
  have hw : DriftBound f g (fun s => s.curvature 1) := by
    apply (slot_control n le_rfl 1).mono
    intro s
    simpa [curvatureExponent] using s.drift_curv f g
  unfold DriftBound at *
  exact (((((h₁.sub h₂).sub hw).add hm).sub hb).sub (h₃.factor 2))

def incomingAngular (n : ℕ) (M : Lorentz) (E : Tetrad) (x : Vec) :=
  angularSum n (connectionField M E .Bbar) x + angularSum n (Bm M E) x

def incomingCost (n : ℕ) (M : Lorentz) (E : Tetrad) (x : Vec) :=
  curvatureSum n (W M E) x +
    2 * (mag (-(5/6)) x * (geometrySum n M E x * geometrySum (low n) M E x)) +
    incomingAngular n M E x * geometrySum (low n) M E x

theorem incomingAngular_nonneg (n : ℕ) (M : Lorentz) (E : Tetrad) (x : Vec) :
    0 ≤ incomingAngular n M E x := add_nonneg (angularSum_nonneg ..) (angularSum_nonneg ..)

theorem unshifted_estimate (n : ℕ) {K : Set Vec} (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad} {x : Vec}, x ∈ K →
      ClassicalAt M E n x → geometrySum (low n) M E x ≤ 1 →
      sumSq n (unshifted M E) x ≤ A * incomingCost n M E x := by
  obtain ⟨A,ha,he⟩ := Control.estimate (unshifted_control n) hc hk
  exact ⟨A,ha,fun hx hr hs => he ⟨_,_,_,hr,hs⟩ hx⟩

end Vacuum.Geometry.Spin.Spherical.Calc
