module

public import Vacuum.Fixed.MovingGradient
import Mathlib.Tactic.Ring

/-!
# Change of the height variable on a fixed smooth profile

The constants are uniform on the entire admissible ball of maps
at fixed order. The induction does not estimate an unweighted jet
of the height of order higher than six.
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal.Change
open Meridian

variable {k m : ℕ} {p w : Fields k} {f : ℝ → ℝ}

theorem Test.flux (h : Test f) (hc : Flux (coordinate k) p w) :
    Flux (along k f) (fun a t => along k (D f) a t * p a t)
      (fun a t => along k (D f) a t*w a t +
        along k (D (D f)) a t*(R t*p a t*p a t)) := by
  have hd : Derivative (coordinate k) p := fun a => (hc a).first
  intro a
  have h₀ := (h.along_uniform k).cont a
  have h₁ := (h.derivative.along_uniform k).cont a
  have h₂ := (h.derivative.derivative.along_uniform k).cont a
  have hp := (hc a).slope
  have hw := (hc a).lap
  refine ⟨h₀,h₁.mul hp,(h₁.mul hw).add (h₂.mul ((radius_cont.mul hp).mul hp)),
    h.chain hd a,?_⟩
  intro t ht
  have he : (fun s => R s * (along k (D f) a s * p a s)) =
      fun s => along k (D f) a s * (R s*p a s) := by funext s; ring
  rw [he]
  convert (h.derivative.chain hd a t ht).fun_mul ((hc a).second t ht) using 1
  ring

theorem Test.base (h : Test f) (hk : 15 ≤ k) : Stable 6 (along k f) :=
  (h.jets_of_coordinate (coordinate_jets (n := 6) (by omega))).stable
    (m := 3) (h.along_even _)

theorem Test.stable (h : Test f) (hk : 15 ≤ k) (hm : m ≤ k) :
    Stable m (along k f) := by
  induction m using Nat.strong_induction_on generalizing f with
  | ind m ih =>
    by_cases hlow : m ≤ 6
    · exact (h.base hk).lower hlow
    obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
    have hn : 4 ≤ n := by omega
    have h₀ := ih n (by omega) h (by omega)
    have h₁ := ih n (by omega) h.derivative (by omega)
    have h₂ := ih n (by omega) h.derivative.derivative (by omega)
    obtain ⟨p,w,hd,_,_⟩ := (coordinate_jets (n := 0+2) (by omega : 2*(0+2)+3 ≤ k)).flux
    have hw := hd.down ((stable_coordinate k).lower hm)
    have hg := hd.gradient hn ((stable_coordinate k).lower (by omega))
    exact (h.flux hd).lift h₀ ((h₁.mul hw hn).add (h₂.mul hg hn))

/-- The change estimate for a single genuine test, including the poles. -/
theorem Test.change (h : Test f) (hk : 15 ≤ k) :
    ∃ C, 0 ≤ C ∧ ∀ a : Axis k, Estimate k (fun t => f (a.F t)-f t) (C*a.d) :=
  (h.stable hk le_rfl).delta

end Vacuum.Fixed.Zonal.Change
