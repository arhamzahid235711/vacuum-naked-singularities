module

public import Vacuum.Fixed.LowMultiplier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separating the differentiated test from the coefficients

The singular-looking radial second derivative of the test cancels.
Both remaining test inputs, Δf and Df, obey uniform estimates with
a loss of two orders.
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal.Change
open Meridian

def remainder {k : ℕ} (a : Axis k) (w : Fields k) (b : ℝ → ℝ) (t : ℝ) :=
  w a t - (2-6*(a.F t)^2)*b t

namespace Symbol
variable {m k : ℕ} {a : Axis k} {p w : Fields k} {b f : ℝ → ℝ}
variable (h : Symbol m a p w b)
include h

theorem remainder_mem (hm : 4 ≤ m) (hk : m ≤ k) :
    InOrder m (remainder a w b) := by
  obtain ⟨A,_,ha⟩ := (stable_coordinate k).bound
  have hu : InOrder m (fun t => 6*(a.F t)^2) :=
    ⟨_,((ha a).scale 6).lower_order hk⟩
  exact h.lap.sub (((InOrder.const _ 2).sub hu).mul h.mem hm)

theorem separated (hf : Test f) :
    Laplace (along k f a) (fun t => along k (D f) a t*p a t)
      (fun t => along k (radialLaplace f) a t*b t+
        along k (D f) a t*remainder a w b t) := by
  have hu := hf.flux h.flux a
  have he : EqOn (fun t => along k (D f) a t*w a t +
      along k (D (D f)) a t*(R t*p a t*p a t))
      (fun t => along k (radialLaplace f) a t*b t +
        along k (D f) a t*remainder a w b t) heights := by
    intro t ht
    dsimp only [along,remainder]
    rw [h.exact_sq _ ht,hf.lap_id,← hf.derivative.identity]
    ring
  refine ⟨hu.val,hu.slope,hu.lap.congr he.symm,hu.first,?_⟩
  intro t ht
  have hh := he (Ioo_subset_Icc_self ht)
  dsimp only at hh
  rw [← hh]
  exact hu.second _ ht

end Symbol
end Vacuum.Fixed.Zonal.Change
