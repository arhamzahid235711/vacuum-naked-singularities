module

public import Vacuum.Geometry.TiltBudget
public import Vacuum.Geometry.RoundTileUpgrade
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The integrated estimate (G10) for the actual source. The
spacetime estimate uses the subtracted trace and drift budgets
at one order and the quadratic geometry budgets at bootstrap
size. The latter enter only to fourth power in the squared norms.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Set MeasureTheory Filter

variable {K : Set Vec}

theorem tilted_source_integral (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ {M E f z S e d B}, S ⊆ K →
      IncomingBudget n M E f z S e d B → B^2 ≤ η →
      (∫ x in S, sumSq n (deltaSource M E f) x) ≤ C * (e^2+d^2+B^4) := by
  obtain ⟨η,A,hη,hA,he⟩ := tilted_source_bound n hc hk
  have ht := kernelMass_nonneg
  refine ⟨η,A*(2+4*kernelMass),hη,by positivity,?_⟩
  intro M E f z S e d B hs h hb
  obtain ⟨G,hg,hh⟩ := h.geom
  obtain ⟨hi,hm⟩ := h.majorant hg
  apply le_trans (integral_mono_ae h.source_finite (hi.const_mul A) ?_)
  · rw [integral_const_mul,mul_assoc A]
    apply mul_le_mul_of_nonneg_left (hm.trans _) hA
    linarith only [sq_nonneg e,sq_nonneg d,mul_nonneg ht (sq_nonneg e),
      mul_nonneg ht (sq_nonneg d)]
  filter_upwards [h.regular,hh,h.low_tilt] with x hx ha hl
  have hf := h.tilted x hx.1
  exact (he (hs hx.1) hx.2.1 (hx.2.2.trans h.small) hf.shift hf.slope_reg hf.steady
    (hl.trans hb)).trans (mul_le_mul_of_nonneg_left (source_majorized hx.2.1 hx.2.2 ha hl) hA)

theorem tilted_mass (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ {M N E F f g z w S e d B}, S ⊆ K →
      IncomingBudget n M E f z S e d B → IncomingBudget n N F g w S e d B → B^2 ≤ η →
      incomingMass n M N E F f g S ≤ C * (e^2+d^2+B^4) := by
  obtain ⟨η,A,hη,hA,he⟩ := tilted_source_integral n hc hk
  refine ⟨η,2+2*A,hη,by positivity,?_⟩
  intro M N E F f g z w S e d B hs h h' hb
  unfold incomingMass
  apply (add_le_add (add_le_add (add_le_add h.trace h'.trace) (he hs h hb))
    (he hs h' hb)).trans
  linarith only [sq_nonneg e,sq_nonneg (B^2)]

end Vacuum.Geometry.Spin.Spherical.Round
