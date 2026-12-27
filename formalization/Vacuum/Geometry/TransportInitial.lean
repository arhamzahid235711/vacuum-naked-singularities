module

public import Vacuum.Geometry.TransportRate
import Mathlib.Tactic.NormNum

/-!
Initial and propagated norms use the same commuted fields. On an
initial graph the derivatives are taken before restriction, including
the angular derivative of the scalar incoming expansion defect.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Set MeasureTheory Filter

def propagatedSize (n : ℕ) (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes) (x : Vec) :=
  linearSize n M E f z x + angularSum n (deltaTrace M E f) x + sumSq n (deltaTrace M E f) x

variable {M : Lorentz} {E : Tetrad} {S : Set Vec} {f : Vec → ℝ} {z : Slopes} {n : ℕ}
  {e B d A : ℝ} {i : Slot} {x : Vec} {J : Vec → ℝ}

theorem linearSize_nonneg (n : ℕ) (M : Lorentz) (E : Tetrad) (f : Vec → ℝ)
    (z : Slopes) (x : Vec) : 0 ≤ linearSize n M E f z x :=
  add_nonneg (sumSq_nonneg ..) (sumSq_nonneg ..)

theorem propagated_nonneg (n : ℕ) (M : Lorentz) (E : Tetrad) (f : Vec → ℝ)
    (z : Slopes) (x : Vec) : 0 ≤ propagatedSize n M E f z x :=
  add_nonneg (add_nonneg (linearSize_nonneg ..) (angularSum_nonneg ..)) (sumSq_nonneg ..)

theorem propagated_linear : linearSize n M E f z x ≤ propagatedSize n M E f z x :=
  (le_add_of_nonneg_right (angularSum_nonneg ..)).trans (le_add_of_nonneg_right (sumSq_nonneg ..))

theorem propagated_angle : angularSum n (deltaTrace M E f) x ≤ propagatedSize n M E f z x :=
  (le_add_of_nonneg_left (linearSize_nonneg ..)).trans (le_add_of_nonneg_right (sumSq_nonneg ..))

theorem propagated_trace : sumSq n (deltaTrace M E f) x ≤ propagatedSize n M E f z x :=
  le_add_of_nonneg_left (add_nonneg (linearSize_nonneg ..) (angularSum_nonneg ..))

theorem propagated_boost : sumSq n (deltaBoost M E f z) x ≤ propagatedSize n M E f z x :=
  (le_add_of_nonneg_right (sumSq_nonneg ..)).trans propagated_linear

theorem propagated_drift : sumSq n (deltaCoord E f z 0) x ≤ propagatedSize n M E f z x :=
  (le_add_of_nonneg_left (sumSq_nonneg ..)).trans propagated_linear

namespace StepBudget

variable (h : StepBudget n M E f z S e B)
include h

theorem linear : ContinuousOn (linearSize n M E f z) S :=
  h.boost_domain.sum_cont.add h.drift_domain.sum_cont

theorem angles : ContinuousOn (angularSum n (deltaTrace M E f)) S :=
  (h.angle_domain 2).sum_cont.add (h.angle_domain 3).sum_cont

theorem propagated : ContinuousOn (propagatedSize n M E f z) S :=
  (h.linear.add h.angles).add h.trace_domain.sum_cont

theorem anchor (g : InitialGraph S)
    (ha : g.mass (propagatedSize n M E f z) ≤ e^2) :
    Anchored S (propagatedSize n M E f z) (e^2) :=
  g.anchor h.compact h.propagated (fun _ _ => propagated_nonneg ..) ha

theorem volume_bound (hh : Attains S J A) (hn : ∀ x, 0 ≤ J x) (hj : ContinuousOn J S) :
    (∫ x in S, J x) ≤ 2*(A*kernelMass) := by
  have hi : IntegrableOn (fun x => mag 0 x * J x) S := by
    simpa only [mag_zero,one_mul] using hj.integrableOn_compact h.compact
  simpa only [mag_zero,one_mul] using h.weighted hh hn hi (by norm_num)

theorem upgraded (hh : Attains S (propagatedSize n M E f z) A)
    (hd : 2*(A*kernelMass) ≤ d^2) : IncomingBudget n M E f z S e d B :=
  ⟨h.toRayBudget,h.tilted,h.low_tilt,h.tilt,h.angular,
   (h.volume_bound (hh.lower (Eventually.of_forall fun _ => propagated_linear))
     (fun _ => linearSize_nonneg ..) h.linear).trans hd,
   (h.volume_bound (hh.lower (Eventually.of_forall fun _ => propagated_angle))
     (fun _ => angularSum_nonneg ..) h.angles).trans hd⟩

end StepBudget
end Vacuum.Geometry.Spin.Spherical.Round
