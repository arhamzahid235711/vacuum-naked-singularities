module

public import Vacuum.Geometry.FrameTransport
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
Coordinate integrals on the actual initial face and in the interior.
All angular and transverse derivatives appearing at the initial face
are taken in the chart before restriction.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Set MeasureTheory

structure FrameMass (n : ℕ) (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes)
    {S : Set Vec} (a : InitialGraph S) (e : ℝ) : Prop where
  incoming : a.mass (propagatedSize n M E f z) ≤ e^2
  spin : a.mass (sumSq n (deltaSpin M E f z)) ≤ e^2
  long : a.mass (sumSq n (deltaLong M E f z)) ≤ e^2
  coord : ∀ j, a.mass (sumSq n (deltaCoord E f z j)) ≤ e^2
  shift : ∀ j, a.mass (sumSq n (deltaLongCoord E f z j)) ≤ e^2

structure IncomingGain (n : ℕ) (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes)
    (S : Set Vec) (A : ℝ) : Prop where
  propagated : Attains S (propagatedSize n M E f z) A
  volume : (∫ x in S, angularSum n (Bm M E) x) + (∫ x in S, sumSq n (Bm M E) x) ≤ A
  shear : Attains S (sumSq n (scaledField M E .Bm)) A

structure FrameGain (n : ℕ) (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes)
    (S : Set Vec) (A : ℝ) : Prop extends IncomingGain n M E f z S A where
  spin : Attains S (sumSq n (deltaSpin M E f z)) A
  long : Attains S (sumSq n (deltaLong M E f z)) A
  coord : ∀ j, Attains S (sumSq n (deltaCoord E f z j)) A
  shift : ∀ j, Attains S (sumSq n (deltaLongCoord E f z j)) A

variable {M : Lorentz} {E : Tetrad} {f : Vec → ℝ} {z : Slopes} {n : ℕ}
  {S : Set Vec} {e B A D : ℝ} {Y : Scalar}

theorem graph_start (a : InitialGraph S) (hd : RayDomain n S Y)
    (ha : a.mass (sumSq n Y) ≤ A) : Anchored S (sumSq n Y) A :=
  a.anchor hd.compact hd.sum_cont (fun _ _ => sumSq_nonneg ..) ha

theorem IncomingGain.mono (h : IncomingGain n M E f z S A) (hle : A ≤ D) :
    IncomingGain n M E f z S D :=
  ⟨h.propagated.mono hle,h.volume.trans hle,h.shear.mono hle⟩

theorem StepBudget.before_frame (h : StepBudget n M E f z S e B)
    (ha : IncomingGain n M E f z S A) :
    IntegrableOn (beforeFrame n M E f z) S ∧
    (∫ x in S, beforeFrame n M E f z x) ≤ 2*(A*kernelMass) + A := by
  have hp : IntegrableOn (propagatedSize n M E f z) S := h.propagated.integrableOn_compact h.compact
  have hb : IntegrableOn (sumSq n (Bm M E)) S :=
    (h.domain .Bm).sum_cont.integrableOn_compact h.compact
  refine ⟨hp.fun_add hb,?_⟩
  unfold beforeFrame
  rw [integral_add hp hb]
  exact add_le_add (h.volume_bound ha.propagated (fun _ => propagated_nonneg ..) h.propagated)
    ((le_add_of_nonneg_left (integral_nonneg fun _ => angularSum_nonneg ..)).trans ha.volume)

theorem StepBudget.before_shift (h : StepBudget n M E f z S e B)
    (ha : IncomingGain n M E f z S A) (hd : Attains S (sumSq n (deltaLong M E f z)) D) :
    IntegrableOn (beforeShift n M E f z) S ∧
    (∫ x in S, beforeShift n M E f z x) ≤ 2*(A*kernelMass) + A + 2*(D*kernelMass) := by
  obtain ⟨hi,he⟩ := h.before_frame ha
  have hh := h.long_domain.sum_cont
  have hu : IntegrableOn (sumSq n (deltaLong M E f z)) S := hh.integrableOn_compact h.compact
  refine ⟨hi.fun_add hu,?_⟩
  unfold beforeShift
  rw [integral_add hi hu]
  exact add_le_add he (h.volume_bound hd (fun _ => sumSq_nonneg ..) hh)

end Vacuum.Geometry.Spin.Spherical.Round
