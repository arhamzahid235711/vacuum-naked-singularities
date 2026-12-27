module

public import Vacuum.Geometry.TransportInitial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Solve the triangular quantitative problem. The tangent gradient of
the trace does not differentiate the curvature. The only linear
coupling left over is the subtracted boost in the drift equation.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Set MeasureTheory

variable {K : Set Vec} {n : ℕ}

theorem transport_pass (hn : 1 ≤ n) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ {M E f z S e B}, S ⊆ K →
      StepBudget n M E f z S e B → B^2 ≤ η →
      Anchored S (propagatedSize n M E f z) (e^2) →
      Attains S (propagatedSize n M E f z) (C*(e^2+B^4)) := by
  obtain ⟨η,hη,_,h0⟩ := tilt_threshold n hc hk
  have ha : Threshold n K η := h0
  obtain ⟨A,hA,ha'⟩ := CanTransport.start (F:=deltaBoost)
    (SourcePoint.boost_rate n hc hk) one_multiplier hc hk ha
  have hd : CanTransport n K (fun _ E f z => deltaCoord E f z 0) radialOne
      (fun M E f z => sumSq n (deltaBoost M E f z)) :=
    SourcePoint.weighted (SourcePoint.drift_rate n hc hk)
  have ht := kernelMass_nonneg
  obtain ⟨D,hD,hd'⟩ := hd.rate one_multiplier hc hk ha
    (by positivity : 0 ≤ 2*(A*kernelMass))
  obtain ⟨G,hG,hg⟩ := CanTransport.start (F:=fun M E f _ => deltaTrace M E f)
    (SourcePoint.trace_rate n hc hk) two_multiplier hc hk ha
  obtain ⟨J,hJ,hj⟩ := CanTransport.start (F:=fun M E f _ => du 2 (deltaTrace M E f))
    (SourcePoint.angular_rate hn hc hk (.inl rfl)) two_multiplier hc hk ha
  obtain ⟨L,hL,hl⟩ := CanTransport.start (F:=fun M E f _ => du 3 (deltaTrace M E f))
    (SourcePoint.angular_rate hn hc hk (.inr rfl)) two_multiplier hc hk ha
  refine ⟨η,A+D+(J+L)+G,hη,by positivity,?_⟩
  intro M E f z S e B hs h hb hi
  have hu := ha' hs h hb h.boost_domain (hi.lower fun _ _ => propagated_boost)
  have hv := hd' hs h hb h.drift_domain (hi.lower fun _ _ => propagated_drift)
    (h.boost_domain.sum_cont.integrableOn_compact h.compact)
    ((h.volume_bound hu (fun _ => sumSq_nonneg ..) h.boost_domain.sum_cont).trans_eq (by ring))
  have hw := hg hs h hb h.trace_domain (hi.lower fun _ _ => propagated_trace)
  have hx := hj hs h hb (h.angle_domain 2) (hi.lower fun _ _ =>
    (angularSum_ge (.inl rfl) ..).trans propagated_angle)
  have hy := hl hs h hb (h.angle_domain 3) (hi.lower fun _ _ =>
    (angularSum_ge (.inr rfl) ..).trans propagated_angle)
  exact (((hu.add hv).add (hx.add hy)).add hw).mono (le_of_eq (by ring))

end Vacuum.Geometry.Spin.Spherical.Round
