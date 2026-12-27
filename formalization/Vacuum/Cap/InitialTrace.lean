module

public import Vacuum.Cap.RecoverySize

/-! Equal front traces on one incoming ray. The singular incoming
trace-free shear, its angular derivative, the extreme W₀ and W₁ do
not occur in this list. The divided shifts are also omitted. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc Round Filter Set MeasureTheory
open scoped Topology

namespace Face

def long (P : Face) := longitudinal P.M P.E - longitudinal P.N P.F
def shift (P : Face) (i : Slot) := longitudinalCoord P.E i - longitudinalCoord P.F i

structure InitialTrace (P : Face) (L : Line) : Prop where
  boost : L.zeroTrace P.boost
  trace : L.zeroTrace P.traceN
  gradient : ∀ i, Horizontal i → L.zeroTrace (D (axis i) P.traceN)
  coord : ∀ j, L.zeroTrace (P.coordinate j)
  shift : ∀ j, L.zeroTrace (P.shift j)
  long : L.zeroTrace P.long
  spin : L.zeroTrace P.screen
  traceL : L.zeroTrace P.traceL
  outgoing : L.zeroTrace P.outgoing
  outgoing_gradient : ∀ i, Horizontal i → L.zeroTrace (D (axis i) P.outgoing)
  transverse : L.zeroTrace (P.entry .CL)

structure Along (P : Face) (n : ℕ) (ε : ℝ) (L : Line) : Prop where
  samples : ∀ t ∈ L.ray, P.Sample n (L.point t) ε
  seam : P.InitialTrace L
  finite : L.finite P.curvature

end Face

namespace Line

theorem cost_of_majorant {L : Line} {E G : Vec → ℝ} (he : L.finite E)
    (hc : ∀ s ∈ L.ray, ContinuousAt G (L.point s))
    (hp : ∀ s ∈ L.ray, 0 ≤ G (L.point s))
    (hd : ∀ s ∈ L.ray, G (L.point s) ≤ E (L.point s) + 336 * kernel s) :
    L.Cost G := by
  have hm : AEStronglyMeasurable (G ∘ L.point) (volume.restrict L.segment) := by
    rw [segment,← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hu : ContinuousOn (G ∘ L.point) L.ray :=
      fun s hs => ((hc s hs).comp L.point_continuous.continuousAt).continuousWithinAt
    exact hu.aestronglyMeasurable measurableSet_Ioc
  refine ⟨?_,hp⟩
  apply (Integrable.add he (kernel_finite.integrableOn.const_mul 336)).mono' hm
  filter_upwards [L.positive_ae] with s hs
  rw [Function.comp_apply,Real.norm_of_nonneg (hp s hs)]
  exact hd s hs

end Line

namespace Face.Along

variable {P : Face} {n : ℕ} {ε : ℝ} {L : Line}
variable (h : P.Along n ε L)
include h

theorem exposure_cost : L.Cost (P.exposure ε) :=
  Line.cost_of_majorant h.finite (fun s hs => (h.samples s hs).exposure_cont)
    (fun _ _ => P.exposure_nonneg ..)
    (fun s hs => (P.activated_le _ _).trans (h.samples s hs).activation_size)

theorem activated_cost : L.Cost (P.activated ε) :=
  Line.cost_of_majorant h.finite (fun s hs => (h.samples s hs).activated_cont)
    (fun _ _ => P.activated_nonneg ..) (fun s hs => (h.samples s hs).activation_size)

theorem cost_order : L.integrate (P.exposure ε) ≤ L.integrate (P.activated ε) :=
  integral_mono_ae h.exposure_cost.finite h.activated_cost.finite
    (Eventually.of_forall fun _ => P.activated_le ..)

theorem trace_regular : L.regular P.traceN := fun t ht => (h.samples t ht).traceN_reg

theorem trace_angle_regular (i : Slot) : L.regular (D (axis i) P.traceN) :=
  fun t ht => D_regular _ (h.samples t ht).trace_two (by norm_num)

theorem boost_regular : L.regular P.boost :=
  fun t ht => ((h.samples t ht).entry_reg .BL).neg.congr_of_eventuallyEq
    (h.samples t ht).boost_germ

theorem coord_regular (i : Slot) : L.regular (P.coordinate i) := by
  intro t ht
  have hg {M : Lorentz} {E : Tetrad} (hb : SmallFields M E n (L.point t) ε) :
      ContDiffAt ℝ 1 (screenCoord E i) (L.point t) := by
    have hk (j : Slot) := (contDiffAt_pi.mp (hb.chart.tetrad j) i).of_le
      (show (1 : WithTop ℕ∞) ≤ ↑(n+2:ℕ) by exact_mod_cast (show 1 ≤ n+2 by omega))
    exact mk_regular (hk 2) (hk 3)
  exact (hg (h.samples t ht).left).sub (hg (h.samples t ht).right)

end Face.Along
end Vacuum.Cap.Comparison
