module

public import Vacuum.Cap.FirstRecovery

/-! Before the use of the angular estimate the incoming right hand
side has a uniform bound on each ray. This statement will be integrated
in angle with no pointwise bound on the incoming curvature integral. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc Round Filter Set MeasureTheory

namespace Line

variable {L : Line} {F U : Vec → ℝ} {a b : ℝ}

theorem majorize (h : L.Cost U) (hf : L.finite F)
    (hb : 0 ≤ b)
    (he : ∀ t ∈ L.ray, F (L.point t) ≤ a*U (L.point t) + b*L.integrate U) :
    L.integrate F ≤ (a+b)*L.integrate U := by
  have hc : IntegrableOn (fun _ => b*L.integrate U) L.segment :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hu := (Integrable.const_mul h.finite a).add hc
  apply (integral_mono_ae hf hu (L.positive_ae.mono he)).trans
  simp only [Pi.add_apply]
  rw [integral_add (Integrable.const_mul h.finite a) hc,integral_const_mul,setIntegral_const,
    segment,Real.volume_real_Icc_of_le L.top_pos.le,sub_zero,smul_eq_mul,add_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left (mul_nonneg hb h.total) L.top_small)

theorem majorize_two (h : L.Cost U) {G : Vec → ℝ} (hf : L.finite F) (hg : L.finite G)
    (hb : 0 ≤ b)
    (he : ∀ t ∈ L.ray,
      F (L.point t)+G (L.point t) ≤ a*U (L.point t) + b*L.integrate U) :
    L.integrate F + L.integrate G ≤ (a+b)*L.integrate U := by
  rw [← show L.integrate (fun x => F x + G x) = L.integrate F + L.integrate G from
    integral_add hf hg]
  exact majorize h (F:=fun y => F y + G y) (Integrable.add hf hg) hb he

end Line

namespace Face.Along

variable {P : Face} {n : ℕ} {ε : ℝ} {L : Line}

theorem initial_budget (h : P.Along n ε L)
    (ha : L.finite (angular P.traceN)) (hs : L.finite (P.spend ε)) :
    L.integrate (angular P.traceN) + L.integrate (P.spend ε) ≤
      (1+2*10^12)*L.integrate (P.exposure ε) := by
  apply Line.majorize_two h.exposure_cost ha hs (by norm_num)
  intro t ht
  linarith only [h.trace_angle ht,P.price_cut ε (L.annular ht),h.first ht,h.exposure_cost.total]

end Face.Along
end Vacuum.Cap.Comparison
