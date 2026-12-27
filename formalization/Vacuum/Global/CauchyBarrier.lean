module

public import Vacuum.Global.WiderDisk

/-!
# A strict local domain of dependence at a positive level

At a candidate first bad event, the preceding authentic history gives
the sign of the clock. The conformal pair identity gives the full
causal slope estimate. The enlarged backward disk then stays inside
the same compact historical level and strictly before the event.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace Vacuum.Global.Cylinder
namespace Reduced
variable {W : Type*} [TopologicalSpace W] (R : Reduced W)

/-- Local coordinates centred at an event, using τ in the first slot.
The only geometric estimate is a uniform upper bound on −g(U,v) for
normalized causal velocities v, where U denotes the vertical field.
Coordinate changes and the spatial frame may depend on the event. -/
structure TimeChart (z : ℝ × W) (B : ℝ) where
  Φ : R4 → ℝ × W
  centre : Φ 0 = z
  cont : ContinuousAt Φ 0
  time : HasFDerivAt (Prod.fst ∘ Φ) timeProjection 0
  g : Bilinear4
  U : R4
  Y : R4
  pair : FactorPair g U Y (R.Θ z) (R.s z)
  slope : g U Y = R.F z
  factor : HasFDerivAt (R.Θ ∘ Φ) (g Y) 0
  compact : IsCompact (speedDisk g)
  future : ∀ v ∈ speedDisk g, g U v < 0
  bound : ∀ v ∈ speedDisk g, -g U v ≤ B

namespace TimeChart
variable {R} {z : ℝ × W} {B S C c : ℝ} (e : R.TimeChart z B)

include e in
theorem pairAt : R.PairAt z := ⟨e.g,e.U,e.Y,e.pair,e.slope⟩

theorem slope_bound (h : R.history z) (hz : z ∈ full R.K)
    (hp : Positive R.Θ z) (hB : 0 ≤ B) (hS : 0 ≤ S) (hs : R.s z ≤ S)
    {v : R4} (hv : v ∈ speedDisk e.g) :
    e.g e.Y v ≤ (S/R.d*B)*R.Θ z := by
  have ht := right_mem_Icc.mpr hz.1.1
  have hneg : R.F z < 0 := h.sign hz hp _ ht
  exact e.pair.estimate (hp _ ht).le R.margin.positive hS hB hs
    (e.slope.trans_le hneg.le) (by rw [e.slope]; exact h.gap hz hp)
    hv.2 (e.future v hv) (e.bound v hv)

theorem strict (h : R.history z) (hz : z ∈ full R.K)
    (hp : Positive R.Θ z) (hB : 0 ≤ B) (hS : 0 ≤ S) (hs : R.s z ≤ S)
    (hC : S/R.d * B < C) {v : R4} (hv : v ∈ speedDisk e.g) :
    fderiv ℝ (weight C R.Θ ∘ e.Φ) 0 v < 0 := by
  rw [(weight_derivative (C := C) e.time e.factor).fderiv,e.centre]
  change exp (-C*z.1) * e.g e.Y v + R.Θ z *
    (exp (-C*z.1) * (-C * v 0)) < 0
  rw [hv.1]
  have hlt := (e.slope_bound h hz hp hB hS hs hv).trans_lt
    (mul_lt_mul_of_pos_right hC (show 0 < R.Θ z from hp _ (right_mem_Icc.mpr hz.1.1)))
  linarith only [mul_lt_mul_of_pos_left hlt (exp_pos (-C*z.1))]

theorem earlier {v : R4} (hv : v ∈ speedDisk e.g) :
    fderiv ℝ (Prod.fst ∘ e.Φ) 0 v = 1 := by
  rw [e.time.fderiv]
  exact hv.1

/-- The disk includes a uniform open enlargement of the causal
velocities, even when the event is on the lateral boundary of the
positive compact level. -/
theorem disk (h : R.history z) (hz : z ∈ level R.K (weight C R.Θ) c) (ht : 0 < z.1)
    (hc : 0 < c) (hB : 0 ≤ B) (hS : 0 ≤ S) (hs : R.s z ≤ S) (hC : S/R.d*B < C) :
    ∃ O : Set R4, IsOpen O ∧ speedDisk e.g ⊆ O ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v ∈ O, e.Φ ((-r) • v) ∈ level R.K (weight C R.Θ) c ∧
        (e.Φ ((-r) • v)).1 < z.1 := by
  have hd := R.margin.positive
  have hC' : 0 ≤ C := (show 0 ≤ S/R.d*B by positivity).trans hC.le
  have hp : Positive R.Θ z :=
    positive_weight.mp (show Positive (weight C R.Θ) z from fun _ ha => hc.trans_le (hz.2 _ ha))
  have hm := e.cont.tendsto
  rw [e.centre] at hm
  obtain ⟨O,ho,hsub,hpast⟩ := wider_disk
    (P := fun x => e.Φ x ∈ level R.K (weight C R.Θ) c) e.compact
    (weight_derivative (C := C) e.time e.factor).differentiableAt.hasFDerivAt
    (fun _ hv => e.strict h hz.1 hp hB hS hs hC hv) (by
      filter_upwards [hm.eventually (h.level_near hc hC' hz ht)] with y hy
      intro he
      rw [Function.comp_apply,Function.comp_apply,e.centre] at he
      exact hy ((level_value hz).trans he.le))
  obtain ⟨V,hv,hsub',htime⟩ := wider_disk
    (P := fun x => (e.Φ x).1 < z.1) e.compact
    e.time.neg (by
      intro v he
      change -v 0 < 0
      rw [he.1]
      norm_num) (by
        filter_upwards with x hx
        simpa [e.centre] using hx)
  refine ⟨O ∩ V, ho.inter hv, subset_inter hsub hsub', ?_⟩
  filter_upwards [hpast,htime] with r hr hr' v he
  exact ⟨hr v he.1,hr' v he.2⟩

end TimeChart
end Reduced
end Vacuum.Global.Cylinder
