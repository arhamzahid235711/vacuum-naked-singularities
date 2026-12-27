module

public import Vacuum.Global.CoordinateIsometry
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.Metrizable.Urysohn

/-!
# Timelike curves reaching indefinitely far into the past

No integral curve theorem for a complete auxiliary vector field is needed.
Use short timelike line segments in successive charts. At each event choose
a segment with a sufficiently large displacement in any compatible metric,
so the corners cannot accumulate at an interior endpoint. Each compact
time interval sees only finitely many corners.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace Vacuum.Global

/-- The ambient atlas. Its metric is C¹ in charts, with continuous
Christoffel symbols. There is no derivative bound on these symbols. -/
structure Ambient (Y J : Type*) [TopologicalSpace Y] where
  base : J → OpenPartialHomeomorph Y R4
  data : J → CoordinateData
  cover : ∀ y, ∃ j, y ∈ (base j).source
  regular : ∀ j x, x ∈ (base j).target → (data j).LeviAt x
  change : ∀ i j x, x ∈ (base i).source → x ∈ (base j).source →
    IsometryJet (data i) (data j) (base j ∘ (base i).symm) (base i x)

namespace CoordinateData

theorem timelike_smul {D : CoordinateData} {x u : R4} {c : ℝ}
    (hu : D.timelike x u) (hc : 0 < c) : D.timelike x (c • u) := by
  unfold timelike FutureTimelike
  simp only [map_smul, smul_eq_mul]
  exact ⟨mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hc hu.1),
    mul_neg_of_pos_of_neg hc hu.2⟩

theorem timelike_near {D : CoordinateData} {x u : R4}
    (h : D.RegularAt x) (hu : D.timelike x u) :
    ∀ᶠ z in 𝓝 x, D.timelike z u := by
  have hc := continuousAt_const (y := u) (x := x)
  have h₁ := (h.metric.clm_apply hc).clm_apply hc
  have h₂ := (h.metric.clm_apply h.time).clm_apply hc
  exact (h₁.tendsto.eventually (eventually_lt_nhds hu.1)).and
    (h₂.tendsto.eventually (eventually_lt_nhds hu.2))

end CoordinateData

namespace Ambient
variable {Y J : Type*} [TopologicalSpace Y] (N : Ambient Y J)

/-- One past step, parametrized in the future direction on [−1,0]. -/
def Straight (σ : ℝ → Y) : Prop :=
  ∃ j p u, σ = (fun t : ℝ => (N.base j).symm (p + t • u)) ∧
    ∀ t ∈ Icc (-1 : ℝ) 0, p + t • u ∈ (N.base j).target ∧
      (N.data j).timelike (p + t • u) u

/-- A continuous past half-curve, piecewise future timelike, with an
actual chart line on each unit interval. -/
def TimelikeChain (γ : ℝ → Y) : Prop :=
  ContinuousOn γ (Iic 0) ∧ ∀ n : ℕ, ∃ σ : ℝ → Y, N.Straight σ ∧
    ∀ t ∈ Icc (-1 : ℝ) 0, γ (t - n) = σ t

variable {N} {σ : ℝ → Y}

theorem Straight.germ (h : N.Straight σ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 0) :
    ContinuousAt σ t ∧ ∃ j u, σ t ∈ (N.base j).source ∧
      HasDerivAt (N.base j ∘ σ) u t ∧ (N.data j).timelike (N.base j (σ t)) u := by
  obtain ⟨j,p,u,rfl,hL⟩ := h
  obtain ⟨htg, hu⟩ := hL t ht
  have hd : HasDerivAt (fun s : ℝ => p + s • u) u t := by
    simpa using ((hasDerivAt_id' t).smul_const u).const_add p
  refine ⟨((N.base j).symm.continuousAt htg).comp
    (f := fun s : ℝ => p + s • u) hd.continuousAt, j, u, (N.base j).map_target htg, ?_, ?_⟩
  · apply hd.congr_of_eventuallyEq
    filter_upwards [hd.continuousAt.preimage_mem_nhds
      ((N.base j).open_target.mem_nhds htg)] with s hs
    exact (N.base j).right_inv hs
  · rw [(N.base j).right_inv htg]
    exact hu

theorem Straight.cont (h : N.Straight σ) : ContinuousOn σ (Icc (-1 : ℝ) 0) :=
  fun _ ht => (h.germ ht).1.continuousWithinAt

end Ambient

namespace Ambient
variable {Y J : Type*} [MetricSpace Y] (N : Ambient Y J)

/-- A positive lower bound on the available displacement persists near
each point. This is a local statement in an arbitrary compatible metric. -/
theorem displacement_near (y : Y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z in 𝓝 y,
      ∃ σ : ℝ → Y, N.Straight σ ∧ σ 0 = z ∧ δ < dist (σ (-1)) z := by
  obtain ⟨j,hj⟩ := N.cover y
  let e := N.base j
  let p := e y
  let D := N.data j
  let u := D.T p
  have hp : p ∈ e.target := e.map_source hj
  have hD : D.RegularAt p := (N.regular _ _ hp).toRegularAt
  have hu : D.timelike p u := ⟨hD.orient,hD.orient⟩
  have hne : u ≠ 0 := by
    intro hz
    have hn := hu.1
    rw [hz, map_zero] at hn
    exact lt_irrefl 0 hn
  obtain ⟨R,hR,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds hp)
    (CoordinateData.timelike_near hD hu))
  let c := (R/2) / (‖u‖ + 1)
  have hc : 0 < c := by unfold c; positivity
  let d := c • u
  have hd : ‖d‖ < R/2 := by
    rw [show d = c • u from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    unfold c
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  have hsmall {z : Y} (hz : dist (e z) p < R/2) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 0) :
      e z + t • d ∈ e.target ∧ D.timelike (e z + t • d) d := by
    have hnorm : ‖t • d‖ < R/2 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
        (abs_le.mpr ⟨ht.1, ht.2.trans zero_le_one⟩)) hd
    have hm : e z + t • d ∈ ball p R := by
      rw [mem_ball]
      have ht' : dist (e z + t • d) (e z) < R/2 := by
        rw [dist_eq_norm, add_sub_cancel_left]
        exact hnorm
      linarith only [dist_triangle (e z + t • d) (e z) p, ht', hz]
    exact ⟨(hb hm).1, CoordinateData.timelike_smul (hb hm).2 hc⟩
  let a (z : Y) := e.symm (e z + (-1 : ℝ) • d)
  have hcenter : dist (e y) p < R/2 := by rw [show e y = p from rfl, dist_self]; exact half_pos hR
  have htg := (hsmall hcenter (-1) ⟨le_rfl, by norm_num⟩).1
  have ha : a y ≠ y := by
    intro he
    have hm : e y + (-1 : ℝ) • d = e y := (e.right_inv htg).symm.trans (congrArg e he)
    have hz : d = 0 := by simpa using hm
    exact (smul_ne_zero hc.ne' hne) hz
  have hpos := dist_pos.mpr ha
  have hca : ContinuousAt a y :=
    (e.symm.continuousAt htg).comp (f := fun z => e z + (-1 : ℝ) • d)
      ((e.continuousAt hj).add continuousAt_const)
  have hlim : Tendsto (fun z => dist (a z) z) (𝓝 y) (𝓝 (dist (a y) y)) :=
    hca.tendsto.dist tendsto_id
  refine ⟨_,half_pos hpos,?_⟩
  filter_upwards [(e.continuousAt hj).preimage_mem_nhds (ball_mem_nhds p (half_pos hR)),
    e.open_source.mem_nhds hj, hlim.eventually (eventually_gt_nhds (half_lt_self hpos))]
    with z hz hzs hdist
  refine ⟨fun t => e.symm (e z + t • d), ⟨j, e z, d, rfl, hsmall hz⟩, ?_, hdist⟩
  simp only [zero_smul, add_zero, e.left_inv hzs]

end Ambient
end Vacuum.Global
