module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Tactic.Linarith

/-!
# Chart control for physical trajectories (MS-5h)

The trajectory takes values in the ambient Hausdorff space. Coordinates
are used only until a possible first exit from the chart. An acceleration
bound there suffices for a uniform first-order approximation. No existence
or uniqueness theorem for an ODE at points outside the smooth image enters
the estimate.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace Vacuum.Global

/-- If a relatively open condition fails, it first fails at a point of
the closed interval. The good condition is only required to be open
relative to the half-line starting at the initial parameter. -/
theorem first_failure {a b : ℝ} (P : ℝ → Prop)
    (ha : P a) (hb : ¬ P b) (hab : a ≤ b)
    (ho : ∀ t ≥ a, P t → ∀ᶠ u in 𝓝[Ici a] t, P u) :
    ∃ t ∈ Ioc a b, ¬ P t ∧ ∀ u ∈ Ico a t, P u := by
  let good : Set ℝ := {t | t ∈ Ici a → P t}
  have hopen : IsOpen good := by
    apply isOpen_iff_mem_nhds.mpr
    intro t h
    by_cases hta : a ≤ t
    · exact eventually_nhdsWithin_iff.mp (ho t hta (h hta))
    · filter_upwards [eventually_lt_nhds (lt_of_not_ge hta)] with u hu
      exact fun h => (hu.not_ge h).elim
  have hcomp := (isCompact_Icc (a := a) (b := b)).inter_right hopen.isClosed_compl
  obtain ⟨t, ht⟩ := hcomp.exists_isLeast ⟨b, ⟨hab, le_rfl⟩, fun h => hb (h hab)⟩
  have hbad : ¬ P t := fun hg => ht.1.2 (fun _ => hg)
  have hta := ht.1.1.1
  have htb := ht.1.1.2
  refine ⟨t, ⟨hta.lt_of_ne ?_, htb⟩, hbad, ?_⟩
  · rintro rfl
    exact hbad ha
  · intro u hu
    by_contra hn
    exact hu.2.not_ge (ht.2 ⟨⟨hu.1, hu.2.le.trans htb⟩, fun h => hn (h hu.1)⟩)

variable {X E : Type*} [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

omit [NormedSpace ℝ E] in
/-- A continuous trajectory which remains in a compact subchart until
a positive time also belongs to the chart at that time. -/
theorem chart_at_limit_after (e : OpenPartialHomeomorph X E) (p : ℝ → X)
    (hc : ContinuousOn p (Ici 0)) {q : E} {R a t : ℝ} (ha : 0 ≤ a) (ht : a < t)
    (hR : closedBall q R ⊆ e.target)
    (h : ∀ u ∈ Ico a t, p u ∈ e.source ∧ ‖e (p u) - q‖ < R) :
    p t ∈ e.source ∧ ‖e (p t) - q‖ ≤ R := by
  have hlim : Tendsto p (𝓝[<] t) (𝓝 (p t)) :=
    ((continuousWithinAt_iff_continuousAt (Ici_mem_nhds (ha.trans_lt ht))).mp
      (hc t (ha.trans ht.le))).tendsto.mono_left nhdsWithin_le_nhds
  have hclosed := ((isCompact_closedBall q R).image_of_continuousOn
    (e.symm.continuousOn.mono hR)).isClosed
  have hm : p t ∈ e.symm '' closedBall q R := by
    apply hclosed.mem_of_tendsto hlim
    filter_upwards [Ico_mem_nhdsLT ht] with u hu
    obtain ⟨hs,hb⟩ := h u hu
    exact ⟨e (p u), mem_closedBall.mpr (by rw [dist_eq_norm]; exact hb.le), e.left_inv hs⟩
  obtain ⟨z, hz, he⟩ := hm
  rw [← he, e.right_inv (hR hz)]
  exact ⟨e.map_target (hR hz), by simpa [mem_closedBall, dist_eq_norm] using hz⟩

omit [ProperSpace E] in
/-- Right derivatives bounded until the endpoint give a chord estimate.
The value of the derivative at the last point is irrelevant. -/
theorem chord_bound {f f' : ℝ → E} {t M : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn f (Icc 0 t))
    (hd : ∀ u ∈ Ico 0 t, HasDerivWithinAt f (f' u) (Ici 0) u)
    (hb : ∀ u ∈ Ico 0 t, ‖f' u‖ ≤ M) :
    ‖f t - f 0‖ ≤ M * t := by
  simpa using norm_image_sub_le_of_norm_deriv_right_le_segment hc
    (fun u hu => (hd u hu).mono (Ici_subset_Ici.mpr hu.1)) hb t ⟨ht, le_rfl⟩


/-- A curve in an ambient space, with chart velocity and acceleration.
The equations only apply while the point belongs to the chart. The
quadratic acceleration estimate is imposed only in the smaller ball. -/
structure ChartTrajectory (e : OpenPartialHomeomorph X E) (q : E) (R C : ℝ)
    (p : ℝ → X) (v a : ℝ → E) : Prop where
  cont : ContinuousOn p (Ici 0)
  pos : ∀ t ≥ 0, p t ∈ e.source → HasDerivWithinAt (e ∘ p) (v t) (Ici 0) t
  vel : ∀ t ≥ 0, p t ∈ e.source → HasDerivWithinAt v (a t) (Ici 0) t
  acc : ∀ t ≥ 0, p t ∈ e.source → ‖e (p t) - q‖ ≤ R → ‖a t‖ ≤ C * ‖v t‖ ^ 2

namespace ChartTrajectory
variable {e : OpenPartialHomeomorph X E} {q w : E} {R C M ε d t : ℝ}
  {p : ℝ → X} {v a : ℝ → E}
  (h : ChartTrajectory e q R C p v a)

include h
omit [ProperSpace E] [T2Space X] in
theorem coord_cont (ht : ∀ u ∈ Icc 0 t, p u ∈ e.source) :
    ContinuousOn (e ∘ p) (Icc 0 t) :=
  e.continuousOn.comp (h.cont.mono Icc_subset_Ici_self) (fun u => ht u)

omit [ProperSpace E] [T2Space X] in
theorem vel_cont (ht : ∀ u ∈ Icc 0 t, p u ∈ e.source) :
    ContinuousOn v (Icc 0 t) :=
  fun u hu => (h.vel u hu.1 (ht u hu)).continuousWithinAt.mono Icc_subset_Ici_self

omit [ProperSpace E] [T2Space X] in
theorem speed_change (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hs : ∀ u ∈ Icc 0 t, p u ∈ e.source)
    (hg : ∀ u ∈ Ico 0 t, ‖e (p u) - q‖ < R ∧ ‖v u‖ < M) :
    ‖v t - v 0‖ ≤ C * M ^ 2 * t := by
  apply chord_bound (f' := a) ht (h.vel_cont hs)
    (fun u hu => h.vel u hu.1 (hs u (Ico_subset_Icc_self hu)))
  intro u hu
  have hbound := h.acc u hu.1 (hs u (Ico_subset_Icc_self hu)) (hg u hu).1.le
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hg u hu).2.le 2) hC)

omit [ProperSpace E] [T2Space X] in
theorem displacement (ht : 0 ≤ t)
    (hs : ∀ u ∈ Icc 0 t, p u ∈ e.source)
    (hv : ∀ u ∈ Ico 0 t, ‖v u‖ < M) :
    ‖e (p t) - e (p 0)‖ ≤ M * t :=
  chord_bound (f' := v) ht (h.coord_cont hs)
    (fun u hu => h.pos u hu.1 (hs u (Ico_subset_Icc_self hu)))
    (fun u hu => (hv u hu).le)

/-- The estimates controlling a segment of length at most d. The speed
bound is bootstrapped together with retention in the smaller ball. -/
theorem stays (hC : 0 ≤ C) (hM : 0 < M) (hR : closedBall q R ⊆ e.target)
    (hs : p 0 ∈ e.source) (hb : ‖e (p 0) - q‖ + M * d < R)
    (hv : ‖v 0‖ + C * M ^ 2 * d < M) (ht : t ∈ Icc 0 d) :
    p t ∈ e.source ∧ ‖e (p t) - q‖ < R ∧ ‖v t‖ < M := by
  let P (u : ℝ) := p u ∈ e.source ∧ ‖e (p u) - q‖ < R ∧ ‖v u‖ < M
  have hd := ht.1.trans ht.2
  have h0 : P 0 := ⟨hs,
    lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hM.le hd)) hb,
    lt_of_le_of_lt (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hC (sq_nonneg _)) hd)) hv⟩
  have hopen : ∀ u ≥ (0 : ℝ), P u → ∀ᶠ y in 𝓝[Ici 0] u, P y := by
    intro u hu hg
    have h1 := (h.cont u hu).preimage_mem_nhdsWithin (e.open_source.mem_nhds hg.1)
    have hx := ((h.pos u hu hg.1).continuousWithinAt.sub
      (continuousWithinAt_const (b := q))).norm
    have hy := (h.vel u hu hg.1).continuousWithinAt.norm
    filter_upwards [h1, hx.tendsto.eventually (eventually_lt_nhds hg.2.1),
        hy.tendsto.eventually (eventually_lt_nhds hg.2.2)] with y hys hyb hyv
    exact ⟨hys, hyb, hyv⟩
  by_contra hbad
  obtain ⟨u, hu, hno, hgood⟩ := first_failure P h0 hbad ht.1 hopen
  have he := chart_at_limit_after e p h.cont le_rfl hu.1 hR fun y hy =>
    ⟨(hgood y hy).1, (hgood y hy).2.1⟩
  have hall : ∀ y ∈ Icc 0 u, p y ∈ e.source := by
    intro y hy
    rcases hy.2.eq_or_lt with hEq|hLt
    · rw [hEq]
      exact he.1
    exact (hgood y ⟨hy.1, hLt⟩).1
  have hud := hu.2.trans ht.2
  have hdis := h.displacement hu.1.le hall fun y hy => (hgood y hy).2.2
  have hspd := h.speed_change hC hu.1.le hall fun y hy => (hgood y hy).2
  apply hno
  refine ⟨he.1, ?_, ?_⟩
  · have htri := norm_sub_le_norm_sub_add_norm_sub (e (p u)) (e (p 0)) q
    linarith only [hb, htri, hdis, mul_le_mul_of_nonneg_left hud hM.le]
  · have htri := norm_le_norm_sub_add (v u) (v 0)
    linarith only [hv, htri, hspd,
      mul_le_mul_of_nonneg_left hud (mul_nonneg hC (sq_nonneg M))]

/-- Uniform first-order approximation. A discrepancy of ε in initial
velocity and a further ε of change along the orbit cost at most 2 ε t.
The chart and speed restrictions needed for integration are conclusions. -/
theorem local_expansion (hC : 0 ≤ C) (hM : 0 < M) (hR : closedBall q R ⊆ e.target)
    (hs : p 0 ∈ e.source) (hb : ‖e (p 0) - q‖ + M * d < R)
    (hw : ‖w‖ + 2 * ε < M) (hv : ‖v 0 - w‖ ≤ ε)
    (ha : C * M ^ 2 * d ≤ ε) (ht : t ∈ Icc 0 d) :
    p t ∈ e.source ∧ ‖e (p t) - e (p 0)‖ ≤ M * t ∧
      ‖(e (p t) - t • w) - e (p 0)‖ ≤ 2 * ε * t := by
  have hv' : ‖v 0‖ + C * M ^ 2 * d < M := by
    linarith only [hw, hv, ha, norm_le_norm_sub_add (v 0) w]
  have hg := fun y (hy : y ∈ Icc 0 t) =>
    h.stays hC hM hR hs hb hv' (Icc_subset_Icc_right ht.2 hy)
  have hall := fun y (hy : y ∈ Icc 0 t) => (hg y hy).1
  have hslope : ∀ y ∈ Ico 0 t, ‖v y - w‖ ≤ 2 * ε := by
    intro y hy
    have hy' := hy.2.le
    have hyc := h.speed_change hC hy.1
      (fun u hu => hall u (Icc_subset_Icc_right hy' hu))
      (fun u hu => (hg u (Icc_subset_Icc_right hy' (Ico_subset_Icc_self hu))).2)
    have hyb := mul_le_mul_of_nonneg_left (hy'.trans ht.2) (mul_nonneg hC (sq_nonneg M))
    linarith only [hv, ha, hyb, hyc, norm_sub_le_norm_sub_add_norm_sub (v y) (v 0) w]
  refine ⟨hall t ⟨ht.1, le_rfl⟩, h.displacement ht.1 hall
    (fun u hu => (hg u (Ico_subset_Icc_self hu)).2.2), ?_⟩
  have hd : ∀ u ∈ Ico 0 t, HasDerivWithinAt
      ((e ∘ p) - fun y => y • w) (v u - w) (Ici 0) u := by
    intro u hu
    have hdw := (hasDerivAt_id' u).smul_const w
    rw [one_smul] at hdw
    exact (h.pos u hu.1 (hall u (Ico_subset_Icc_self hu))).sub hdw.hasDerivWithinAt
  have hc := (h.coord_cont hall).sub
    (continuousOn_id.smul (continuousOn_const (c := w)))
  simpa [Function.comp_def, Pi.sub_apply] using
    chord_bound (f' := fun u => v u - w) ht.1 hc hd hslope

end ChartTrajectory
end Vacuum.Global
