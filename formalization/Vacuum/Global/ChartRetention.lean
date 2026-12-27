module

public import Vacuum.Global.ChartControl
public import Vacuum.Global.ConstantDilation

/-!
# Simultaneous retention of a target chart and a derivative bound

A curve in a manifold need not be known in any single ambient chart.
Its associated matrix may have no regularity off that chart. The chord
estimates up to a proposed first failure use derivatives only before
the failure.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace Vacuum.Global

theorem short_chord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {b K : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hK : 0 ≤ K)
    (hc : ∀ s ∈ Icc (0 : ℝ) b, ContinuousAt f s)
    (hd : ∀ s ∈ Ico (0 : ℝ) b, ∃ v, HasDerivAt f v s ∧ ‖v‖ ≤ K) :
    ‖f b - f 0‖ ≤ K := by
  refine le_trans (chord_bound (f' := deriv f) hb.1
    (fun s hs => (hc s hs).continuousWithinAt) ?_ ?_) (mul_le_of_le_one_right hK hb.2)
  · intro s hs
    obtain ⟨v,hv,_⟩ := hd s hs
    exact hv.differentiableAt.hasDerivAt.hasDerivWithinAt
  intro s hs
  obtain ⟨v,hv,hb⟩ := hd s hs
  rwa [hv.deriv]

variable {Y : Type*} [TopologicalSpace Y]

/-- An image curve and a companion matrix on a parameter interval.
The local bounds for their coordinate derivatives are tested only on
the region where they have the desired bootstrap margins. -/
structure ChartPair (e : OpenPartialHomeomorph Y R4) (z : ℝ → Y) (J : ℝ → End4)
    (q : R4) (R B d m : ℝ) : Prop where
  chart : closedBall q R ⊆ e.target
  cont : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousAt z s
  matrix : ∀ s ∈ Icc (0 : ℝ) 1, z s ∈ e.source → ContinuousAt J s
  estimates : ∀ s ∈ Icc (0 : ℝ) 1, z s ∈ e.source →
    ‖e (z s) - q‖ ≤ R → ‖J s‖ ≤ B →
    (∃ v, HasDerivAt (e ∘ z) v s ∧ ‖v‖ ≤ d) ∧
    (∃ w, HasDerivAt J w s ∧ ‖w‖ ≤ m)

namespace ChartPair
variable {e : OpenPartialHomeomorph Y R4} {z : ℝ → Y} {J : ℝ → End4}
  {q : R4} {R B d m b : ℝ} (H : ChartPair e z J q R B d m)
include H

theorem at_stop [T2Space Y] (hb : b ∈ Ioc (0 : ℝ) 1)
    (h : ∀ s ∈ Ico (0 : ℝ) b, z s ∈ e.source ∧ ‖e (z s) - q‖ < R) :
    z b ∈ e.source := by
  have hclosed := ((isCompact_closedBall q R).image_of_continuousOn
    (e.symm.continuousOn.mono H.chart)).isClosed
  have he : z b ∈ e.symm '' closedBall q R := by
    apply hclosed.mem_of_tendsto ((H.cont _ (Ioc_subset_Icc_self hb)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio b)))
    filter_upwards [Ico_mem_nhdsLT hb.1] with s hs
    obtain ⟨hz,hb'⟩ := h _ hs
    exact ⟨e (z s),mem_closedBall.mpr (by rw [dist_eq_norm]; exact hb'.le),e.left_inv hz⟩
  obtain ⟨x,hx,hz⟩ := he
  rw [← hz]
  exact e.map_target (H.chart hx)

theorem changes (hb : b ∈ Icc (0 : ℝ) 1) (hd : 0 ≤ d) (hm : 0 ≤ m)
    (hs : z b ∈ e.source)
    (h : ∀ s ∈ Ico (0 : ℝ) b, z s ∈ e.source ∧ ‖e (z s) - q‖ < R ∧ ‖J s‖ < B) :
    ‖e (z b) - e (z 0)‖ ≤ d ∧ ‖J b - J 0‖ ≤ m := by
  have hi (s : ℝ) (h' : s ∈ Icc (0 : ℝ) b) : z s ∈ e.source := by
    rcases h'.2.eq_or_lt with rfl|hlt
    · exact hs
    exact (h _ ⟨h'.1,hlt⟩).1
  have ht : Icc (0 : ℝ) b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hb.2
  have hv (s : ℝ) (h' : s ∈ Ico (0 : ℝ) b) :=
    H.estimates s (ht (Ico_subset_Icc_self h')) (h s h').1 (h s h').2.1.le (h s h').2.2.le
  exact ⟨short_chord (f := e ∘ z) hb hd
      (fun s h' => (e.continuousAt (hi _ h')).comp (H.cont _ (ht h'))) (fun s h' => (hv s h').1),
    short_chord hb hm (fun s h' => H.matrix s (ht h') (hi _ h')) (fun s h' => (hv s h').2)⟩

theorem retain [T2Space Y] (hd : 0 ≤ d) (hm : 0 ≤ m)
    (hz : z 0 ∈ e.source) (hR : ‖e (z 0) - q‖ + d < R) (hB : ‖J 0‖ + m < B) :
    z 1 ∈ e.source ∧ ‖e (z 1) - q‖ < R ∧ ‖J 1‖ < B ∧
      ‖e (z 1) - e (z 0)‖ ≤ d := by
  let P (s : ℝ) := z s ∈ e.source ∧ ‖e (z s) - q‖ < R ∧ ‖J s‖ < B
  have h₀ : P 0 := ⟨hz,by linarith only [hd,hR],by linarith only [hm,hB]⟩
  have hop : ∀ s ≥ (0 : ℝ), P s ∨ 1 < s → ∀ᶠ u in 𝓝[Ici (0 : ℝ)] s, P u ∨ 1 < u := by
    intro s hs hp
    by_cases hs' : 1 < s
    · exact ((eventually_gt_nhds hs').filter_mono nhdsWithin_le_nhds).mono
        (fun _ hu => Or.inr hu)
    obtain ⟨hi,hr,hj⟩ := hp.resolve_right hs'
    have hsc : s ∈ Icc (0 : ℝ) 1 := ⟨hs,le_of_not_gt hs'⟩
    have hc := H.cont s hsc
    have he := ((e.continuousAt hi).comp hc).sub (continuousAt_const (y := q))
    have hm' : ContinuousAt (fun u => ‖J u‖) s := ContinuousAt.norm (f := J) (H.matrix s hsc hi)
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [hc.preimage_mem_nhds (e.open_source.mem_nhds hi),
      he.norm.tendsto.eventually (eventually_lt_nhds hr),
      hm'.tendsto.eventually (eventually_lt_nhds hj)] with u hu hv hw
    exact Or.inl ⟨hu,hv,hw⟩
  have hgood : ∀ s ∈ Icc (0 : ℝ) 1, P s := by
    intro s hs
    by_contra hn
    obtain ⟨u,hu,hbad,hbefore⟩ := first_failure (fun r => P r ∨ 1 < r)
      (Or.inl h₀) (fun h => hn (h.resolve_right (not_lt.mpr hs.2))) hs.1 hop
    have hu' : u ∈ Ioc (0 : ℝ) 1 := ⟨hu.1,hu.2.trans hs.2⟩
    have h : ∀ r ∈ Ico (0 : ℝ) u, P r := fun r hr =>
      (hbefore _ hr).resolve_right (not_lt.mpr (hr.2.le.trans hu'.2))
    have hi := H.at_stop hu' fun r hr => ⟨(h r hr).1,(h r hr).2.1⟩
    obtain ⟨hc,hj⟩ := H.changes (Ioc_subset_Icc_self hu') hd hm hi h
    apply hbad
    refine Or.inl ⟨hi,?_,?_⟩
    · linarith only [norm_sub_le_norm_sub_add_norm_sub (e (z u)) (e (z 0)) q,hc,hR]
    linarith only [norm_le_norm_sub_add (J u) (J 0),hj,hB]
  have h₁ := hgood 1 (right_mem_Icc.mpr zero_le_one)
  exact ⟨h₁.1,h₁.2.1,h₁.2.2,(H.changes (right_mem_Icc.mpr zero_le_one)
    hd hm h₁.1 (fun s hs => hgood s (Ico_subset_Icc_self hs))).1⟩

end ChartPair
end Vacuum.Global
