module

public import Vacuum.Global.CauchyBarrier

/-!
# Continuation through every positive historical level

This theorem has a local analytic input. One must supply the reduced
fields, the open set of genuine solution germs, the conformal pair
identity on its closure at positive factor, and the local Cauchy
comparison for disks at such points. Neither a global causal
construction of the domain nor continuation across a zero of Θ
is assumed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace Vacuum.Global.Cylinder.Reduced
variable {W : Type*} [TopologicalSpace W] (R : Reduced W)

/-- Local comparison in an arbitrarily slightly enlarged backward
disk. At this stage all disks lie strictly in a positive-factor
neighborhood of a single event. -/
def DiskStep (G : Set (ℝ × W)) {z : ℝ × W} {B : ℝ} (e : R.TimeChart z B) : Prop :=
  ∀ O : Set R4, IsOpen O → speedDisk e.g ⊆ O →
    (∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v ∈ O, v 0 = 1 → e.Φ ((-r) • v) ∈ G) → z ∈ G

/-- A local input, with no assumption on added exterior data. G is
the open set where genuine identification has been established. -/
structure LocalComparison (G : Set (ℝ × W)) where
  B : ℝ
  nonneg : 0 ≤ B
  opened : IsOpen G
  initial : ∀ x ∈ interior R.K, (0,x) ∈ G
  pair : ∀ z ∈ full R.K, z ∈ closure G → 0 < R.Θ z → R.PairAt z
  step : ∀ z ∈ interior (full R.K), z ∈ closure G → 0 < R.Θ z →
    ∃ e : R.TimeChart z B, R.DiskStep G e

/-- The full history, including the physical part of the base. -/
def positive : Set (ℝ × W) := {z | z ∈ full R.K ∧ Positive R.Θ z}

/-- Physical open future of the base. -/
def future : Set (ℝ × W) := {z | z ∈ R.positive ∧ 0 < z.1}

namespace LocalComparison
variable {R} {G : Set (ℝ × W)} (H : R.LocalComparison G)
    {z : ℝ × W} {S C c : ℝ}
include H

/-- A least-time failure cannot occur even on the lateral level. -/
theorem comparison_level (hS : 0 ≤ S) (hs : ∀ z ∈ full R.K, R.s z ≤ S)
    (hC : S/R.d*H.B < C) (hc : 0 < c) :
    level R.K (weight C R.Θ) c ⊆ G := by
  by_contra hf
  obtain ⟨p,hp,hp'⟩ := not_subset.mp hf
  let V := level R.K (weight C R.Θ) c
  have hV : IsCompact V := level_compact R.compact (weight_cont R.cont)
  obtain ⟨q,⟨hq,hbad⟩,hmin⟩ := (hV.diff H.opened).exists_isMinOn
    (f := Prod.fst) ⟨p,hp,hp'⟩ continuous_fst.continuousOn
  have hgood {y : ℝ × W} (hy : y ∈ V) (ht : y.1 < q.1) : y ∈ G := by
    by_contra hn
    exact ht.not_ge (hmin (show y ∈ V \ G from ⟨hy,hn⟩))
  have hpos : Positive R.Θ q := positive_weight.mp
    (show Positive (weight C R.Θ) q from fun _ ha => hc.trans_le (hq.2 _ ha))
  have ht : 0 < q.1 := by
    refine hq.1.1.1.lt_of_ne ?_
    intro hz
    have hx : q.2 ∈ interior R.K :=
      (R.base _ hq.1.2).mp (hpos 0 (left_mem_Icc.mpr hq.1.1.1))
    have he := H.initial q.2 hx
    rw [hz] at he
    exact hbad he
  have htop : q ∈ closure G := by
    have htend : Tendsto (fun t : ℝ => (t,q.2)) (𝓝[<] q.1) (𝓝 q) :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto htend
    filter_upwards [Ico_mem_nhdsLT ht] with t he
    exact hgood (level_down hq ⟨he.1,he.2.le⟩) he.2
  have hhistory : R.history q := by
    intro t he
    refine H.pair _ (along hq.1 he) ?_ (hpos t he)
    rcases he.2.eq_or_lt with ht'|ht'
    · rw [ht']
      exact htop
    exact subset_closure (hgood (level_down hq he) ht')
  have hi := hhistory.in_full_interior hq.1 hpos ht
  obtain ⟨e,hstep⟩ := H.step q hi htop (hpos _ (right_mem_Icc.mpr ht.le))
  obtain ⟨O,ho,hsub,hd⟩ := e.disk hhistory hq ht hc H.nonneg hS (hs _ hq.1) hC
  apply hbad
  apply hstep O ho hsub
  filter_upwards [hd] with r hr v hv _
  exact hgood (hr v hv).1 (hr v hv).2

theorem comparison : R.positive ⊆ G := by
  obtain ⟨S,hS,hs⟩ := R.scalar_upper
  obtain ⟨C,hC⟩ := exists_gt (S/R.d*H.B)
  intro z hz
  have hp : Positive (weight C R.Θ) z := positive_weight.mpr hz.2
  obtain ⟨c,hc,he⟩ := (positive_iff (weight_cont R.cont)).mp hp
  exact H.comparison_level hS hs hC hc ⟨hz.1,he⟩

theorem history_pos (hz : z ∈ R.positive) : R.history z := by
  intro t ht
  exact H.pair _ (along hz.1 ht)
    (subset_closure (H.comparison ⟨along hz.1 ht,positive_down hz.2 ht⟩)) (hz.2 _ ht)

theorem future_open : IsOpen R.future := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hi := (H.history_pos hz.1).in_full_interior hz.1.1 hz.1.2 hz.2
  filter_upwards [mem_interior_iff_mem_nhds.mp hi,
    positive_nhds R.cont hz.1.2 hz.2.le,continuous_fst.continuousAt.tendsto.eventually
      (eventually_gt_nhds hz.2)] with y hy hp ht
  exact ⟨⟨hy,hp⟩,ht⟩

end LocalComparison
end Vacuum.Global.Cylinder.Reduced
