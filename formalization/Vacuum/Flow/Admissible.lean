module

public import Vacuum.Flow.Classical

/-!
# A single band for all sufficiently late affine clocks

Only the limiting endpoint margins and slope sign are required.
Uniform convergence of the joint derivatives controls the two
margins, the radial monotonicity and the angular distortion.
-/

@[expose] public section
noncomputable section
open Set Filter Topology

namespace Vacuum.Flow
open Band Clock

variable {ι : Type*} {X : Type} {l : Filter ι} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {K : Set X} {T : Set (ℝ × X)}
    {H : ι → ℝ × X → ℝ} {h : ℝ × X → ℝ}

theorem endpoints (hk : IsCompact K) (ht : cylinder K ⊆ T)
    (hD : Data l T 2 H h) (he : ∀ x ∈ K, h (0,x) < 0 ∧ 1 < h (1,x)) :
    ∀ᶠ i in l, ∀ x ∈ K, H i (0,x) ≤ 0 ∧ 1 ≤ H i (1,x) := by
  have hL := hD.restrict (g := fun x => (0,x)) (continuousOn_const.prodMk continuousOn_id)
    (fun _ hx => ht ⟨left_mem_Icc.mpr zero_le_one,hx⟩)
  have hR := hD.restrict (g := fun x => (1,x)) (continuousOn_const.prodMk continuousOn_id)
    (fun _ hx => ht ⟨right_mem_Icc.mpr zero_le_one,hx⟩)
  obtain ⟨m,hm,_,ha⟩ := (hL.post hk (φ := Neg.neg) (by fun_prop)).positive hk
    (fun _ hx => neg_pos.mpr (he _ hx).1)
  obtain ⟨n,hn,_,hb⟩ := (hR.post hk (φ := fun s => s-1) (by fun_prop)).positive hk
    (fun _ hx => sub_pos.mpr (he _ hx).2)
  filter_upwards [ha,hb] with i hi hi' x hx
  have hl : m ≤ -H i (0,x) := hi x hx
  have hr : n ≤ H i (1,x)-1 := hi' x hx
  constructor <;> linarith

theorem admissible (hk : IsCompact K) (hc : Convex ℝ K) (hT : IsCompact T)
    (ht : cylinder K ⊆ interior T) (hD : Data l T 2 H h)
    (he : ∀ x ∈ K, h (0,x) < 0 ∧ 1 < h (1,x))
    (hs : ∀ z ∈ cylinder K, 0 < fderiv ℝ h z (1,0)) :
    ∃ m M, Stable l K m M H h := by
  have hm := ht.trans interior_subset
  have hu := endpoints hk hm hD he
  obtain ⟨hr,ha⟩ := hD.classical hT
  have h₁ := hD.derivative hT
  have h₂ := h₁.derivative hT
  have hh : IsCompact (cylinder K) := isCompact_Icc.prod hk
  have hv := h₁.restrict (g := id) continuousOn_id hm
  obtain ⟨m,hpos,hb,hB⟩ :=
    (hv.post hh (φ := fun L : Clock.Row X => L (1,0)) (by fun_prop)).positive hh hs
  obtain ⟨M,_,hj,hJ⟩ := Band.range_bound hT h₁.values.1 h₁.values.2.2
  refine ⟨m,max 1 M,hk,⟨hc,hpos,le_max_left _ _,fun _ hx => (he _ hx).1.le,
    fun _ hx => (he _ hx).2.le,fun z hz => ?_,hb,
    fun z hz => (hj _ (hm hz)).trans (le_max_right _ _)⟩,?_,hD.values.2.2.mono hm,
    h₁.values.2.2.mono hm,h₂.values.2.2.mono hm⟩
  · simpa using hr _ (ht hz)
  filter_upwards [hu,ha,hB,hJ] with i hi hi' hb' hj'
  exact ⟨hc,hpos,le_max_left _ _,fun _ hx => (hi _ hx).1,fun _ hx => (hi _ hx).2,
    fun _ hz => by simpa using hi' _ (ht hz),hb',
    fun _ hz => (hj' _ (hm hz)).trans (le_max_right _ _)⟩

end Vacuum.Flow
