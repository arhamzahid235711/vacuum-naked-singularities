module

public import Vacuum.Global.BoundaryCone

/-!
# Actual compact boxes of a marked timelike chart
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace Vacuum.Global.Cone.Marked

variable {X B E : Type*} [TopologicalSpace X] [TopologicalSpace B]
  [NormedAddCommGroup E] {a : X → B} (P : Marked a E)
  {R h : ℝ} {p : E}

def crop (R h : ℝ) : Set B := P.chart '' block R h

theorem target (hs : block R h ⊆ P.chart.source) : P.crop R h ⊆ P.chart.target :=
  image_subset_iff.mpr fun _ hz => P.chart.map_source (hs hz)

theorem crop_coords (hs : block R h ⊆ P.chart.source) {q : B} (hq : q ∈ P.crop R h) :
    P.τ q ≤ h ∧ ‖P.x q‖ ≤ R := by
  obtain ⟨z,hz,rfl⟩ := hq
  rw [P.τ_at (hs hz),P.x_at (hs hz)]
  exact mem_block.mp hz

theorem interior_crop {q : B} (hq : q ∈ P.chart.target)
    (ht : P.t q < R) (hh : P.τ q < h) : P.crop R h ∈ 𝓝 q := by
  have hq' := P.chart.open_target.mem_nhds hq
  filter_upwards [hq',(P.τc.continuousAt hq').eventually (eventually_lt_nhds hh),
    (P.xc.norm.continuousAt hq').eventually
      (eventually_lt_nhds ((P.nonneg q).trans_lt ht))] with z hz h₁ h₂
  exact ⟨P.chart.symm z,mem_block.mpr ⟨h₁.le,h₂.le⟩,P.chart.right_inv hz⟩

variable [ProperSpace E]

theorem allowance (R : ℝ) : ∃ h > 0, block R h ⊆ P.chart.source :=
  block_inside P.chart.open_source R (fun _ _ => P.cone _)

def strip (hs : block R h ⊆ P.chart.source) (hp : ‖p‖ < R) (hh : 0 < h) :
    Strip a (P.chart (toCone p)) E where
  K := P.crop R h
  t := P.t
  x := P.x
  cap := R
  width := h
  compact := (compact_block R h).image_of_continuousOn (P.chart.continuousOn.mono hs)
  here := ⟨toCone p,mem_block.mpr ⟨hh.le,hp.le⟩,rfl⟩
  before := (P.marked p).trans_lt hp
  marked := (P.marked p).trans (congrArg norm (P.x_at (P.cone p))).symm
  width_pos := hh
  tc := P.tc.mono (P.target hs)
  xc := P.xc.mono (P.target hs)
  strict u hu := lt_add_of_pos_right _ (P.strict _ (P.target hs hu))
  nonneg q _ := P.nonneg _
  safe q hq ht hwidth := P.interior_crop (P.target hs hq) ht
    (by simpa only [t,add_sub_cancel_left] using hwidth)

omit [ProperSpace E] in
theorem foot (hs : block R h ⊆ P.chart.source) {q : B} (hq : q ∈ P.crop R h) :
    P.chart (toCone (P.x q)) ∈ P.crop R h := by
  obtain ⟨ht,hx⟩ := P.crop_coords hs hq
  exact ⟨toCone (P.x q),mem_block.mpr ⟨(P.τ_nonneg q).trans ht,hx⟩,rfl⟩

end Vacuum.Global.Cone.Marked
