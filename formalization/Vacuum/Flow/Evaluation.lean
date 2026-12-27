module

public import Vacuum.Flow.Pull

/-!
# The metric and its two jets evaluated on the congruence
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow

universe u
variable {ι : Type*} {l : Filter ι} {X Y E V : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} {S : Set X} {U : Set Y}
    {F G : ι → ℝ → X → E} {f g : ℝ → X → E} {n : ℕ}


open Band
variable {K : Set X} {S : Set Y} {T : Set (ℝ × X)} {σ r A : ℝ}
    {f : ℝ × X → E} {F : ι → ℝ × X → E}
    {u : ℝ × X → ℝ × Y} {U : ι → ℝ × X → ℝ × Y}
    {g : ℝ × Y → V} {G : ι → ℝ × Y → V}

theorem comp_germ {z : ℝ × X}
    (hu : ContDiffAt ℝ 1 u z) (hg : ContDiffAt ℝ 1 g (u z)) :
    (fun w => (fderiv ℝ g (u w)).comp (fderiv ℝ u w)) =ᶠ[𝓝 z] fderiv ℝ (g ∘ u) := by
  filter_upwards [hu.eventually (by simp),hu.continuousAt.eventually
    (hg.eventually (by simp))] with w hd he
  exact (fderiv_comp _ (he.differentiableAt (by simp)) (hd.differentiableAt (by simp))).symm

theorem sliced_patch [NeBot l] (h : Patch l S 0 σ (fun _ _ => r) (fun _ => r) G g)
    (k : Patch l K 0 σ (fun _ _ => r) (fun _ => r) U u)
    (hu : Sliced K S u) (hU : ∀ᶠ i in l, Sliced K S (U i)) :
    Patch l K 0 σ (fun _ _ => r) (fun _ => r) (fun i => G i ∘ U i) (g ∘ u) := by
  obtain ⟨R,hR⟩ := h.estimates
  obtain ⟨S',hs⟩ := k.estimates
  obtain ⟨_,hv⟩ := hR.values_limit
  obtain ⟨_,hw⟩ := hs.values_limit
  obtain ⟨_,hg⟩ := sliced_limit hR.gradient hs hu hU
  let φ := fun p : ((ℝ × Y) →L[ℝ] V) × ((ℝ × X) →L[ℝ] ℝ × Y) => p.1.comp p.2
  have hd : ContDiff ℝ 1 φ := contDiff_fst.clm_comp contDiff_snd
  obtain ⟨B,hb⟩ := (hg.pair hs.gradient).post (φ := φ) (fun _ _ => hd.contDiffAt)
  refine ⟨fun z hz => (h.regular _ (hu.maps hz)).comp z (k.regular z hz),
    B,hs.cut,hs.cuts,fun z hz => (hR.ref _ (hu.maps hz)).comp z (hs.ref z hz),
    ?_,?_,hb.congr ?_ ?_⟩
  · filter_upwards [hU,hR.smooth,hs.smooth] with i hi ha hc z hz
    exact (ha _ (hi.maps hz)).comp z (hc _ hz)
  · exact fun _ _ => (Clock.compose (isCompact_Icc.prod hv.compact)
      hv.ref.cont hv.uniform hw.uniform hu.maps (hU.mono fun _ hi => hi.maps)).mono
      fun _ hz => hz.1
  · exact fun z hz => comp_germ (k.regular _ hz) (h.regular _ (hu.maps hz))
  · filter_upwards [hU,hR.smooth,hs.smooth] with i hi ha hc z hz
    exact comp_germ (hc _ hz) (ha _ (hi.maps hz))

end Vacuum.Flow
