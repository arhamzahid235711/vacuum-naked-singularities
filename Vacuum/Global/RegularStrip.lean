module

public import Vacuum.Global.ODEGerm
public import Vacuum.Global.LengthAgreement

/-!
# Exact affine length up to a missing regular-strip endpoint

The ambient metric need only be C¹. Along the selected path we require
the physical symbols to be C¹ in neighborhoods, including at its initial
marked point in the extended chart. No such bound is imposed at the far
edge or off the path. All possible continuations have the same phase up
to the missing edge.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global.Ambient
variable {Y J : Type*} [TopologicalSpace Y] (N : Ambient Y J)

structure RegularStrip (i : J) where
  b : ℝ
  z : ℝ → R4
  v : ℝ → R4
  pos : 0 < b
  inside : ∀ t ∈ Ioo (0 : ℝ) b, z t ∈ (N.base i).target
  entrance : ContinuousWithinAt (fun t => (z t,v t)) (Ioi 0) 0
  regular : ∀ t ∈ Ico (0 : ℝ) b, ContDiffAt ℝ 1 (N.data i).Γ (z t)
  velocity : ∀ t ∈ Ioo (0 : ℝ) b, HasDerivAt z (v t) t
  acceleration : ∀ t ∈ Ioo (0 : ℝ) b,
    HasDerivAt v ((N.data i).acceleration (z t) (v t)) t

namespace RegularStrip
variable {N} {i : J} (R : N.RegularStrip i) {f : ℝ → Y}

def α (t : ℝ) := (R.z t,R.v t)
def curve := (N.base i).symm ∘ R.z

theorem deriv {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) R.b) :
    HasDerivAt R.α ((N.data i).spray (R.α t)) t :=
  (R.velocity _ ht).prodMk (R.acceleration _ ht)

theorem geodesic : N.OpenGeodesic (Ioo 0 R.b) R.curve :=
  of_coordinates isOpen_Ioo R.inside R.velocity R.acceleration

theorem represented : N.Reaches i (R.α 0) R.b := by
  refine ⟨R.pos,R.curve,⟨?_,?_⟩,R.geodesic⟩
  · filter_upwards [Ioo_mem_nhdsGT R.pos] with t ht
    exact (N.base i).map_target (R.inside _ ht)
  have he : Tendsto R.α (𝓝[>] 0) (𝓝 (R.α 0)) := R.entrance
  apply he.congr'
  filter_upwards [Ioo_mem_nhdsGT R.pos] with t ht
  exact (lift_phase isOpen_Ioo R.inside R.velocity ht).symm

/-- The entire position and velocity remain in the selected chart. -/
def Matches (f : ℝ → Y) (t : ℝ) : Prop :=
  f t ∈ (N.base i).source ∧ N.phase i f t = R.α t

theorem initial_match (h₀ : N.Starts i (R.α 0) f)
    (h : N.OpenGeodesic (Ioo 0 R.b) f) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), R.Matches f t := by
  apply Filter.Eventually.and h₀.1
  refine ode_germ_of_limit (F := (N.data i).spray) ?_ h₀.2 R.entrance ?_ ?_
  · exact CoordinateData.spray_regular (R.regular 0 (left_mem_Ico.mpr R.pos)) _
  · filter_upwards [Ioo_mem_nhdsGT R.pos,h₀.1] with t ht hi
    exact h.phase_deriv ht hi
  filter_upwards [Ioo_mem_nhdsGT R.pos] with t ht
  exact R.deriv ht

theorem eq_curve {t : ℝ} (hm : R.Matches f t) : f t = R.curve t := by
  have hz : N.base i (f t) = R.z t := congrArg Prod.fst hm.2
  rw [curve,Function.comp_apply,← hz,(N.base i).left_inv hm.1]

theorem matches_open {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) R.b)
    (hf : N.OpenGeodesic (Ioo 0 R.b) f) (hm : R.Matches f t) :
    ∀ᶠ u in 𝓝[Ioo 0 R.b] t, R.Matches f u := by
  have hn : ∀ᶠ u in 𝓝[Ioo 0 R.b] t, f u ∈ (N.base i).source :=
    mem_nhdsWithin_of_mem_nhds ((hf.cont _ ht).preimage_mem_nhds
      ((N.base i).open_source.mem_nhds hm.1))
  apply Filter.Eventually.and hn
  refine ode_germ isPreconnected_Ioo ht (F := (N.data i).spray) ?_ hm.2 ?_ ?_
  · rw [hm.2]
    exact CoordinateData.spray_regular (R.regular _ (Ioo_subset_Ico_self ht)) _
  · filter_upwards [eventually_mem_nhdsWithin,hn] with u hu hi
    exact (hf.phase_deriv hu hi).hasDerivWithinAt
  filter_upwards [eventually_mem_nhdsWithin] with u hu
  exact (R.deriv hu).hasDerivWithinAt

theorem matches_closed [T2Space Y] {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) R.b)
    (hf : N.OpenGeodesic (Ioo 0 R.b) f)
    (hm : ∃ᶠ u in 𝓝[Ioo 0 R.b] t, R.Matches f u) : R.Matches f t := by
  have he : f t = R.curve t := tendsto_nhds_unique_of_frequently_eq
    ((hf.cont _ ht).continuousWithinAt.tendsto)
    ((R.geodesic.cont _ ht).continuousWithinAt.tendsto)
    (hm.mono fun _ hu => R.eq_curve hu)
  have hi : f t ∈ (N.base i).source :=
    he.symm ▸ (N.base i).map_target (R.inside _ ht)
  exact ⟨hi,tendsto_nhds_unique_of_frequently_eq
    (hf.phase_deriv ht hi).continuousAt.continuousWithinAt.tendsto
    (R.deriv ht).continuousAt.continuousWithinAt.tendsto
    (hm.mono fun _ hu => hu.2)⟩

theorem uniqueness [T2Space Y] (h₀ : N.Starts i (R.α 0) f)
    (h : N.OpenGeodesic (Ioo 0 R.b) f) : EqOn f R.curve (Ioo 0 R.b) := by
  obtain ⟨s,hs,hms⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT R.pos)
    (R.initial_match h₀ h)).exists
  intro t ht
  apply R.eq_curve
  refine (interval_iff isPreconnected_Ioo (P := R.Matches f) ?_ hs ht).mp hms
  intro u hu
  by_cases hm : R.Matches f u
  · exact (R.matches_open hu h hm).mono fun _ he => iff_of_true hm he
  have hn : ∀ᶠ v in 𝓝[Ioo 0 R.b] u, ¬ R.Matches f v :=
    not_frequently.mp (fun he => hm (R.matches_closed hu h he))
  exact hn.mono fun _ he => iff_of_false hm he

def Missing : Prop := ¬ ∃ y, Tendsto R.curve (𝓝[<] R.b) (𝓝 y)

/-- The maximal physical affine length equals the actual strip duration,
even if the rest of the ambient chart collection is rough. -/
theorem length_exact [T2Space Y] (hm : R.Missing) :
    N.length i (R.α 0) = ENNReal.ofReal R.b := by
  apply le_antisymm _ R.represented.le_length
  apply length_le
  rintro a ⟨_,f,h₀,hf⟩
  by_contra! hlt
  have hg : N.OpenGeodesic (Ioo 0 R.b) f := by
    have hsub : Ioo (0 : ℝ) R.b ⊆ Ioo 0 a := Ioo_subset_Ioo_right hlt.le
    exact ⟨fun t ht => hf.cont t (hsub ht),fun j t ht => hf.diff j t (hsub ht),
      fun j t ht => hf.vel j t (hsub ht)⟩
  have hc := hf.cont _ (show R.b ∈ Ioo (0 : ℝ) a from ⟨R.pos,hlt⟩)
  apply hm
  refine ⟨f R.b,hc.continuousWithinAt.tendsto.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT R.pos] with t ht
  exact R.uniqueness h₀ hg ht

end RegularStrip
end Vacuum.Global.Ambient
