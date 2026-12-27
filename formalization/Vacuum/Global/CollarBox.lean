module

public import Vacuum.Global.TimelikeComparison

/-!
# A past collar from finite compact boxes

A fresh box may be used at every marked point. The height vanishes
only on the cone. Inside a box, time and height increase along causal
arcs. No global uniformity, injective flow or graph is needed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient

variable {X I B : Type*} [TopologicalSpace X] [TopologicalSpace B]

structure CollarBox (M : Ambient X I) (a : X → B) (p : B) where
  K : Set B
  time : B → ℝ
  height : B → ℝ
  cap : ℝ
  width : ℝ
  compact : IsCompact K
  here : p ∈ K
  before : time p < cap
  zero : height p = 0
  width_pos : 0 < width
  tc : ContinuousOn time K
  hc : ContinuousOn height K
  safe : ∀ r ∈ K, time r < cap → height r < width → K ∈ 𝓝 r
  positive : ∀ x, a x ∈ K → 0 < height (a x)
  grows : ∀ (γ : ℝ → X) (s t : ℝ), s ≤ t →
    (∀ u ∈ Icc s t, M.CausalAt γ u) → (∀ u ∈ Icc s t, a (γ u) ∈ K) →
      time (a (γ s)) ≤ time (a (γ t)) ∧ height (a (γ s)) ≤ height (a (γ t))

namespace CollarBox

variable {M : Ambient X I} {a : X → B} {p : B} (D : M.CollarBox a p) {δ : ℝ}

def patch (δ : ℝ) := {q | q ∈ D.K ∧ D.time q < D.cap ∧ D.height q < δ}

theorem at_point (h : 0 < δ) : p ∈ D.patch δ :=
  ⟨D.here,D.before,D.zero.trans_lt h⟩

theorem opened (h : δ ≤ D.width) : IsOpen (D.patch δ) := by
  rw [isOpen_iff_mem_nhds]
  rintro q ⟨hk,ht,hh⟩
  have hq := D.safe q hk ht (hh.trans_le h)
  filter_upwards [hq,(D.tc.continuousAt hq).eventually (eventually_lt_nhds ht),
    (D.hc.continuousAt hq).eventually (eventually_lt_nhds hh)] with x h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

variable [T2Space B]

theorem link (ha : Continuous a) (hδ : δ ≤ D.width)
    {x y : X} (h : M.Link x y) (hy : a y ∈ D.patch δ) : a x ∈ D.patch δ := by
  induction h with
  | refl => exact hy
  | trans _ _ ih jk => exact ih (jk hy)
  | @segment γ s t hst hc =>
    let f := a ∘ γ
    have hfc : ContinuousOn f (Icc s t) :=
      fun u hu => (ha.continuousAt.comp (hc u hu).1).continuousWithinAt
    let bad := Icc s t ∩ f ⁻¹' (D.patch δ)ᶜ
    by_contra hs
    have hb : IsCompact bad := isCompact_Icc.of_isClosed_subset
      (hfc.preimage_isClosed_of_isClosed isClosed_Icc (D.opened hδ).isClosed_compl)
      inter_subset_left
    obtain ⟨u,hu,hmax⟩ := hb.exists_isMaxOn ⟨s,left_mem_Icc.mpr hst,hs⟩
      (f := id) continuousOn_id
    have ht : u < t := hu.1.2.lt_of_ne (fun h => hu.2 (h.symm ▸ hy))
    have hs' (v : ℝ) (hv : v ∈ Ioc u t) : f v ∈ D.K := by
      have h' : f v ∈ D.patch δ := by
        by_contra hn
        exact hv.1.not_ge (hmax (show v ∈ bad from ⟨⟨hu.1.1.trans hv.1.le,hv.2⟩,hn⟩))
      exact h'.1
    have hf : ContinuousAt f u := ha.continuousAt.comp (hc u hu.1).1
    have hk : f u ∈ D.K := D.compact.isClosed.mem_of_tendsto
      (hf.continuousWithinAt (s := Ioi u)) (eventually_of_mem (Ioc_mem_nhdsGT ht) hs')
    obtain ⟨ht',hh⟩ := D.grows γ u t ht.le (fun v hv => hc v ⟨hu.1.1.trans hv.1,hv.2⟩)
      fun v hv => hv.1.eq_or_lt.elim (fun he => he ▸ hk) fun hl => hs' v ⟨hl,hv.2⟩
    exact hu.2 ⟨hk,ht'.trans_lt hy.2.1,hh.trans_lt hy.2.2⟩

omit [T2Space B] in
theorem shrink {V : Set X}
    (hv : ∀ q, q ∈ D.K → q ∉ range a → ∃ W ∈ 𝓝 q, a ⁻¹' W ⊆ V) :
    ∃ δ, 0 < δ ∧ δ ≤ D.width ∧ a ⁻¹' D.patch δ ⊆ V := by
  let W := interior (a '' Vᶜ)ᶜ
  have he (q : B) (hq : q ∈ D.K) (hw : q ∉ W) : q ∈ range a := by
    by_contra hn
    obtain ⟨U,hU,hs⟩ := hv q hq hn
    apply hw
    rw [show W = interior (a '' Vᶜ)ᶜ from rfl,mem_interior_iff_mem_nhds]
    filter_upwards [hU] with p hp
    rintro ⟨x,hx,rfl⟩
    exact hx (hs hp)
  have hin : a ⁻¹' W ⊆ V := by
    intro x hx
    by_contra hn
    exact (interior_subset hx) ⟨x,hn,rfl⟩
  have hk := D.compact.inter_right (isOpen_interior (s := (a '' Vᶜ)ᶜ)).isClosed_compl
  by_cases hn : (D.K ∩ Wᶜ).Nonempty
  · obtain ⟨q,hq,hmin⟩ := hk.exists_isMinOn hn (D.hc.mono inter_subset_left)
    have hh : 0 < D.height q := by
      obtain ⟨x,rfl⟩ := he q hq.1 hq.2
      exact D.positive x hq.1
    refine ⟨min D.width (D.height q),lt_min D.width_pos hh,min_le_left _ _,?_⟩
    intro x hx
    apply hin
    by_contra hw
    exact (hx.2.2.trans_le (min_le_right _ _)).not_ge (hmin ⟨hx.1,hw⟩)
  exact ⟨D.width,D.width_pos,le_rfl,fun x hx => hin (by
    by_contra hw
    exact hn ⟨a x,hx.1,hw⟩)⟩

end CollarBox
end Vacuum.Global.Ambient
