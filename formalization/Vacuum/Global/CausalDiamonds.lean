module

public import Vacuum.Global.CausalLink

/-!
# A compact-diamond endpoint for a trapped homothetic centre

The relation contains the actual causal pieces and has compact diamonds.
Only causality, transitivity and these compact sets are used. Global
closedness of the causal relation, a limit-curve theorem and strong
causality are not prerequisites.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global.Ambient
variable {X I Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y]

structure DiamondOrder (N : Ambient Y J) where
  rel : Y → Y → Prop
  contains : ∀ {p q}, N.Link p q → rel p q
  trans : ∀ {p q r}, rel p q → rel q r → rel p r
  antisymm : ∀ {p q}, rel p q → rel q p → p = q
  compact : ∀ p q, IsCompact {y | rel p y ∧ rel y q}

/-- Each later event of the centre corresponds to a smaller positive
scale. t₀ is an arbitrary fixed starting scale of the controlled tail. -/
def Centre (A : Ambient X I) (p : ℝ → X) (t₀ : ℝ) : Prop :=
  0 < t₀ ∧ ∀ s t : ℝ, 0 < s → s ≤ t → t ≤ t₀ → A.Link (p t) (p s)

variable {A : Ambient X I} {N : Ambient Y J} {φ : OpenPartialHomeomorph X Y}
  {p : ℝ → X} {t₀ : ℝ}

theorem IsometricImage.centre (H : A.IsometricImage N φ) (h : A.Centre p t₀) :
    N.Centre (φ ∘ p) t₀ :=
  ⟨h.1, fun _ _ hs hst ht => H.link (h.2 _ _ hs hst ht)⟩

namespace DiamondOrder
variable [T2Space Y] (R : N.DiamondOrder)
  {c : ℝ → Y} {q : Y}

theorem trapped (h : N.Centre c t₀) (hq : ∀ t ∈ Ioc (0 : ℝ) t₀, R.rel (c t) q) :
    ∃ r, Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 r) := by
  have htail {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) t₀) :
      ∀ᶠ s in 𝓝[>] (0 : ℝ), R.rel (c t) (c s) := by
    filter_upwards [Ioc_mem_nhdsGT ht.1] with s hs
    exact R.contains (h.2 s t hs.1 hs.2 ht.2)
  have h₀ : t₀ ∈ Ioc (0 : ℝ) t₀ := ⟨h.1,le_rfl⟩
  have hq' : ∀ᶠ s in 𝓝[>] (0 : ℝ), R.rel (c s) q :=
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT h.1)).mono hq
  have hu {r : Y} (hr : MapClusterPt r (𝓝[>] (0 : ℝ)) c) :
      ∀ t ∈ Ioc (0 : ℝ) t₀, R.rel (c t) r := by
    intro t ht
    exact ((R.compact (c t) q).isClosed.mem_of_mapClusterPt hr ((htail ht).and hq')).1
  have hle {r u : Y} (hr : MapClusterPt r (𝓝[>] (0 : ℝ)) c)
      (hs : MapClusterPt u (𝓝[>] (0 : ℝ)) c) : R.rel r u := by
    have he : ∀ᶠ s in 𝓝[>] (0 : ℝ), R.rel (c s) u :=
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT h.1)).mono (hu hs)
    exact ((R.compact (c t₀) u).isClosed.mem_of_mapClusterPt hr ((htail h₀).and he)).2
  have hk := R.compact (c t₀) q
  have hm := (htail h₀).and hq'
  obtain ⟨r,_,hr⟩ := hk.exists_mapClusterPt (u := c) (f := 𝓝[>] (0 : ℝ))
    (le_principal_iff.mpr (mem_map.mpr hm))
  refine ⟨r,hk.tendsto_nhds_of_unique_mapClusterPt hm ?_⟩
  intro u _ hs
  exact R.antisymm (hle hs hr) (hle hr hs)

/-- A fixed centre event has its causal future disjoint from the entire
past of q. This also excludes every smaller scale without an extraction
of a converging sequence. -/
theorem separate (H : A.IsometricImage N φ) (h : A.Centre p t₀)
    (hno : ¬ ∃ r, Tendsto (φ ∘ p) (𝓝[>] (0 : ℝ)) (𝓝 r)) (q : Y) :
    ∃ δ ∈ Ioc (0 : ℝ) t₀, ∀ x, R.rel (φ x) q → ¬ A.Link (p δ) x := by
  have hn : ¬ ∀ t ∈ Ioc (0 : ℝ) t₀, R.rel (φ (p t)) q :=
    fun hq => hno (R.trapped (H.centre h) hq)
  obtain ⟨δ,hδ,hbad⟩ := not_forall₂.mp hn
  exact ⟨δ,hδ,fun _ hx hlink => hbad (R.trans (R.contains (H.link hlink)) hx)⟩

end DiamondOrder
end Vacuum.Global.Ambient
