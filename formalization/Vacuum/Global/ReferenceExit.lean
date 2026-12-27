module

public import Vacuum.Global.CausalDiamonds
public import Vacuum.Global.ConformalBarrier
public import Vacuum.Global.GlobalExit

/-!
# Elimination of all first exits of a reference extension (MS-R3)

Compact diamonds separate a fixed event on the centre from the past of
the proposed exit. The remaining noncompact region has controlled
conformal geometry. First exits cannot capture any finite attached point.
The proof does not assume that one chart covers the limiting arc.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global.Ambient
variable {X I Y J B B' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace B']

/-- A continuous comparison of the spaces with their finite marks.
An attached point outside the original interior must map outside
the extension interior. -/
structure AttachedMap (a : X → B) (b : Y → B') (φ : OpenPartialHomeomorph X Y) where
  map : B → B'
  cont : Continuous map
  identity : ∀ x, map (a x) = b (φ x)
  outside : ∀ z, z ∉ range a → map z ∉ range b
  target : IsEmbedding b

/-- Compact exhaustion can fail only at the centre's causal future
or at a controlled conformal end. These are conditions on subsets of
the source, independent of extensions and of curves approaching exits. -/
structure EndRegions (A : Ambient X I) (a : X → B) (p : ℝ → X) (t₀ : ℝ) (T Ω : X → ℝ) : Prop where
  centre : A.Centre p t₀
  cover : ∀ δ ∈ Ioc (0 : ℝ) t₀, ∃ (K : Set B) (C M : ℝ), IsCompact K ∧
    ∀ x, ¬ A.Link (p δ) x → a x ∈ K ∨ A.Controlled T Ω C M x
  compact : ∀ δ ∈ Ioc (0 : ℝ) t₀, ∀ ε : ℝ, 0 < ε →
    ∃ K : Set B, IsCompact K ∧ ∀ x, ¬ A.Link (p δ) x → ε ≤ Ω x → a x ∈ K

variable {A : Ambient X I} {N : Ambient Y J} {φ : OpenPartialHomeomorph X Y}
  {a : X → B} {b : Y → B'} {σ : ℝ → Y} {t : ℝ} {p : ℝ → X} {t₀ : ℝ} {T Ω : X → ℝ}

theorem AttachedMap.escapes [T2Space B'] (H : AttachedMap a b φ)
    (hfull : φ.source = univ) (hc : ContinuousAt σ t) (hs : ∀ᶠ s in 𝓝[<] t, σ s ∈ φ.target)
    (hq : σ t ∉ φ.target) {K : Set B} (hk : IsCompact K) :
    ∀ᶠ s in 𝓝[<] t, a (φ.symm (σ s)) ∉ K := by
  have hq' : b (σ t) ∉ H.map '' K := by
    rintro ⟨z,_,he⟩
    by_cases hz : z ∈ range a
    · obtain ⟨x,rfl⟩ := hz
      have hx := H.target.injective ((H.identity x).symm.trans he)
      have hm : x ∈ φ.source := hfull.symm ▸ mem_univ _
      exact hq (hx ▸ φ.map_source hm)
    exact H.outside z hz ⟨σ t,he.symm⟩
  have hc' := H.target.continuous.continuousAt.comp hc
  have he := hc'.preimage_mem_nhds ((hk.image H.cont).isClosed.isOpen_compl.mem_nhds hq')
  filter_upwards [hs,mem_nhdsWithin_of_mem_nhds he] with s hst hst'
  intro hx
  exact hst' ⟨a (φ.symm (σ s)),hx,by rw [H.identity,φ.right_inv hst]; rfl⟩

/-- Locate the first failure along one closed timelike chart piece.
The endpoint may be exactly the joining endpoint of that piece. -/
theorem Straight.first_exit (h : N.Straight σ) {V : Set Y} (ho : IsOpen V)
    (ha : σ (-1) ∈ V) (hb : σ 0 ∉ V) :
    ∃ t ∈ Ioc (-1 : ℝ) 0, σ t ∉ V ∧ ∀ s ∈ Ico (-1 : ℝ) t, σ s ∈ V := by
  let P (s : ℝ) := σ s ∈ V ∨ 0 < s
  have hopen : ∀ t ≥ (-1 : ℝ), P t → ∀ᶠ s in 𝓝[Ici (-1 : ℝ)] t, P s := by
    intro t ht hg
    by_cases ht' : 0 < t
    · exact ((eventually_gt_nhds ht').filter_mono nhdsWithin_le_nhds).mono
        (fun _ hpos => Or.inr hpos)
    have hm := (h.germ ⟨ht,le_of_not_gt ht'⟩).1
    have hnear : ∀ᶠ s in 𝓝 t, σ s ∈ V :=
      hm.preimage_mem_nhds (ho.mem_nhds (hg.resolve_right ht'))
    exact (hnear.filter_mono nhdsWithin_le_nhds).mono (fun _ hi => Or.inl hi)
  have hbad : ¬ P 0 := fun hg => hb (hg.resolve_right (lt_irrefl _))
  obtain ⟨t,ht,hout,hbefore⟩ :=
    first_failure P (Or.inl ha) hbad (by norm_num) hopen
  exact ⟨t,ht,fun hg => hout (Or.inl hg),fun s hs =>
    (hbefore _ hs).resolve_right (not_lt.mpr (hs.2.le.trans ht.2))⟩

namespace EndRegions
variable [T2Space Y] [T2Space B'] (E : A.EndRegions a p t₀ T Ω)
  (H : A.IsometricImage N φ) (F : AttachedMap a b φ) (R : N.DiamondOrder)
  (hno : ¬ ∃ r, Tendsto (φ ∘ p) (𝓝[>] (0 : ℝ)) (𝓝 r))
include E H F R hno

/-- Timelike extension-arc version. We only require that the last portion
of the arc is causally below its terminal point. -/
theorem no_exit (he : N.ArcEndpoint σ t) (hs : ∀ᶠ s in 𝓝[<] t, σ s ∈ φ.target)
    (hp : ∀ᶠ s in 𝓝[<] t, R.rel (σ s) (σ t)) : σ t ∈ φ.target := by
  by_contra hq
  obtain ⟨δ,hδ,hsep⟩ := R.separate H E.centre hno (σ t)
  have havoid : ∀ᶠ s in 𝓝[<] t, ¬ A.Link (p δ) (φ.symm (σ s)) := by
    filter_upwards [hs,hp] with s hsm hsp
    exact hsep _ (by rw [φ.right_inv hsm]; exact hsp)
  obtain ⟨K,C,M,hk,hcover⟩ := E.cover _ hδ
  have hgeom : ∀ᶠ s in 𝓝[<] t, A.Controlled T Ω C M (φ.symm (σ s)) := by
    filter_upwards [havoid,F.escapes H.full he.1 hs hq hk] with s ha hk'
    exact (hcover _ ha).resolve_left hk'
  obtain ⟨ε,hε,hlow⟩ := H.barrier he hs hgeom
  obtain ⟨K',hk',hfin⟩ := E.compact _ hδ _ hε
  obtain ⟨s,⟨ha,hl⟩,hout⟩ := ((havoid.and hlow).and (F.escapes H.full he.1 hs hq hk')).exists
  exact hout (hfin _ ha hl)

theorem step (hs : N.Straight σ) (h₀ : σ (-1) ∈ φ.target) : σ 0 ∈ φ.target := by
  by_contra hbad
  obtain ⟨t,ht,hout,hall⟩ := hs.first_exit φ.open_target h₀ hbad
  have hprev : ∀ᶠ s in 𝓝[<] t, σ s ∈ φ.target :=
    (eventually_mem_set.mpr (Ico_mem_nhdsLT ht.1)).mono hall
  apply hout
  apply E.no_exit H F R hno (hs.endpoint (Ioc_subset_Icc_self ht)) hprev
  filter_upwards [Ico_mem_nhdsLT ht.1] with s hs'
  exact R.contains (hs.link hs'.1 hs'.2.le ht.2)

/-- **MS-R3, geometric implication.** A rough reference with these spatial
regions and a centre without an endpoint admits no proper isometric image
in the indicated extension class. -/
theorem surjective [SecondCountableTopology Y] {mark : Set B'}
    (hpast : N.PastEndpoints b mark) (hcollar : Collared b mark φ.target) :
    Function.Surjective φ := by
  have he := N.reaches_image hpast hcollar (fun _ => E.step H F R hno)
  intro y
  exact ⟨φ.symm y,φ.right_inv (he.symm ▸ mem_univ _)⟩

end EndRegions
end Vacuum.Global.Ambient
