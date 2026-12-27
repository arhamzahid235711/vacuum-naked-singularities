module

public import Vacuum.Global.OverlapLocal

/-!
# Uniqueness over a prescribed marking

Once the maps agree on a neighborhood of every marked point, they
agree on the full competitor. There is no connectedness assumption
or uniform lower bound on the size of the collar.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient

variable {X I Y J B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] {M : Ambient X I} {N : Ambient Y J}
    {φ ψ : OpenPartialHomeomorph X Y}

theorem LocalImage.germ_along [T2Space Y] (hD : N.SymbolsC1)
    (hf : M.LocalImage N φ) (hg : M.LocalImage N ψ)
    {S : Set X} (hS : IsPreconnected S) (hs : S ⊆ φ.source ∩ ψ.source)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) (h : φ =ᶠ[𝓝 x] ψ) : φ =ᶠ[𝓝 y] ψ := by
  let P (p : X) := φ =ᶠ[𝓝 p] ψ
  have hloc (p : X) (hp : p ∈ S) : ∀ᶠ q in 𝓝[S] p, P p ↔ P q := by
    by_cases he : P p
    · exact (he.eventually_nhds.filter_mono nhdsWithin_le_nhds).mono
        (fun _ hq => iff_of_true he hq)
    have hnot : ¬ ∃ᶠ q in 𝓝 p, P q := fun h' =>
      he (LocalImage.germ_closed hD hf hg (hs hp).1 (hs hp).2 h')
    exact ((not_frequently.mp hnot).filter_mono nhdsWithin_le_nhds).mono
      (fun _ hq => iff_of_false he hq)
  exact (hS.induction₂ (fun x y => P x ↔ P y) hloc
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hy).mp h

variable {a : X → B} {m : Set B} {V W : Set X}

omit [TopologicalSpace X] in
theorem Collared.inter (h : Collared a m V) (k : Collared a m W) :
    Collared a m (V ∩ W) := by
  intro b hb
  obtain ⟨U,hU,h₁⟩ := h _ hb
  obtain ⟨D,hD,h₂⟩ := k _ hb
  exact ⟨U ∩ D,inter_mem hU hD,fun _ hx => ⟨h₁ hx.1,h₂ hx.2⟩⟩

omit [TopologicalSpace X] in
theorem Collared.mono (h : Collared a m V) (hs : V ⊆ W) : Collared a m W := by
  intro b hb
  obtain ⟨U,hU,h₁⟩ := h _ hb
  exact ⟨U,hU,h₁.trans hs⟩

theorem Collared.toInterior (h : Collared a m V) (hc : Continuous a) :
    Collared a m (interior V) := by
  intro b hb
  obtain ⟨U,hU,h₁⟩ := h _ hb
  refine ⟨interior U,interior_mem_nhds.mpr hU,?_⟩
  exact interior_maximal ((preimage_mono interior_subset).trans h₁)
    (isOpen_interior.preimage hc)

/-- The assignment ξ is prescribed only near the marked boundary. -/
def Matches (a : X → B) (m : Set B) (ξ : X → Y) (f : X → Y) :=
  Collared a m {x | f x = ξ x}

theorem IsometricImage.unique [T2Space X] [SecondCountableTopology X] [T2Space Y]
    (hD : N.SymbolsC1) (hf : M.IsometricImage N φ) (hg : M.IsometricImage N ψ)
    (hc : Continuous a) (hp : M.PastEndpoints a m) {ξ : X → Y}
    (hφ : Matches a m ξ φ) (hψ : Matches a m ξ ψ) : (φ : X → Y) = ψ := by
  let V := {x | φ =ᶠ[𝓝 x] ψ}
  have hv : Collared a m V := by
    have hw : Collared a m {x | φ x = ψ x} :=
      (Collared.inter hφ hψ).mono fun _ hx => hx.1.trans hx.2.symm
    exact (hw.toInterior hc).mono fun _ hx => mem_interior_iff_mem_nhds.mp hx
  have hall : V = univ := by
    apply M.reaches_image hp hv
    intro σ hs hσ
    have ha : IsPreconnected (σ '' Icc (-1:ℝ) 0) :=
      isPreconnected_Icc.image σ (fun t ht => (hs.germ ht).1.continuousWithinAt)
    exact LocalImage.germ_along hD hf.localImage hg.localImage ha
      (fun x _ => ⟨hf.src x,hg.src x⟩)
      (mem_image_of_mem _ (left_mem_Icc.mpr (by norm_num)))
      (mem_image_of_mem _ (right_mem_Icc.mpr (by norm_num))) hσ
  funext x
  have he : φ =ᶠ[𝓝 x] ψ := show x ∈ V by rw [hall]; exact mem_univ _
  exact he.self_of_nhds

end Vacuum.Global.Ambient
