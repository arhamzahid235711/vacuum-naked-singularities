module

public import Vacuum.Global.SupportSelection

/-!
# From a local extension at a first missing point to a larger past set

Only events with missing past entirely contained in the extension
neighborhood are adjoined. Uniform localization makes this an open
past set. No causal convexity of the extension neighborhood itself
is required.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient.DiamondOrder

variable {X I Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {M : Ambient X I} (R : M.DiamondOrder)

def adjoin (V O : Set X) : Set X := {x | R.missing V x ⊆ O}

variable {R} {N : Ambient Y J} {U V O : Set X} {f₀ f g : X → Y}

theorem adjoin_open [T2Space X] (hk : ∀ q, IsCompact (R.missing V q)) (ho : IsOpen O) :
    IsOpen (R.adjoin V O) := by
  rw [isOpen_iff_mem_nhds]
  exact fun _ hx => localize hk ho hx

theorem adjoin_past (R : M.DiamondOrder) (V O : Set X) : R.Past (R.adjoin V O) := by
  intro x y hy hxy z hz
  exact hy ⟨R.trans hz.1 hxy,hz.2⟩

theorem Past.subset_adjoin (hp : R.Past V) (O : Set X) : V ⊆ R.adjoin V O :=
  fun _ hx _ hz => (hz.2 (hp _ _ hx hz.1)).elim

theorem Region.adjoin [T2Space X] (H : R.Region N U f₀ V f)
    (hk : ∀ q, IsCompact (R.missing V q))
    (ho : IsOpen O) (hg : M.LocalMapOn N g O) (he : EqOn f g (V ∩ O)) :
    ∃ k, R.Region N U f₀ (R.adjoin V O) k := by
  classical
  let k (x : X) := if x ∈ V then f x else g x
  have hv : EqOn k f V := fun _ hx => ite_eq_left hx
  have hw : EqOn k g O := by
    intro x hx
    by_cases h : x ∈ V
    · exact (hv h).trans (he ⟨h,hx⟩)
    exact ite_eq_right h
  refine ⟨k,adjoin_open hk ho,R.adjoin_past V O,
    H.contains.trans (H.past.subset_adjoin O),?_,?_⟩
  · exact fun x hx => (hv (H.contains hx)).trans (H.agrees hx)
  intro x hx
  by_cases h : x ∈ V
  · exact H.localMap.congr H.opened Subset.rfl hv.symm _ h
  exact hg.congr ho Subset.rfl hw.symm _ (hx ⟨R.contains (.refl x),h⟩)

theorem Largest.no_extension [T2Space X] (H : R.Largest N U f₀ V f)
    (hk : ∀ q, IsCompact (R.missing V q)) {r : X} (hr : R.First V r)
    (ho : IsOpen O) (hr' : r ∈ O) (hg : M.LocalMapOn N g O) (he : EqOn f g (V ∩ O)) :
    False := by
  obtain ⟨k,hk'⟩ := H.1.adjoin hk ho hg he
  exact hr.1 (H.2 _ _ hk' (show r ∈ R.adjoin V O from
    fun x hx => (hr.2 x hx).symm ▸ hr'))

end Vacuum.Global.Ambient.DiamondOrder
