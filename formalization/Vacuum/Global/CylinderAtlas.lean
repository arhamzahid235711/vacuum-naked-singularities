module

public import Vacuum.Global.CylinderPatch

/-!
# All-direction completeness for the positive-cylinder future

Finite charts are extracted by compactness of the reduced closure.
All physical edge conditions are proved from the local comparison and
the actual chart identification at retained events. With the base
included the resulting slab instead applies to a final geodesic tail
in a larger, joined spacetime.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace Vacuum.Global.Cylinder.Reduced
open PhysicalAtlas

variable {X P I W : Type*} [TopologicalSpace X] [TopologicalSpace P]
    [TopologicalSpace W] [T2Space W] [RegularSpace W]
    {R : Reduced W} {A : PhysicalAtlas X P I} {G : Set (ℝ × W)}
    {J : Marking X W}

/-- Reduced charts exist near all of the retained compact closure.
The individual charts need only agree with the physical solution
at retained events, where Θ>0. -/
def Charts (R : Reduced W) (A : PhysicalAtlas X P I) (J : Marking X W) : Prop :=
  ∀ z ∈ closure R.future, ∃ e : R.Patch A J, z ∈ e.e.source

namespace LocalComparison
variable (H : R.LocalComparison G) (E : R.Charts A J)
include H E

theorem finite_charts :
    ∃ L : Set (SlabChart A), L.Finite ∧
      ∀ z ∈ closure R.future, z ∈ R.retained J →
        ∃ c ∈ L, c.Covers J.T J.Ω (fun x => J.T x + J.δ) (J.send z) := by
  apply (closure_compact R).induction_on
    (p := fun U => ∃ L : Set (SlabChart A), L.Finite ∧
      ∀ z ∈ U, z ∈ R.retained J →
        ∃ c ∈ L, c.Covers J.T J.Ω (fun x => J.T x + J.δ) (J.send z))
  · exact ⟨∅,finite_empty,fun _ h => h.elim⟩
  · intro U V hUV h
    obtain ⟨L,hL,he⟩ := h
    exact ⟨L,hL,fun z hz => he z (hUV hz)⟩
  · rintro U V ⟨L,hL,he⟩ ⟨L',hL',he'⟩
    refine ⟨L ∪ L',hL.union hL',?_⟩
    intro z hz hp
    rcases hz with hu|hv
    · obtain ⟨c,hc,hp'⟩ := he z hu hp
      exact ⟨c,Or.inl hc,hp'⟩
    obtain ⟨c,hc,hp'⟩ := he' z hv hp
    exact ⟨c,Or.inr hc,hp'⟩
  intro z hz
  obtain ⟨e,he⟩ := E z hz
  obtain ⟨V,hV,hc,hsub⟩ := exists_mem_nhds_isClosed_subset (e.e.open_source.mem_nhds he)
  let K := V ∩ closure R.future
  have hK : IsCompact K := (closure_compact R).inter_left hc
  have he' : K ⊆ e.e.source := fun _ hy => hsub hy.1
  have hs : K ⊆ closure R.future := inter_subset_right
  let c := e.chart H hK he' hs
  exact ⟨K,inter_mem (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin, {c},finite_singleton _,
    fun _ hy hp => ⟨c,mem_singleton _,e.covers H hK he' hs hy hp⟩⟩

theorem slab : ∃ L : Slab A, ∀ z ∈ R.retained J, L.covers (J.send z) := by
  obtain ⟨L,hL,he⟩ := H.finite_charts E
  exact ⟨⟨J.T,J.Ω,fun x => J.T x + J.δ,L,hL⟩,
    fun z hz => he z (positive_subset_closure_future hz.1) hz⟩

theorem nc [T2Space P] (hA : ∀ x, ∃ z ∈ R.retained J, J.send z = x) : A.NC := by
  obtain ⟨L,hL⟩ := H.slab E
  apply L.nc
  intro x
  obtain ⟨z,hz,rfl⟩ := hA x
  exact hL z hz

theorem future_nc [T2Space P] (hδ : J.δ = 0)
    (hA : ∀ x, ∃ z ∈ R.future, J.send z = x) : A.NC := by
  apply H.nc E
  intro x
  obtain ⟨z,hz,rfl⟩ := hA x
  exact ⟨z,⟨hz.1,by simpa [hδ] using hz.2⟩,rfl⟩

end LocalComparison
end Vacuum.Global.Cylinder.Reduced
