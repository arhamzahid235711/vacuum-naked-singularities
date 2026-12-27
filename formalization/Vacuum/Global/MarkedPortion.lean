module

public import Vacuum.Global.TimeTrim

/-!
# Lower compact portions of the joined development

One compact parameter space suffices for each portion. The regular
charts are required only at times strictly above the vertex. Their
compact images can contain the marked boundary and conformal infinity.
Every remaining point must be identified with an actual event of the
open development, including seam points and joining cuts.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.PhysicalAtlas

variable {X P I Y : Type*} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Y]

/-- A compact completion K within the chosen parameter space. Its
time extends continuously to the vertex. The two defining functions
are only used away from that vertex. -/
structure Portion (X Y : Type*) [TopologicalSpace Y] where
  K : Set Y
  compact : IsCompact K
  time : Y → ℝ
  cont : ContinuousOn time K
  first : ℝ
  Ω : Y → ℝ
  m : Y → ℝ
  send : Y → X
  T : X → ℝ
  factor : X → ℝ
  past : X → ℝ

namespace Portion
variable (R : Portion X Y) (A : PhysicalAtlas X P I)

def events : Set Y :=
  {z | z ∈ R.K ∧ R.first < R.time z ∧ 0 < R.Ω z ∧ 0 < R.m z}

/-- A compact chart can cover only a relative neighborhood of the
marked parameter region. The same labeling map is used for membership
and for recovering every possible limiting coordinate in the patch. -/
structure Patch where
  i : I
  L : CompactRegion
  point : R4 → Y
  range : ∀ u ∈ L.K, point u ∈ R.K ∧ R.first < R.time (point u)
  time : ∀ u ∈ L.K, L.T u = R.time (point u)
  factor : ∀ u ∈ L.K, L.Ω u = R.Ω (point u)
  past : ∀ u ∈ L.K, L.m u = R.m (point u)
  edge : ∀ u ∈ L.K, L.m u = 0 → Nonempty (L.NullEdge u)
  active : ∀ u ∈ L.K, point u ∈ R.events →
    R.send (point u) ∈ (A.base i).source ∧ A.base i (R.send (point u)) = u ∧
      (∀ᶠ x in 𝓝 u, L.D.g x = L.Ω x ^ 2 • (A.data i).g x) ∧
      L.D.g u (L.D.T u) ((A.data i).T u) < 0 ∧
      R.T =ᶠ[𝓝 (R.send (point u))] L.T ∘ A.base i ∧
      R.factor =ᶠ[𝓝 (R.send (point u))] L.Ω ∘ A.base i ∧
      R.past =ᶠ[𝓝 (R.send (point u))] L.m ∘ A.base i

/-- Patch availability up to every physical and compactified face,
apart from the vertex itself. -/
def Regular : Prop :=
  ∀ z ∈ R.K, R.first < R.time z → ∃ e : R.Patch A, e.point '' e.L.K ∈ 𝓝[R.K] z

namespace Patch
variable {R A} (e : R.Patch A)

def chart : SlabChart A where
  i := e.i
  L := e.L
  physical := by
    intro u hu hΩ hm
    have he : e.point u ∈ R.events := ⟨(e.range _ hu).1,(e.range _ hu).2,
      (e.factor _ hu).symm.trans_gt hΩ,(e.past _ hu).symm.trans_gt hm⟩
    obtain ⟨hsrc,hx,-⟩ := e.active _ hu he
    rw [← hx]
    exact (A.base e.i).map_source hsrc
  barrier := by
    obtain ⟨H,hH,he⟩ := CompactRegion.barrier e.edge
    exact ⟨H,hH,fun _ hx _ => he _ hx⟩

theorem covers {z : Y} (hz : z ∈ e.point '' e.L.K) (hp : z ∈ R.events) :
    e.chart.Covers R.T R.factor R.past (R.send z) := by
  obtain ⟨u,hu,rfl⟩ := hz
  obtain ⟨hsrc,hx,hg,ht,hT,hΩ,hm⟩ := e.active _ hu hp
  refine ⟨hsrc,?_,?_,?_,hT,hΩ,hm⟩
  · change A.base e.i (R.send (e.point u)) ∈ e.L.K
    rw [hx]
    exact hu
  · change 0 < e.L.m (A.base e.i (R.send (e.point u)))
    rw [hx,e.past _ hu]
    exact hp.2.2.2
  change ConformalJet (A.data e.i) e.L.D e.L.Ω (A.base e.i (R.send (e.point u)))
  rw [hx]
  have hy : u ∈ (A.base e.i).target := by
    rw [← hx]
    exact (A.base e.i).map_source hsrc
  exact ⟨(A.regular _ _ hy).1,e.L.levi _ hu,
    (e.factor _ hu).trans_gt hp.2.2.1,
    (e.L.factor _ hu).differentiableAt one_ne_zero,hg,ht⟩

theorem reads {z : Y} (hz : z ∈ e.point '' e.L.K) (hp : z ∈ R.events) :
    R.T (R.send z) = R.time z := by
  obtain ⟨u,hu,rfl⟩ := hz
  obtain ⟨_,hx,_,_,hT,-⟩ := e.active _ hu hp
  rw [hT.self_of_nhds,Function.comp_apply,hx,e.time _ hu]

end Patch

variable {R A} {U : Set X}

namespace Regular
variable (h : R.Regular A)
include h

theorem reads {z : Y} (hz : z ∈ R.events) : R.T (R.send z) = R.time z := by
  obtain ⟨e,he⟩ := h _ hz.1 hz.2.1
  exact e.reads (mem_of_mem_nhdsWithin hz.1 he) hz

theorem finite_cover [T2Space Y] {s : ℝ} (hs : R.first < s) :
    ∃ L : Slab A, L.T = R.T ∧ ∀ z ∈ R.events, s ≤ R.time z → L.covers (R.send z) := by
  let K := {z | z ∈ R.K ∧ s ≤ R.time z}
  have hk : IsCompact K := compact_sublevel R.compact continuousOn_const R.cont
  have hc : ∃ B : Set (SlabChart A), B.Finite ∧
      ∀ z ∈ K, z ∈ R.events → ∃ e ∈ B, e.Covers R.T R.factor R.past (R.send z) := by
    refine hk.induction_on
      (p := fun V => ∃ B : Set (SlabChart A), B.Finite ∧
        ∀ z ∈ V, z ∈ R.events → ∃ e ∈ B, e.Covers R.T R.factor R.past (R.send z))
      ⟨∅,finite_empty,fun _ he => he.elim⟩ ?_ ?_ ?_
    · rintro U V hsub ⟨B,hB,he⟩
      exact ⟨B,hB,fun _ hy => he _ (hsub hy)⟩
    · rintro U V ⟨B,hB,he⟩ ⟨D,hD,hf⟩
      refine ⟨B ∪ D,hB.union hD,?_⟩
      intro z hz hp
      rcases hz with hu|hv
      · obtain ⟨e,he,he'⟩ := he z hu hp
        exact ⟨e,Or.inl he,he'⟩
      obtain ⟨e,hf,hf'⟩ := hf z hv hp
      exact ⟨e,Or.inr hf,hf'⟩
    intro z hz
    obtain ⟨e,he⟩ := h z hz.1 (hs.trans_le hz.2)
    have ht : K ⊆ R.K := fun _ hy => hy.1
    exact ⟨e.point '' e.L.K,nhdsWithin_mono z ht he,{e.chart},finite_singleton _,
      fun _ hy hp => ⟨e.chart,mem_singleton _,e.covers hy hp⟩⟩
  obtain ⟨B,hB,hcover⟩ := hc
  exact ⟨⟨R.T,R.factor,R.past,B,hB⟩, rfl,fun z hz he => hcover z ⟨hz.1,he⟩ hz⟩

def trim [T2Space Y] (hu : U ⊆ R.send '' R.events) : A.Trim U where
  T := R.T
  m₀ := R.first
  above := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := hu hx
    rw [h.reads hz]
    exact hz.2.1
  cover := by
    intro s hs
    obtain ⟨L,hL,he⟩ := h.finite_cover hs
    refine ⟨L,hL,?_⟩
    intro x hx ht
    obtain ⟨z,hz,rfl⟩ := hu hx
    rw [h.reads hz] at ht
    exact he z hz ht

theorem no_tail_exit [T2Space P] [T2Space Y] (hu : U ⊆ R.send '' R.events) :
    A.NoTailExit U := (h.trim hu).no_tail_exit

end Regular
end Portion
end Vacuum.Global.PhysicalAtlas
