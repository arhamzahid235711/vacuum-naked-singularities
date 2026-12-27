module

public import Vacuum.Global.Sky
public import Vacuum.Global.AdapterLaunch
public import Vacuum.Global.PastEndpoint

/-!
# A common physical attachment of the marked cone

The radial and angular data take values in a single embedded null
cone including the vertex. Near each positive cut a local collar must
agree both with this marking and with the actual physical chart. We
deduce that the normal germ limits to the indicated attached point.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global.PhysicalAtlas
open Geometry

variable {X P I B : Type*} [TopologicalSpace X] [TopologicalSpace P]
  [TopologicalSpace B] {A : PhysicalAtlas X P I} {s : ℝ}

namespace CutPoint
variable (p : A.CutPoint)

/-- The actual coordinate map to the physical interior on the positive
side has the given continuous extension across the marked point. -/
structure Placed (attach : X → B) (ψ : R4 → B) : Prop where
  cont : ContinuousWithinAt ψ {y | y ∈ p.U ∧ 0 ≤ p.σ y} p.x
  agree : ∀ y ∈ p.U, 0 < p.σ y → ψ y = attach ((A.base p.i).symm y)

theorem Starts.endpoint {p : A.CutPoint} {attach : X → B} {ψ : R4 → B} {f : ℝ → P}
    (h : p.Starts f) (hp : p.Placed attach ψ) :
    Tendsto (attach ∘ A.π ∘ f) (𝓝[>] 0) (𝓝 (ψ p.x)) := by
  obtain ⟨a,α,hα,he⟩ := h
  let z (t : ℝ) := (α t).1
  have h₀ : z 0 = p.x := congrArg Prod.fst hα.initial
  have hc : Tendsto z (𝓝[>] 0) (𝓝 p.x) := by
    rw [← h₀]
    exact (hα.phase _ (left_mem_Icc.mpr hα.pos.le)).continuousWithinAt.fst.tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hα.pos))
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ {y | y ∈ p.U ∧ 0 ≤ p.σ y} := by
    filter_upwards [Ioc_mem_nhdsGT hα.pos] with t ht
    exact ⟨hα.patch _ (Ioc_subset_Icc_self ht),(hα.enter _ ht).le⟩
  apply (hp.cont.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hc,hmem⟩)).congr'
  filter_upwards [Ioc_mem_nhdsGT hα.pos] with t ht
  have hi : p.lift α t ∈ (A.bundle p.i).source :=
    (A.bundle p.i).map_target (hα.target ht)
  have hpos : z t = A.base p.i (A.π (p.lift α t)) :=
    (congrArg Prod.fst ((A.bundle p.i).right_inv (hα.target ht))).symm.trans (A.fst _ _ hi)
  have ht' : 0 < p.σ (z t) := hα.enter _ ht
  rw [Function.comp_apply,hp.agree (z t) (hα.patch _ (Ioc_subset_Icc_self ht)) ht',hpos,
    (A.base p.i).left_inv ((A.source p.i _).mp hi)]
  simp only [Function.comp_apply,he ht]

end CutPoint

namespace LaunchPatch
variable (L : LaunchPatch A s)

def direction (y : Label) (hy : y ∈ L.C.U) : Sky :=
  ⟨L.C.sky y,L.C.time _ hy,L.C.light _ hy⟩

/-- A single launch chart represents all its labels and radii using the
same attached map. The marked radial variable is the physical affine
parameter in this chart. -/
structure Represents (attach : X → B) (edge : NullCone → B) (ξ : Sky) : Prop where
  centered : L.direction L.y L.labels = ξ
  basis : L.C.UnitBasis L.y L.a
  map : ∃ ψ, L.point.Placed attach ψ ∧
    ∀ t : ℝ, ∀ ht : t ∈ Ico 0 L.C.T, ∀ y, ∀ hy : y ∈ L.C.U,
      ψ (L.C.σ (t,y)) = edge (NullCone.radial ht.1 (L.direction y hy))

end LaunchPatch

/-- The attachment is a topological marking. Smoothness and affine scale
near every positive cut are provided by the launch patches. -/
structure MarkedCone (A : PhysicalAtlas X P I) (B : Type*) [TopologicalSpace B] where
  attach : X → B
  edge : NullCone → B
  interior : IsEmbedding attach
  boundary : IsEmbedding edge
  disjoint : Disjoint (range attach) (range edge)
  family : ∀ s : ℝ, 0 < s → Sky → A.LaunchPatch s
  charts : ∀ s hs ξ, (family s hs ξ).Represents attach edge ξ

namespace MarkedCone
variable (C : MarkedCone A B)

def lengths : EndLength Sky := normalLengths (launchCuts C.family)

def mark := range C.edge

def vertex := C.edge NullCone.origin

def cut {s : ℝ} (hs : 0 < s) (ξ : Sky) := C.edge (NullCone.radial hs.le ξ)

theorem point_injective {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {ξ ζ : Sky}
    (he : C.cut hs ξ = C.cut ht ζ) : s = t ∧ ξ = ζ :=
  NullCone.radial_inj hs ht (C.boundary.injective he)

theorem mark_iff (b : B) :
    b ∈ C.mark ↔ b = C.vertex ∨ ∃ s, ∃ hs : 0 < s, ∃ ξ, b = C.cut hs ξ := by
  constructor
  · rintro ⟨z,rfl⟩
    rcases NullCone.decompose z with rfl|⟨s,hs,ξ,rfl⟩
    · exact Or.inl rfl
    exact Or.inr ⟨s,hs,ξ,rfl⟩
  rintro (rfl|⟨s,hs,ξ,rfl⟩)
  · exact mem_range_self _
  exact mem_range_self _

theorem normal_endpoint {s : ℝ} {hs : 0 < s} {ξ : Sky} {f : ℝ → P}
    (h : (C.family s hs ξ).point.Starts f) :
    Tendsto (C.attach ∘ A.π ∘ f) (𝓝[>] 0) (𝓝 (C.cut hs ξ)) := by
  let L := C.family s hs ξ
  have hL : L.Represents C.attach C.edge ξ := C.charts s hs ξ
  obtain ⟨ψ,hp,he⟩ := hL.map
  have hv : ψ L.point.x = C.cut hs ξ := by
    have h₀ := he s (Ioo_subset_Ico_self L.time) L.y L.labels
    rw [hL.centered] at h₀
    exact h₀
  rw [← hv]
  exact h.endpoint hp

theorem normals_infinite (h : A.NC) : AllNormalsInfinite C.lengths :=
  h.all_normals_infinite _

theorem complete [T2Space P] (R : A.SlabSequence) : CompleteEnd C.lengths :=
  R.launch_end _

theorem full_normals (h : A.NC) {s : ℝ} (hs : 0 < s) (ξ : Sky) :
    ∃ f, (C.family s hs ξ).point.Starts f ∧ A.Geodesic (Ioi 0) f ∧
      Tendsto (C.attach ∘ A.π ∘ f) (𝓝[>] 0) (𝓝 (C.cut hs ξ)) := by
  obtain ⟨f,hf,hg⟩ := (C.family s hs ξ).point.full_ray h
  exact ⟨f,hf,hg,C.normal_endpoint hf⟩

end MarkedCone
end Vacuum.Global.PhysicalAtlas
