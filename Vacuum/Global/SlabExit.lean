module

public import Vacuum.Global.SlabChart

/-!
# No finite physical affine exit from a regular compactified slab

Use one finite cover all the way to the compactified edge. A lifted
compact set in phase space contains the physical geodesic on a final
interval. The choice of patch may change at every time.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace Vacuum.Global.PhysicalAtlas

variable {X P I : Type*} [TopologicalSpace X] [TopologicalSpace P]
  {A : PhysicalAtlas X P I}

namespace SlabChart
variable (c : SlabChart A)

/-- A compact part of the physical tangent bundle, selected by the two
lower bounds and one velocity bound. -/
def liftedLevel (ε δ R : ℝ) : Set P :=
  (A.bundle c.i).symm '' (c.L.level ε δ ×ˢ closedBall (0 : R4) R)

theorem lifted_compact {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (R : ℝ) :
    IsCompact (c.liftedLevel ε δ R) := by
  have hsub : c.L.level ε δ ×ˢ closedBall (0 : R4) R ⊆ (A.bundle c.i).target := by
    rw [A.target]
    intro z hz
    obtain ⟨⟨⟨hx,hΩ⟩,hm⟩,_⟩ := hz
    exact ⟨c.physical z.1 hx (hε.trans_le hΩ) (hδ.trans_le hm),mem_univ _⟩
  exact ((c.L.level_compact ε δ).prod (isCompact_closedBall _ _)).image_of_continuousOn
    ((A.bundle c.i).symm.continuousOn.mono hsub)

theorem Covers.mem_lifted {c : SlabChart A} {T Ω m : X → ℝ} {p : P} {ε δ R : ℝ}
    (h : c.Covers T Ω m (A.π p))
    (hΩ : ε ≤ Ω (A.π p)) (hm : δ ≤ m (A.π p)) (hv : ‖(A.bundle c.i p).2‖ ≤ R) :
    p ∈ c.liftedLevel ε δ R := by
  have hi := (A.source c.i _).mpr h.source
  refine ⟨A.bundle c.i p, ⟨?_,by simpa [mem_closedBall] using hv⟩, (A.bundle c.i).left_inv hi⟩
  rw [A.fst c.i p hi]
  exact ⟨⟨h.mem,hΩ.trans_eq h.factor.self_of_nhds⟩,hm.trans_eq h.past.self_of_nhds⟩

end SlabChart

/-- A finite family of compactified patches with the same time T,
conformal factor Ω and interior defining function m on their overlaps.
The covered portion is defined by actual agreement of germs. -/
structure Slab (A : PhysicalAtlas X P I) where
  T : X → ℝ
  Ω : X → ℝ
  m : X → ℝ
  atlas : Set (SlabChart A)
  finite : atlas.Finite

namespace Slab
variable (L : Slab A)

/-- A slab covers an event when at least one of its compact patches
contains it with all geometric identities. -/
def covers (x : X) : Prop := ∃ c ∈ L.atlas, c.Covers L.T L.Ω L.m x

theorem controls : ∃ C : ℝ, 0 < C ∧ ∀ c ∈ L.atlas, c.Control C := by
  let : Fintype L.atlas := L.finite.fintype
  choose K hK using fun c : L.atlas => c.val.eventually_control
  obtain ⟨M,hM⟩ := Finite.exists_le K
  refine ⟨max 1 M,lt_max_of_lt_left zero_lt_one,?_⟩
  intro c hc
  exact hK ⟨c,hc⟩ _ ((hM _).trans (le_max_right _ _))

/-- A future null geodesic covered on a final interval of a finite
physical lifetime is contained there in a phase-space compact.
This holds for every positive normalization at every starting point. -/
theorem compact_tail [T2Space P] {f : ℝ → P} {b : ℝ} (hb : 0 < b)
    (h₀ : A.Null (f 0)) (hf : A.Geodesic (Ico 0 b) f)
    (h : ∀ᶠ t in 𝓝[<] b, L.covers (A.π (f t))) :
    ∃ K : Set P, IsCompact K ∧ ∀ᶠ t in 𝓝[<] b, f t ∈ K := by
  obtain ⟨C,hC,hcontrol⟩ := L.controls
  obtain ⟨a,hab,hcover⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (inter_mem (Ioo_mem_nhdsLT hb) h)
  have hlocal (t : ℝ) (ht : t ∈ Ico a b) :
      Ico (0 : ℝ) b ∈ 𝓝 t ∧ A.Null (f t) ∧ L.covers (A.π (f t)) := by
    obtain ⟨hu,hcov⟩ := hcover ht
    exact ⟨Ico_mem_nhds hu.1 hu.2,
      hf.preserves_null isPreconnected_Ico (left_mem_Ico.mpr hb) h₀ ⟨hu.1.le,hu.2⟩,hcov⟩
  have hscalar (t : ℝ) (ht : t ∈ Ico a b) :
      ExitScalarAt (L.T ∘ A.π ∘ f) (deriv (L.T ∘ A.π ∘ f))
        (L.Ω ∘ A.π ∘ f) (L.m ∘ A.π ∘ f) C C t := by
    obtain ⟨hne,hn,c,hc,hm⟩ := hlocal t ht
    exact (hm.estimates (hcontrol c hc) hf hne hn).1
  obtain ⟨ε,δ,B,hε,hδ,_,hall⟩ := ExitScalarAt.uniform hC.le hscalar hab
  let K := ⋃ c ∈ L.atlas, c.liftedLevel ε δ (C * B)
  refine ⟨K,L.finite.isCompact_biUnion (fun c _ => c.lifted_compact hε hδ _),?_⟩
  filter_upwards [Ico_mem_nhdsLT hab] with t ht
  obtain ⟨hne,hn,c,hc,hm⟩ := hlocal t ht
  obtain ⟨hΩ,hbnd,hB⟩ := hall t ht
  have hvel := (hm.estimates (hcontrol c hc) hf hne hn).2
  exact mem_iUnion₂.mpr ⟨c,hc,hm.mem_lifted hΩ hbnd
    (hvel.trans (mul_le_mul_of_nonneg_left hB hC.le))⟩

theorem no_escape [T2Space P] {f : ℝ → P} {b : ℝ} (hb : 0 < b)
    (h₀ : A.Null (f 0)) (hf : A.Geodesic (Ico 0 b) f)
    (h : ∀ᶠ t in 𝓝[<] b, L.covers (A.π (f t))) :
    ¬ EscapesAt f b := by
  obtain ⟨K,hK,htail⟩ := L.compact_tail hb h₀ hf h
  intro he
  obtain ⟨t,ht,hnot⟩ := (htail.and (he K hK)).exists
  exact hnot ht

/-- Special case of a single global compactification. -/
theorem nc [T2Space P] (h : ∀ x, L.covers x) : A.NC := by
  apply nc_of_no_finite_escape
  intro b hb f hn hf
  exact L.no_escape hb hn hf (Eventually.of_forall fun _ => h _)

end Slab
end Vacuum.Global.PhysicalAtlas
