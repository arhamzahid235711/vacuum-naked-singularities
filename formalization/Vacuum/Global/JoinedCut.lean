module

public import Vacuum.Global.MarkedPortion
public import Vacuum.Global.SlabSequence

/-!
# One-sided crossing at the optical and spacelike joins

The local defining scalar has a nonspacelike past gradient. The sign
may be zero on a null generator. The chart need only exist at the
interface in the indicated part of the spacetime. In particular the
optical cut may stop at the spacelike ball without being extended
through the future of that ball.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

/-- The negative metric gradient is future nonspacelike. -/
def Rising (D : CoordinateData) (F : R4 → ℝ) (x : R4) : Prop :=
  DifferentiableAt ℝ F x ∧ ∃ Y : R4, D.g x Y Y ≤ 0 ∧ D.g x (D.T x) Y ≤ 0 ∧
    ∀ v, D.g x Y v = -fderiv ℝ F x v

theorem Rising.nonneg {D : CoordinateData} {F : R4 → ℝ} {x v : R4}
    (h : Rising D F x) (hr : D.LeviAt x) (hv : D.null x v) :
    0 ≤ fderiv ℝ F x v := by
  obtain ⟨_,Y,hY,ht,he⟩ := h
  exact neg_nonpos.mp ((he v).symm.trans_le
    (hr.signature.causal_pair hr.orient hY ht hv.1.le hv.2))

namespace PhysicalAtlas
variable {X P I : Type*} [TopologicalSpace X] [TopologicalSpace P]
    (A : PhysicalAtlas X P I)

/-- The patch defining the future side V is required only at points
of its frontier in U. The sign convention includes the joining face. -/
def JoinCut (U V : Set X) : Prop :=
  ∀ x ∈ U, x ∈ frontier V → ∃ (i : I) (F : R4 → ℝ), ∀ᶠ y in 𝓝 x,
    y ∈ (A.base i).source ∧ (y ∈ V ↔ 0 ≤ F (A.base i y)) ∧
      Rising (A.data i) F (A.base i y)

variable {A} {U V : Set X} {f : ℝ → P} {S : Set ℝ}

/-- A local crossing result, stated on any closed subinterval of
the geodesic. It includes all possible touching or gliding cases. -/
theorem JoinCut.no_return (h : A.JoinCut U V)
    (hf : A.Geodesic S f) (hn : ∀ t ∈ S, A.Null (f t)) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ S) (hu : ∀ t ∈ Icc a b, A.π (f t) ∈ U)
    (ha : A.π (f a) ∈ V) : A.π (f b) ∈ V := by
  refine propagate_on hab (fun t => A.π (f t) ∈ V) ha ?_
  intro t ht
  have hc : ContinuousWithinAt (A.π ∘ f) (Icc a b) t :=
    A.continuous_projection.continuousAt.comp_continuousWithinAt ((hf.cont t (hsub ht)).mono hsub)
  by_cases h₁ : A.π (f t) ∈ interior V
  · exact ⟨(A.π ∘ f) ⁻¹' V,hc.preimage_mem_nhdsWithin (mem_interior_iff_mem_nhds.mp h₁),
      fun _ _ he hs _ => hs (right_mem_Icc.mpr he)⟩
  by_cases h₂ : A.π (f t) ∈ closure V
  case neg =>
    have he : A.π (f t) ∈ interior Vᶜ := by rwa [interior_compl]
    exact ⟨(A.π ∘ f) ⁻¹' Vᶜ,hc.preimage_mem_nhdsWithin (mem_interior_iff_mem_nhds.mp he),
      fun _ _ hxy hs hp => ((hs (left_mem_Icc.mpr hxy)) hp).elim⟩
  obtain ⟨i,F,hg⟩ := h _ (hu t ht) ⟨h₂,h₁⟩
  let E := {u | u ∈ Icc a b ∧ A.π (f u) ∈ (A.base i).source ∧
    (A.π (f u) ∈ V ↔ 0 ≤ F (A.base i (A.π (f u)))) ∧
    Rising (A.data i) F (A.base i (A.π (f u)))}
  refine ⟨E,Eventually.and eventually_mem_nhdsWithin (hc.tendsto.eventually hg),?_⟩
  intro p q hpq he hp
  let z := A.base i ∘ A.π ∘ f
  let w := fun s => fderiv ℝ F (z s) (A.bundle i (f s)).2
  have htime : Icc p q ⊆ S := fun _ hh => hsub (he hh).1
  have hd (u : ℝ) (hh : u ∈ Icc p q) :
      HasDerivWithinAt (F ∘ z) (w u) (Icc p q) u ∧ 0 ≤ w u := by
    obtain ⟨_,hs,_,hr⟩ := he hh
    have hi := (A.source i _).mpr hs
    have hreg := (A.regular i _ ((A.base i).map_source hs)).1
    exact ⟨hr.1.hasFDerivAt.comp_hasDerivWithinAt (f := z) u
      ((hf.position i u (htime hh) hi).mono htime),
      hr.nonneg hreg ((A.null_iff hi).mp (hn u (htime hh)))⟩
  have hm : MonotoneOn (F ∘ z) (Icc p q) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := w) (convex_Icc _ _)
      (fun u hh => (hd u hh).1.continuousWithinAt)
      (fun u hh => (hd u (interior_subset hh)).1.mono interior_subset)
      (fun u hh => (hd u (interior_subset hh)).2)
  have hl := left_mem_Icc.mpr hpq
  have hr := right_mem_Icc.mpr hpq
  exact (he hr).2.2.1.mpr (((he hl).2.2.1.mp hp).trans (hm hl hr hpq))

theorem JoinCut.side {b : ℝ} (h : A.JoinCut U V)
    (hf : A.Geodesic (Ico 0 b) f) (hn : ∀ t ∈ Ico 0 b, A.Null (f t))
    (hu : ∀ᶠ t in 𝓝[<] b, A.π (f t) ∈ U) (hb : 0 < b) :
    (∀ᶠ t in 𝓝[<] b, A.π (f t) ∈ U ∩ V) ∨
      (∀ᶠ t in 𝓝[<] b, A.π (f t) ∈ U \ V) := by
  obtain ⟨a,ha,he⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp (inter_mem (Ico_mem_nhdsLT hb) hu)
  by_cases hp : ∃ t ∈ Ico a b, A.π (f t) ∈ V
  · obtain ⟨s,hs,hp⟩ := hp
    left
    filter_upwards [Ico_mem_nhdsLT hs.2] with t ht
    have hsub : Icc s t ⊆ Ico a b :=
      fun _ hu' => ⟨hs.1.trans hu'.1,hu'.2.trans_lt ht.2⟩
    exact ⟨(he (hsub (right_mem_Icc.mpr ht.1))).2,
      h.no_return hf hn ht.1 (fun _ hc => (he (hsub hc)).1)
        (fun _ hc => (he (hsub hc)).2) hp⟩
  right
  filter_upwards [Ico_mem_nhdsLT ha] with t ht
  exact ⟨(he ht).2,fun hv => hp ⟨t,ht,hv⟩⟩

theorem JoinCut.no_tail_exit (h : A.JoinCut U V) (he : A.NoTailExit (U ∩ V))
    (hl : A.NoTailExit (U \ V)) [T2Space P] :
    A.NoTailExit U := by
  intro b hb f hn hf hu
  have hnull := fun t ht => hf.preserves_null isPreconnected_Ico (left_mem_Ico.mpr hb) hn
    (show t ∈ Ico 0 b from ht)
  exact (h.side hf hnull hu hb).elim (he _ hb _ hn hf) (hl _ hb _ hn hf)

end PhysicalAtlas
end Vacuum.Global
