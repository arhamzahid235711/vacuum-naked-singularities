module

public import Vacuum.Global.OrderedPaths

/-!
# From a noncompact past to a descending chain

At a point where arbitrarily close pasts escape all compact subsets
of the attached space, intersect the witnessing causal arcs with a
fixed compact frontier. A converging subsequence on the frontier gives
a new point of the same kind in the causal past, outside any prescribed
compact subset of the interior.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

variable {X I B : Type*} [TopologicalSpace X] [TopologicalSpace B]

def Escapes (u : ℕ → X) : Prop := ∀ K : Set X, IsCompact K → ∀ᶠ n in atTop, u n ∉ K

theorem Escapes.no_limit [WeaklyLocallyCompactSpace X] {u : ℕ → X} (h : Escapes u) :
    ¬ ∃ x, Tendsto u atTop (𝓝 x) := by
  rintro ⟨x,hx⟩
  obtain ⟨K,hk,hK⟩ := exists_compact_mem_nhds x
  obtain ⟨_,hn,hm⟩ := ((h K hk).and (hx.eventually hK)).exists
  exact hn hm

theorem Escapes.of_exhaustion {u : ℕ → X} (K : CompactExhaustion X)
    (h : ∀ n, u n ∉ K n) : Escapes u := by
  intro L hL
  obtain ⟨k,hs⟩ := K.exists_superset_of_isCompact hL
  exact (eventually_ge_atTop k).mono fun n hn h' => h n (K.subset hn (hs h'))

theorem Escapes.comp {u : ℕ → X} {φ : ℕ → ℕ} (h : Escapes u)
    (hφ : Tendsto φ atTop atTop) : Escapes (u ∘ φ) :=
  fun K hK => hφ.eventually (h K hK)

namespace Ambient.DiamondOrder

variable {M : Ambient X I} (R : M.DiamondOrder)

def EscapingPast (a : X → B) (x : X) : Prop :=
  ∃ u v : ℕ → X, Tendsto u atTop (𝓝 x) ∧ Escapes (a ∘ v) ∧ ∀ n, R.rel (v n) (u n)

variable {R} {a : X → B} {x : X}

theorem Realized.frontier_point (H : R.Realized) {x y : X} (h : R.rel x y)
    {L : Set X} (hL : IsClosed L) (hx : x ∉ L) (hy : y ∈ interior L) :
    ∃ z ∈ frontier L, R.rel x z ∧ R.rel z y := by
  obtain ⟨S,hs,hx',hy',hr⟩ := H.between h
  by_contra hn
  have hsub : S ⊆ interior L ∪ Lᶜ := by
    intro z hz
    by_cases hzl : z ∈ L
    · left
      by_contra hzi
      exact hn ⟨z,by rw [hL.frontier_eq]; exact ⟨hzl,hzi⟩,hr z hz⟩
    exact Or.inr hzl
  have hd : Disjoint (interior L) Lᶜ :=
    disjoint_left.mpr fun _ h₁ h₂ => h₂ (interior_subset h₁)
  rcases hs.subset_or_subset isOpen_interior hL.isOpen_compl hd hsub with h₁|h₂
  · exact hx (interior_subset (h₁ hx'))
  exact h₂ hy' (interior_subset hy)

theorem EscapingPast.step [T2Space X] (hn : R.EscapingPast a x) (H : R.Realized)
    (ha : Continuous a) {K : Set X} (hK : IsCompact K) :
    ∃ z ∉ K, R.rel z x ∧ R.EscapingPast a z := by
  let : WeaklyLocallyCompactSpace X := M.local_compact
  let : FirstCountableTopology X := M.first_countable
  obtain ⟨L,hL,hint⟩ := exists_compact_superset (hK.insert x)
  have hxl : x ∈ interior L := hint (mem_insert _ _)
  obtain ⟨u,v,hu,hv,hr⟩ := hn
  have hnear : ∀ᶠ n in atTop, ∃ z ∈ frontier L, R.rel (v n) z ∧ R.rel z (u n) := by
    filter_upwards [hu.eventually (isOpen_interior.mem_nhds hxl),
      hv (a '' L) (hL.image ha)] with n hun hvn
    exact H.frontier_point (hr n) hL.isClosed (fun h => hvn (mem_image_of_mem a h)) hun
  obtain ⟨N,hN⟩ := eventually_atTop.mp hnear
  choose z hz h₁ h₂ using fun n => hN (n+N) (Nat.le_add_left _ _)
  have hfront := hL.of_isClosed_subset isClosed_frontier hL.isClosed.frontier_subset
  obtain ⟨p,hp,φ,hφ,ht⟩ := hfront.tendsto_subseq hz
  let k (n : ℕ) := φ n + N
  have hk : Tendsto k atTop atTop := (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
  refine ⟨p,fun h => hp.2 (hint (mem_insert_of_mem x h)),?_,z ∘ φ,v ∘ k,ht,hv.comp hk,
    fun n => h₁ (φ n)⟩
  exact R.limit (Eventually.of_forall fun n => h₂ (φ n)) ht (hu.comp hk)

theorem EscapingPast.chain [T2Space X] [SecondCountableTopology X]
    (hn : R.EscapingPast a x) (H : R.Realized) (ha : Continuous a) :
    ∃ p : ℕ → X, Escapes p ∧ (∀ n, R.rel (p (n+1)) (p n)) ∧
      ∀ n, R.EscapingPast a (p n) := by
  let : WeaklyLocallyCompactSpace X := M.local_compact
  let K := CompactExhaustion.choice X
  let E := {x : X // R.EscapingPast a x}
  have step (n : ℕ) (y : E) : ∃ z : E, z.val ∉ K n ∧ R.rel z.val y.val := by
    obtain ⟨z,hz,hzy,he⟩ := y.property.step H ha (K.isCompact n)
    exact ⟨⟨z,he⟩,hz,hzy⟩
  choose F hF hR using step
  let q := Nat.rec (motive := fun _ => E) ⟨x,hn⟩ F
  let p (n : ℕ) := (q (n+1)).val
  exact ⟨p,Escapes.of_exhaustion K (fun n => hF n (q n)),
    fun n => hR (n+1) (q (n+1)),fun n => (q (n+1)).property⟩

end Ambient.DiamondOrder
end Vacuum.Global
