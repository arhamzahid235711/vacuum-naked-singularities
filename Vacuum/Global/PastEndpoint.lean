module

public import Vacuum.Global.GlobalExit

/-!
# Past endpoints from a compact attached region and a temporal speed bound

A bound may be chosen separately for the past of each fixed event.
Neither bounded total coordinate duration nor a global temporal chart
is required. The ambient extension argument uses this criterion just
for chart polygons, although the endpoint lemma itself treats arbitrary
curves satisfying the displacement estimate.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

theorem endpoint_of_speed {B : Type*} [PseudoMetricSpace B]
    {γ : ℝ → B} {τ : ℝ → ℝ} {K : Set B} (hk : IsCompact K)
    (hc : ∀ t ≤ (0 : ℝ), γ t ∈ K)
    (hb : BddBelow (τ '' Iic 0))
    (hd : ∀ s t : ℝ, s ≤ t → t ≤ 0 → dist (γ s) (γ t) ≤ τ t - τ s) :
    ∃ x ∈ K, Tendsto γ atBot (𝓝 x) := by
  have hcy : Cauchy (map γ atBot) := by
    apply Metric.cauchy_iff.mpr
    refine ⟨inferInstance,fun ε hε => ?_⟩
    let S := τ '' Iic 0
    have hne : S.Nonempty := ⟨τ 0,0,le_rfl,rfl⟩
    obtain ⟨_,⟨u,hu,rfl⟩,hmin⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ (half_pos hε))
    have hnear (s : ℝ) (hs : s ≤ u) : dist (γ s) (γ u) < ε/2 := by
      have h₀ : s ∈ Iic (0 : ℝ) := hs.trans hu
      exact (hd s u hs hu).trans_lt (by
        have hi : sInf S ≤ τ s := csInf_le hb (mem_image_of_mem _ h₀)
        linarith only [hi,hmin])
    refine ⟨γ '' Iic u,image_mem_map (Iic_mem_atBot u),?_⟩
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
    apply (dist_triangle _ (γ u) _).trans_lt
    rw [dist_comm (γ u)]
    linarith only [hnear s hs,hnear t ht]
  exact hk.isComplete _ hcy (le_principal_iff.mpr
    (show ∀ᶠ t in atBot, γ t ∈ K from (eventually_le_atBot 0).mono hc))

/-- The order of each piece of a past chain extends across all finite
joins. The relation can be an actual causal relation or a family of
integrated coordinate inequalities. -/
theorem order_past_pieces {Y : Type*} {γ : ℝ → Y} {R : Y → Y → Prop}
    (hrefl : ∀ y, R y y) (htrans : ∀ x y z, R x y → R y z → R x z)
    (h : ∀ n : ℕ, ∀ a b : ℝ, -1 ≤ a → a ≤ b → b ≤ 0 → R (γ (a-n)) (γ (b-n)))
    {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0) : R (γ s) (γ t) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (-s)
  induction n generalizing s t with
  | zero =>
    rw [Nat.cast_zero] at hn
    have hs : s = 0 := by linarith
    have ht' : t = 0 := by linarith
    rw [hs,ht']
    exact hrefl _
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    by_cases hs : -s ≤ n
    · exact ih hst ht hs
    by_cases ht' : t ≤ -(n:ℝ)
    · simpa using h n (s+n) (t+n) (by linarith) (by linarith) (by linarith)
    apply htrans _ (γ (-(n:ℝ))) _
    · simpa using h n (s+n) 0 (by linarith) (by linarith) le_rfl
    exact ih (by linarith) ht (by simp)

/-- Compact containment of each past, and a clock controlling past
displacement inside it. The compact region includes all relevant
marked boundary points, and no unidentified nonphysical edges. -/
structure CompactPasts {Y B : Type*} [PseudoMetricSpace B]
    (attach : Y → B) (mark : Set B) (R : Y → Y → Prop) : Prop where
  regions : ∀ y, ∃ (K : Set B) (T : B → ℝ), IsCompact K ∧
    K ⊆ range attach ∪ mark ∧ ContinuousOn T K ∧
    (∀ x, R x y → attach x ∈ K) ∧
    ∀ x z, R z y → R x z →
      dist (attach x) (attach z) ≤ T (attach z) - T (attach x)

namespace CompactPasts
variable {Y B : Type*} [TopologicalSpace Y] [PseudoMetricSpace B]
  {attach : Y → B} {mark : Set B} {R : Y → Y → Prop}

theorem endpoint (H : CompactPasts attach mark R) (he : IsEmbedding attach)
    {γ : ℝ → Y} (ho : ∀ s t : ℝ, s ≤ t → t ≤ 0 → R (γ s) (γ t))
    (hne : ¬ ∃ y, Tendsto γ atBot (𝓝 y)) :
    ∃ b ∈ mark, Tendsto (attach ∘ γ) atBot (𝓝 b) := by
  obtain ⟨K,T,hk,hsub,hT,hc,hd⟩ := H.regions (γ 0)
  have hm (t : ℝ) (ht : t ≤ 0) := hc _ (ho t 0 ht le_rfl)
  have hb : BddBelow ((T ∘ attach ∘ γ) '' Iic 0) :=
    (hk.bddBelow_image hT).mono (by
      rintro _ ⟨t,ht,rfl⟩
      exact mem_image_of_mem _ (hm t ht))
  obtain ⟨x,hx,hl⟩ := endpoint_of_speed (γ := attach ∘ γ) hk hm hb
    (fun s t hst ht => hd _ _ (ho t 0 ht le_rfl) (ho s t hst ht))
  rcases hsub hx with ⟨y,rfl⟩|hm'
  · exact (hne ⟨y,he.tendsto_nhds_iff.mpr hl⟩).elim
  exact ⟨x,hm',hl⟩

/-- MS-5h needs just the straight timelike pieces of the past relation. -/
theorem pastEndpoints {J : Type*} {N : Ambient Y J}
    (H : CompactPasts attach mark R) (he : IsEmbedding attach)
    (hrefl : ∀ y, R y y) (htrans : ∀ x y z, R x y → R y z → R x z)
    (hstraight : ∀ σ, N.Straight σ → ∀ a b : ℝ, -1 ≤ a → a ≤ b → b ≤ 0 →
      R (σ a) (σ b)) :
    N.PastEndpoints attach mark := by
  intro γ hγ hne
  apply H.endpoint he _ hne
  intro s t hst ht
  apply order_past_pieces hrefl htrans _ hst ht
  intro n a b ha hab hb
  obtain ⟨σ,hσ,h⟩ := hγ.2 n
  rw [h a ⟨ha,hab.trans hb⟩,h b ⟨ha.trans hab,hb⟩]
  exact hstraight σ hσ _ _ ha hab hb

end CompactPasts
namespace PhysicalAtlas
variable {X P I : Type*} [TopologicalSpace X] [TopologicalSpace P]
  (A : PhysicalAtlas X P I)

/-- Forget the C¹ symbol bound and the tangent bundle. -/
def ambient : Ambient X I where
  base := A.base
  data := A.data
  cover := A.cover
  regular := fun i x hx => (A.regular i x hx).1
  change := A.change

theorem self_image : A.IsometricImage A.ambient (OpenPartialHomeomorph.refl X) :=
  fun j => ⟨rfl, fun i x hi hj => A.change i j x hi hj⟩

end PhysicalAtlas
end Vacuum.Global
