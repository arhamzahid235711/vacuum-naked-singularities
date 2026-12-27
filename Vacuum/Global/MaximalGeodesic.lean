module

public import Vacuum.Global.GeodesicJoin
public import Vacuum.Global.EndLength

/-!
# Maximal affine lifetimes in a physical atlas

Every initial phase point has either a solution on the entire future
half-line, or a geodesic on a finite maximal interval escaping every
compact set in phase space. The proof constructs the orbit from its
consistent compact pieces and uses uniform local existence for the
finite-time obstruction.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
open scoped ENNReal
namespace Vacuum.Global.PhysicalAtlas
variable {X P I : Type*} [TopologicalSpace X] [TopologicalSpace P]
  (A : PhysicalAtlas X P I)

/-- The physical affine lifetime, the supremum of durations for which
the corresponding affine geodesic exists. -/
def lifetime (p : P) : ℝ≥0∞ := ⨆ b : ℝ, ⨆ _ : A.Admits p b, ENNReal.ofReal b

/-- Escape through the finite endpoint in phase space. -/
def EscapesAt (f : ℝ → P) (b : ℝ) : Prop :=
  ∀ K : Set P, IsCompact K → ∀ᶠ t in 𝓝[<] b, f t ∉ K

variable {A} {p : P} {a b : ℝ}

theorem Admits.le_lifetime (h : A.Admits p b) : ENNReal.ofReal b ≤ A.lifetime p :=
  le_iSup_of_le b (le_iSup_of_le h le_rfl)

theorem lifetime_le {c : ℝ} (h : ∀ b, A.Admits p b → b ≤ c) :
    A.lifetime p ≤ ENNReal.ofReal c :=
  iSup_le fun b => iSup_le fun hb => ENNReal.ofReal_le_ofReal (h b hb)

theorem lifetime_eq_top_iff_unbounded :
    A.lifetime p = ∞ ↔ ∀ t : ℝ, ∃ b > t, A.Admits p b := by
  constructor
  · intro h t
    by_contra hn
    have hb : A.lifetime p ≤ ENNReal.ofReal t :=
      lifetime_le fun b hg => le_of_not_gt fun ht => hn ⟨b,ht,hg⟩
    exact ENNReal.ofReal_lt_top.not_ge (h ▸ hb)
  intro h
  by_contra hn
  obtain ⟨b,hb,hg⟩ := h (A.lifetime p).toReal
  exact hb.not_ge ((ENNReal.ofReal_le_iff_le_toReal hn).mp hg.le_lifetime)

theorem lifetime_pos (A : PhysicalAtlas X P I) (p : P) : 0 < A.lifetime p := by
  obtain ⟨b,hb,h⟩ := A.positive_time p
  exact (ENNReal.ofReal_pos.mpr hb).trans_le h.le_lifetime

/-- A single consistent trajectory on a set admitting longer compact
solutions at every parameter. -/
theorem realize [T2Space P] {S : Set ℝ} (hs : S ⊆ Ici 0)
    (h : ∀ t ∈ S, ∃ b > t, A.Admits p b) :
    ∃ f, f 0 = p ∧ A.Geodesic S f := by
  classical
  have hF (t : ℝ) : ∃ f, f 0 = p ∧ (t ∈ S → ∃ b > t, A.Geodesic (Icc 0 b) f) := by
    by_cases ht : t ∈ S
    · obtain ⟨b,hb,f,h₀,hf⟩ := h t ht
      exact ⟨f,h₀,fun _ => ⟨b,hb,hf⟩⟩
    exact ⟨fun _ => p,rfl,fun h' => (ht h').elim⟩
  choose F hi hG using hF
  let f (t : ℝ) := F t t
  refine ⟨f,hi 0,?_⟩
  have local_piece (t : ℝ) (ht : t ∈ S) :
      ∃ g T, A.Geodesic T g ∧ t ∈ T ∧ T ∈ 𝓝[S] t ∧ f =ᶠ[𝓝[S] t] g := by
    obtain ⟨b,hb,hf⟩ := hG t ht
    refine ⟨F t,Icc 0 b,hf,⟨hs ht,hb.le⟩,?_,?_⟩
    · filter_upwards [eventually_mem_nhdsWithin,
        (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds] with u hu hu'
      exact ⟨hs hu,hu'.le⟩
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds] with u hu hub
    obtain ⟨a,ha,hg⟩ := hG u hu
    have hu₀ : 0 ≤ u := hs hu
    exact (hg.restrict (Icc_subset_Icc_right ha.le)).unique_on
      (hf.restrict (Icc_subset_Icc_right hub.le)) isPreconnected_Icc
      (left_mem_Icc.mpr hu₀) ((hi _).trans (hi _).symm) (right_mem_Icc.mpr hu₀)
  constructor
  · intro t ht
    obtain ⟨g,T,hg,ht',hne,he⟩ := local_piece t ht
    exact ((hg.cont t ht').mono_of_mem_nhdsWithin hne).congr_of_eventuallyEq_of_mem he ht
  · intro i t ht hsi
    obtain ⟨g,T,hg,ht',hne,he⟩ := local_piece t ht
    have hev : f t = g t := he.eq_of_nhdsWithin ht
    rw [hev] at hsi ⊢
    exact ((hg.position i t ht' hsi).mono_of_mem_nhdsWithin hne).congr_of_eventuallyEq_of_mem
      (he.fun_comp (A.base i ∘ A.π)) ht
  intro i t ht hsi
  obtain ⟨g,T,hg,ht',hne,he⟩ := local_piece t ht
  have hev : f t = g t := he.eq_of_nhdsWithin ht
  rw [hev] at hsi ⊢
  exact ((hg.velocity i t ht' hsi).mono_of_mem_nhdsWithin hne).congr_of_eventuallyEq_of_mem
    (he.fun_comp (fun z => (A.bundle i z).2)) ht

theorem lifetime_eq_top_iff [T2Space P] :
    A.lifetime p = ∞ ↔ ∃ f, f 0 = p ∧ A.Geodesic (Ici 0) f := by
  rw [lifetime_eq_top_iff_unbounded]
  refine ⟨fun h => realize Subset.rfl (fun t _ => h t), ?_⟩
  rintro ⟨f,h₀,hf⟩ t
  exact ⟨t+1,lt_add_one t,f,h₀,hf.restrict Icc_subset_Ici_self⟩

theorem finite_maximal [T2Space P] (hn : A.lifetime p ≠ ∞) :
    ∃ b > 0, A.lifetime p = ENNReal.ofReal b ∧
      ∃ f, f 0 = p ∧ A.Geodesic (Ico 0 b) f ∧ EscapesAt f b := by
  let b := (A.lifetime p).toReal
  have hb : 0 < b := ENNReal.toReal_pos (A.lifetime_pos p).ne' hn
  have hsup (a : ℝ) (ha : A.Admits p a) : a ≤ b :=
    (ENNReal.ofReal_le_iff_le_toReal hn).mp ha.le_lifetime
  have hlt (t : ℝ) (ht : t ∈ Ico 0 b) : ∃ a > t, A.Admits p a := by
    by_contra hno
    have he : A.lifetime p ≤ ENNReal.ofReal t :=
      lifetime_le fun c hc => le_of_not_gt fun htc => hno ⟨c,htc,hc⟩
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rw [ENNReal.toReal_ofReal ht.1] at hle
    exact ht.2.not_ge hle
  obtain ⟨f,h₀,hf⟩ := realize Ico_subset_Ici_self hlt
  refine ⟨b,hb,(ENNReal.ofReal_toReal hn).symm,f,h₀,hf,?_⟩
  intro K hK
  apply not_frequently.mp
  intro hfreq
  obtain ⟨q,_,hq⟩ := hK.exists_mapClusterPt_of_frequently hfreq
  obtain ⟨δ,hδ,hl⟩ := A.local_time q
  obtain ⟨t,ht,htb,htδ⟩ := ((hq.frequently hl).and_eventually
    ((show ∀ᶠ t in 𝓝[<] b, t ∈ Ico 0 b from Ico_mem_nhdsLT hb).and
      ((eventually_gt_nhds (sub_lt_self b hδ)).filter_mono nhdsWithin_le_nhds))).exists
  have ht' := (hf.restrict (Icc_subset_Ico_right htb.2)).extend htb.1 hδ.le ht
  rw [h₀] at ht'
  exact (sub_lt_iff_lt_add.mp htδ).not_ge (hsup _ ht')

theorem nc_of_no_finite_escape [T2Space P]
    (h : ∀ b > 0, ∀ f, A.Null (f 0) → A.Geodesic (Ico 0 b) f → ¬ EscapesAt f b) :
    A.NC := by
  intro p hp
  apply lifetime_eq_top_iff.mp
  by_contra hn
  obtain ⟨b,hb,_,f,h₀,hf,he⟩ := finite_maximal hn
  exact h b hb f (h₀.symm ▸ hp) hf he

end Vacuum.Global.PhysicalAtlas
