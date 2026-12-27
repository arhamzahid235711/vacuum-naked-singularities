module

public import Vacuum.Global.LocalGeodesic

/-!
# Uniqueness on arbitrary time intervals

For continuation we need both forward and backward uniqueness on finite
intervals. This also rules out reaching a zero tangent in finite time.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
open scoped NNReal
namespace Vacuum.Global

/-- Keep the entire short interval between two nearby parameters inside
a prescribed relative neighborhood. -/
theorem near_spans {S : Set ℝ} {t : ℝ} {P : ℝ → Prop} (hs : IsPreconnected S) (ht : t ∈ S)
    (h : ∀ᶠ u in 𝓝[S] t, P u) :
    ∀ᶠ u in 𝓝[S] t, ∀ z ∈ uIcc t u, z ∈ S ∧ P z := by
  obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  obtain ⟨a,b,ht',hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  filter_upwards [eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht'.1 ht'.2)] with u hu hu'
  intro z hz
  have hzs := hs.ordConnected.uIcc_subset ht hu hz
  exact ⟨hzs,hsub ⟨hI (ordConnected_Ioo.uIcc_subset ht' hu' hz),hzs⟩⟩

/-- Local equivalences of a truth value on an interval propagate from
any one parameter to every other parameter of the interval. -/
theorem interval_iff {S : Set ℝ} (hs : IsPreconnected S) {P : ℝ → Prop}
    (local_iff : ∀ t ∈ S, ∀ᶠ u in 𝓝[S] t, P t ↔ P u) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    P x ↔ P y :=
  hs.induction₂ (fun x y => P x ↔ P y) local_iff
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hy

theorem ode_endpoints {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {V : Set E} {K : ℝ≥0} {F : E → E} {f g : ℝ → E}
    (hK : LipschitzOnWith K F V) (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, f t ∈ V ∧ HasDerivWithinAt f (F (f t)) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, g t ∈ V ∧ HasDerivWithinAt g (F (g t)) (Icc a b) t) :
    f a = g a ↔ f b = g b := by
  have hfc : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).2.continuousWithinAt
  have hgc : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).2.continuousWithinAt
  constructor
  · intro h
    have hR (t : ℝ) (ht : t ∈ Ico a b) : Icc a b ∈ 𝓝[≥] t :=
      mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => V)
      (fun _ _ => hK) hfc
      (fun t ht => (hf t (Ico_subset_Icc_self ht)).2.mono_of_mem_nhdsWithin (hR t ht))
      (fun t ht => (hf t (Ico_subset_Icc_self ht)).1) hgc
      (fun t ht => (hg t (Ico_subset_Icc_self ht)).2.mono_of_mem_nhdsWithin (hR t ht))
      (fun t ht => (hg t (Ico_subset_Icc_self ht)).1) h (right_mem_Icc.mpr hab)
  intro h
  have hL (t : ℝ) (ht : t ∈ Ioc a b) : Icc a b ∈ 𝓝[≤] t :=
    mem_of_superset (Icc_mem_nhdsLE ht.1) (Icc_subset_Icc_right ht.2)
  exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => F) (s := fun _ => V)
    (fun _ _ => hK) hfc
    (fun t ht => (hf t (Ioc_subset_Icc_self ht)).2.mono_of_mem_nhdsWithin (hL t ht))
    (fun t ht => (hf t (Ioc_subset_Icc_self ht)).1) hgc
    (fun t ht => (hg t (Ioc_subset_Icc_self ht)).2.mono_of_mem_nhdsWithin (hL t ht))
    (fun t ht => (hg t (Ioc_subset_Icc_self ht)).1) h (left_mem_Icc.mpr hab)

namespace PhysicalAtlas
variable {X P I : Type*} [TopologicalSpace X] [TopologicalSpace P]
  {A : PhysicalAtlas X P I} {S : Set ℝ} {f g : ℝ → P}

/-- Agreement of the phase data at one time implies agreement on the
entire common interval, including its endpoints. -/
theorem Geodesic.unique_on [T2Space P] (hf : A.Geodesic S f) (hg : A.Geodesic S g)
    (hs : IsPreconnected S) {t₀ : ℝ} (ht₀ : t₀ ∈ S) (h₀ : f t₀ = g t₀) :
    EqOn f g S := by
  intro s hs'
  refine (interval_iff hs (P := fun t => f t = g t) ?_ ht₀ hs').mp h₀
  intro t ht
  by_cases he : f t = g t
  · obtain ⟨i,hi⟩ := A.bundle_cover (f t)
    obtain ⟨K,V,hV,hL⟩ := (A.spray_regular ((A.bundle i).map_source hi)).exists_lipschitzOnWith
    let good (p : P) := p ∈ (A.bundle i).source ∧ A.bundle i p ∈ V
    have hgood : ∀ᶠ p in 𝓝 (f t), good p :=
      Filter.Eventually.and ((A.bundle i).open_source.mem_nhds hi)
        (((A.bundle i).continuousAt hi).preimage_mem_nhds hV)
    have hnear := near_spans hs ht (((hf.cont t ht).tendsto.eventually hgood).and
      ((hg.cont t ht).tendsto.eventually (he ▸ hgood)))
    filter_upwards [hnear] with u hu
    have hsub : uIcc t u ⊆ S := fun z hz => (hu z hz).1
    have hiff := ode_endpoints (f := A.bundle i ∘ f) (g := A.bundle i ∘ g) hL
      (inf_le_sup (a := t) (b := u))
      (fun z hz => ⟨(hu z hz).2.1.2,
        (hf.phase_deriv (hsub hz) (hu z hz).2.1.1).mono hsub⟩)
      (fun z hz => ⟨(hu z hz).2.2.2,
        (hg.phase_deriv (hsub hz) (hu z hz).2.2.1).mono hsub⟩)
    have hev : A.bundle i (f u) = A.bundle i (g u) := by
      rcases le_total t u with htu|hut
      · rw [inf_eq_left.mpr htu, sup_eq_right.mpr htu] at hiff
        exact hiff.mp (congrArg (A.bundle i) he)
      rw [inf_eq_right.mpr hut, sup_eq_left.mpr hut] at hiff
      exact hiff.mpr (congrArg (A.bundle i) he)
    have hgu := (hu u right_mem_uIcc).2
    exact iff_of_true he ((A.bundle i).injOn hgu.1.1 hgu.2.1 hev)
  have hn : ∀ᶠ u in 𝓝[S] t, f u ≠ g u :=
    not_frequently.mp fun hh => he (tendsto_nhds_unique_of_frequently_eq
      (hf.cont t ht).tendsto (hg.cont t ht).tendsto hh)
  exact hn.mono fun u hu => iff_of_false he hu

end PhysicalAtlas
end Vacuum.Global
