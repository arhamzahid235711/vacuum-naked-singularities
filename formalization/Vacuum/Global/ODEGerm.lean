module

public import Vacuum.Global.LiftGeodesic

/-!
# Local uniqueness from an affine phase limit

Only smoothness of the coordinate spray at the chosen phase is used.
Other parts of the spacetime may fail to satisfy a Lipschitz estimate.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α β : ℝ → E} {F : E → E} {S : Set ℝ} {t : ℝ} {p : E}

theorem ode_germ (hs : IsPreconnected S) (ht : t ∈ S)
    (hF : ContDiffAt ℝ 1 F (α t)) (he : α t = β t)
    (hα : ∀ᶠ u in 𝓝[S] t, HasDerivWithinAt α (F (α u)) S u)
    (hβ : ∀ᶠ u in 𝓝[S] t, HasDerivWithinAt β (F (β u)) S u) :
    α =ᶠ[𝓝[S] t] β := by
  obtain ⟨K,V,hV,hL⟩ := hF.exists_lipschitzOnWith
  have ha : ∀ᶠ u in 𝓝[S] t, α u ∈ V :=
    (hα.self_of_nhdsWithin ht).continuousWithinAt.tendsto.eventually hV
  have hb : ∀ᶠ u in 𝓝[S] t, β u ∈ V :=
    (hβ.self_of_nhdsWithin ht).continuousWithinAt.tendsto.eventually (he ▸ hV)
  filter_upwards [near_spans hs ht ((ha.and hα).and (hb.and hβ))] with u hu
  have hsub : uIcc t u ⊆ S := fun z hz => (hu z hz).1
  have hu' := ode_endpoints (f := α) (g := β) hL (inf_le_sup (a := t) (b := u))
    (fun z hz => ⟨(hu z hz).2.1.1, (hu z hz).2.1.2.mono hsub⟩)
    (fun z hz => ⟨(hu z hz).2.2.1, (hu z hz).2.2.2.mono hsub⟩)
  rcases le_total t u with h|h
  · rw [inf_eq_left.mpr h,sup_eq_right.mpr h] at hu'
    exact hu'.mp he
  rw [inf_eq_right.mpr h,sup_eq_left.mpr h] at hu'
  exact hu'.mpr he

def fillInitial (p : E) (α : ℝ → E) (t : ℝ) := if t = 0 then p else α t

theorem fill_deriv (hF : ContinuousAt F p)
    (hl : Tendsto α (𝓝[>] 0) (𝓝 p))
    (hd : ∀ᶠ u in 𝓝[>] (0 : ℝ), HasDerivAt α (F (α u)) u) :
    ∀ᶠ u in 𝓝[≥] (0 : ℝ),
      HasDerivWithinAt (fillInitial p α) (F (fillInitial p α u)) (Ici 0) u := by
  let γ := fillInitial p α
  have h₀ : γ 0 = p := ite_eq_left rfl
  have hc : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)) := by
    rw [h₀]
    apply hl.congr'
    filter_upwards [eventually_mem_nhdsWithin] with u hu
    exact (ite_eq_right (ne_of_gt hu)).symm
  have dh : ∀ᶠ u in 𝓝[>] (0 : ℝ), HasDerivAt γ (F (γ u)) u := by
    filter_upwards [hd,eventually_mem_nhdsWithin] with u hdu hu
    rw [show γ u = α u from ite_eq_right (ne_of_gt hu)]
    apply hdu.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds (show 0 < u from hu)] with v hv
    exact ite_eq_right hv.ne'
  have hinit := entrance_derivative hc
    ((show ContinuousAt F (γ 0) from h₀.symm ▸ hF).tendsto.comp hc) dh
  obtain ⟨b,hb,h⟩ := (nhdsGT_basis_Ioc 0).eventually_iff.mp dh
  filter_upwards [Icc_mem_nhdsGE hb] with u hu
  rcases hu.1.eq_or_lt with rfl|hp
  · exact hinit
  exact (h (show u ∈ Ioc (0 : ℝ) b from ⟨hp,hu.2⟩)).hasDerivWithinAt

theorem ode_germ_of_limit (hF : ContDiffAt ℝ 1 F p)
    (ha : Tendsto α (𝓝[>] 0) (𝓝 p)) (hb : Tendsto β (𝓝[>] 0) (𝓝 p))
    (hα : ∀ᶠ u in 𝓝[>] (0 : ℝ), HasDerivAt α (F (α u)) u)
    (hβ : ∀ᶠ u in 𝓝[>] (0 : ℝ), HasDerivAt β (F (β u)) u) :
    α =ᶠ[𝓝[>] 0] β := by
  have h := ode_germ isPreconnected_Ici self_mem_Ici
    (show ContDiffAt ℝ 1 F (fillInitial p α 0) by simpa [fillInitial])
    (by simp [fillInitial]) (fill_deriv hF.continuousAt ha hα) (fill_deriv hF.continuousAt hb hβ)
  filter_upwards [h.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self),
    eventually_mem_nhdsWithin] with u hu hu'
  simpa [fillInitial,ne_of_gt hu'] using hu

end Vacuum.Global
