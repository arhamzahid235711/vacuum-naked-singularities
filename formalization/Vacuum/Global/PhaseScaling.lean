module

public import Vacuum.Global.SmoothFlow
public import Vacuum.Global.ODEGerm

/-!
# Phase scaling and uniqueness along one reference trajectory

Only the reference solution needs a regular field in a neighborhood.
The competing curve can use a different coordinate chart near every
point as long as its derivative solves the same coordinate equation.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

theorem ode_match {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β : ℝ → E} {F : E → E} {S : Set ℝ} {a : ℝ}
    (hs : IsPreconnected S) (ha : a ∈ S) (he : α a = β a)
    (hF : ∀ t ∈ S, ContDiffAt ℝ 1 F (α t))
    (hα : ∀ t ∈ S, HasDerivWithinAt α (F (α t)) S t)
    (hβ : ∀ t ∈ S, HasDerivWithinAt β (F (β t)) S t) : EqOn α β S := by
  intro b hb
  refine (interval_iff hs (P := fun t => α t = β t) ?_ ha hb).mp he
  intro t ht
  by_cases ht' : α t = β t
  · have h := ode_germ hs ht (hF t ht) ht'
      (eventually_mem_nhdsWithin.mono hα) (eventually_mem_nhdsWithin.mono hβ)
    exact h.mono fun _ hz => iff_of_true ht' hz
  have hn : ∀ᶠ u in 𝓝[S] t, α u ≠ β u :=
    not_frequently.mp fun hh => ht' (tendsto_nhds_unique_of_frequently_eq
      (hα t ht).continuousWithinAt.tendsto (hβ t ht).continuousWithinAt.tendsto hh)
  exact hn.mono fun _ hz => iff_of_false ht' hz

namespace CoordinateData
abbrev Phase := R4 × R4

def scaleV (s : ℝ) : Phase →L[ℝ] Phase :=
  (ContinuousLinearMap.fst ℝ R4 R4).prod (s • ContinuousLinearMap.snd ℝ R4 R4)

@[simp] theorem scaleV_apply (s : ℝ) (z : Phase) : scaleV s z = (z.1,s • z.2) := rfl

variable {D : CoordinateData} {p : R4} {α : ℝ → Phase} {t : ℝ}

theorem spray_scaled (D : CoordinateData) (s : ℝ) (z : Phase) :
    scaleV s (s • D.spray z) = D.spray (scaleV s z) := by
  simp [spray,acceleration]

theorem scale_segment {r s : ℝ}
    (hα : HasDerivAt α (D.spray (α (r+s*t))) (r+s*t)) :
    HasDerivAt (fun u => scaleV s (α (r+s*u))) (D.spray (scaleV s (α (r+s*t)))) t := by
  have h := hα.scomp t (((hasDerivAt_id' t).const_mul s).const_add r)
  rw [mul_one] at h
  rw [← spray_scaled]
  exact (scaleV s).hasFDerivAt.comp_hasDerivAt t h

theorem spray_C3 (h : ContDiffAt ℝ 3 D.Γ p) (v : R4) :
    ContDiffAt ℝ 3 D.spray (p,v) := by
  have hΓ := h.comp (p,v) contDiffAt_fst
  exact contDiffAt_snd.prodMk ((hΓ.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).neg

end CoordinateData
end Vacuum.Global
