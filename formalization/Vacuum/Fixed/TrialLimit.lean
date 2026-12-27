module

public import Vacuum.Fixed.GeometricCut
public import Vacuum.Fixed.Radii
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuity and exact closure in the meridian chart

Uniform convergence of the returned expansion suffices for coefficient
continuity even though the coefficients carry high Sobolev weights.
Once the displacement vanishes, (10) gives equality at every height.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Vacuum.Fixed
namespace Zonal

theorem moment_bound {f : ℝ → ℝ} (hf : ContinuousOn f heights) (i : ℕ) :
    (moment f i)^2 ≤ pair f f := by
  obtain ⟨r,hr⟩ := residual hf {i}
  have h := hr.dist
  rw [Finset.sum_singleton] at h
  linarith [pair_nonneg r]

theorem moment_limit {X : Type*} {l : Filter X} {F : X → ℝ → ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f heights) (hc : ∀ᶠ x in l, ContinuousOn (F x) heights)
    (hu : TendstoUniformlyOn F f l heights) (i : ℕ) :
    Tendsto (fun x => moment (F x) i) l (𝓝 (moment f i)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let a := Real.sqrt (ε^2/(8*π))
  have ha : 0 < a := by unfold a; positivity
  have hb : 4*π*a^2 < ε^2 := by
    rw [show a^2 = ε^2/(8*π) from Real.sq_sqrt (by positivity)]
    have ht : 4*π*(ε^2/(8*π)) = ε^2/2 := by field_simp; ring
    rw [ht]
    nlinarith
  filter_upwards [hc,Metric.tendstoUniformlyOn_iff.mp hu a ha] with x hx hh
  have h₁ : ContinuousOn (fun t => f t - F x t) heights := hf.sub hx
  have h₂ : (moment (fun t => f t - F x t) i)^2 < ε^2 :=
    (moment_bound h₁ i).trans_lt
      ((pair_small h₁ (fun t ht => by rw [← Real.dist_eq]; exact (hh t ht).le)).trans_lt hb)
  rw [moment_sub hf hx] at h₂
  rw [dist_comm,Real.dist_eq]
  exact lt_of_pow_lt_pow_left₀ 2 he.le (by rwa [sq_abs])

end Zonal
open Zonal

namespace Meridian.Cut
variable {v : Cut} {g : ℝ → ℝ} {e : ℝ}

theorem Trial.exact (h : Trial v g e) (hz : ∀ x ∈ heights, v.d x = 0) :
    EqOn g v.input heights := by
  have hp (x) (hx : x ∈ strip) : v.p x = 0 :=
    (h.regular.2.2.1 x hx).unique
      ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (Icc_mem_nhds hx.1 hx.2) hz))
  have hi : strip ⊆ {x ∈ heights | g x = v.input x} := by
    intro x hx
    have hp₁ : v.p₁ x = 0 :=
      (h.regular.2.2.2 x hx).unique
        ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
          (eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) hp))
    refine ⟨Ioo_subset_Icc_self hx,?_⟩
    rw [h.formula _ hx]
    simp [expansion,input,Data.changed,Data.K,Data.K₁,Data.h,lap,
      hz x (Ioo_subset_Icc_self hx),hp x hx,hp₁]
  have hc := closure_minimal hi (isClosed_Icc.isClosed_eq h.returned h.first)
  unfold strip at hc
  rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)] at hc
  exact fun _ hx => (hc hx).2

end Meridian.Cut
end Vacuum.Fixed
