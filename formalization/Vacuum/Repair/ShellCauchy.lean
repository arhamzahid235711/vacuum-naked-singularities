module

public import Vacuum.Repair.LaunchComparison

/-!
# Uniform Cauchy control of all retained spacetime jets on a fixed physical annulus
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

variable {n : ℕ} {α d r L C K : ℝ} {D : Data}

lemma two_scale_limit (hd : 0 < d) (_hr : 0 < r) (K C : ℝ) :
    Tendsto (fun z : ℝ × ℝ => K*(C*(z.1/r)^d + C*(z.2/r)^d))
      (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun z : ℝ × ℝ => K*(C*(z.1/r)^d + C*(z.2/r)^d)) := by
    fun_prop
  have he := hc.continuousAt (x:=0)
  unfold ContinuousAt at he
  simpa [Real.zero_rpow hd.ne'] using he

theorem fixed_annulus_cauchy (hn : 2 ≤ n) :
    ∃ δ > (0:ℝ), ∀ α d L C (D : Data), 0 < d → 0 ≤ C → C ≤ δ →
    ∀ r, 0 < r → r < L/2 → ∀ ε > (0:ℝ), ∃ b > (0:ℝ),
    ∀ a a', 0 < a → a < b → 0 < a' → a' < b →
    ∀ A B, SpatialRepair (n+6) α d a L C D A → SpatialRepair (n+6) α d a' L C D B →
    ∀ p, ‖p‖ = 1 → ∀ m l e e' M N, Realized m 1 (3/16) e (zoom r p A) M →
      Realized l 1 (3/16) e' (zoom r p B) N →
      ∀ z : Event, |z.1| ≤ 1/100 → ‖z.2‖ ≤ 1/8 → Jets n ε M N (pack z) := by
  obtain ⟨δ,hδ,K,hK,h⟩ := annular_comparison hn
  refine ⟨δ,hδ,?_⟩
  intro α d L C D hd hc hc' r hr hr' ε hε
  have ht := (two_scale_limit hd hr K C).eventually (gt_mem_nhds hε)
  obtain ⟨b,hb,hu⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨min (r/4) b,lt_min (by positivity) hb,?_⟩
  intro a a' ha ha' hk hk' A B hA hB p hp m l e e' M N hM hN z hz hx
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ha'
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hk'
  have ht' : K*(C*(a/r)^d + C*(a'/r)^d) < ε := by
    apply hu (a:=(a,a'))
    rw [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos ha,abs_of_pos hk]
    exact max_lt h₂ h₄
  have hh := h _ _ _ _ _ _ _ _ _ _ hA hB ha hk hc hc' hc hc' r (by linarith) (by linarith)
    hr' p hp _ _ _ _ _ _ hM hN z hz hx
  exact fun i j v hv => (hh i j v hv).trans ht'.le

end Einstein
end Vacuum.Repair
