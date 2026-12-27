module

public import Vacuum.Repair.BoxPrincipal

/-!
# Every reduced solution satisfies the symmetric Ricci equation in its own chart
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

variable {T R : ℝ} {p : Space} {U : Column Entry} {x : Vec}

lemma P_add {f g : Scalar4} (a : Four) (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) :
    P a (fun y => f y + g y) x = P a f x + P a g x :=
  D_add _ (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))

lemma box_mean {f g : Scalar4} {c : ℝ} (q : Quads)
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) :
    box4 q (fun y => c + (f y + g y)/2) x =
      (box4 q f x + box4 q g x)/2 := by
  have he (l : Four) : P l (fun y => c + (f y + g y)/2) =ᶠ[𝓝 x]
      fun y => (P l f y + P l g y)/2 := by
    filter_upwards [hf,hg] with y hs ht
    rw [P_add _ contDiffAt_const ((hs.add ht).div_const 2),P_half _ (hs.add ht),P_add _ hs ht]
    simp [P]
  simp only [box4,← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have hs := P_smooth l hf.self_of_nhds
  have ht := P_smooth l hg.self_of_nhds
  rw [P_congr k (he l),P_half k (hs.add ht),P_add k hs ht]
  ring

namespace Reduced
variable (h : Reduced T p R U)
include h

lemma component_wave (hx : x ∈ h.M.domain) (i j : Four) :
    box4 (current U x) (fun y => current U y (i,j)) x = source i j (datum U x) := by
  obtain ⟨z,rfl⟩ := pack.surjective x
  have hz := pack_mem.mp hx
  change box4 _ (U (i,j) ∘ pack.symm) _ = _
  rw [current_pack,box_wave (h.good z hz) hz (h.solves.regular _),h.solves.equation z hz,
    datum_pack]
  change upper 0 0 (evaluate U z) *
    (source i j (arguments U z) / upper 0 0 (evaluate U z)) = _
  exact mul_div_cancel₀ _ (h.good z hz).timelike.ne

lemma metric_wave (hx : x ∈ h.M.domain) (i j : Four) :
    box4 (current U x) (ge h.M i j) x = (source i j (datum U x)+source j i (datum U x))/2 := by
  have hs (k) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (fun u => current U u k) y :=
    (h.M.isOpen.eventually_mem hx).mono fun _ hy => h.current_component hy k
  rw [h.ge_eq,box_mean _ (hs _) (hs _),h.component_wave hx,h.component_wave hx]

theorem reduced_ricci (hx : x ∈ h.M.domain) (i j : Four) :
    ricc h.M i j x = (P i (gauge U j) x + P j (gauge U i) x)/2 := by
  have he : ricc h.M j i x = ricc h.M i j x := ricci_symm hx _ _
  have ha := h.ricci_identity hx i j
  have hb := h.ricci_identity hx j i
  rw [h.metric_wave hx,he] at ha
  rw [h.metric_wave hx] at hb
  linear_combination ha/4 + hb/4

end Reduced

end Einstein
end Vacuum.Repair
