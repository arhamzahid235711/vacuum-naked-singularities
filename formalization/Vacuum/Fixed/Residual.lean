module

public import Vacuum.Fixed.Moment
public import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite harmonic approximation

Subtract the normalized modes one at a time. The final residual is
orthogonal to every polynomial supported on the chosen finite set.
For density we need only the existence of such a set for each
polynomial. No assertion about convergence at individual points is
used in the norm calculation.
-/

@[expose] public section
noncomputable section
open Set Polynomial
namespace Vacuum.Fixed.Zonal

variable {f r : ℝ → ℝ} {s : Finset ℕ}

structure Residual (f r : ℝ → ℝ) (s : Finset ℕ) : Prop where
  cont : ContinuousOn r heights
  moments : ∀ n, moment r n = if n ∈ s then 0 else moment f n
  orth : pair r f = pair r r
  dist : pair r r + ∑ n ∈ s, moment f n ^ 2 = pair f f

theorem diag_sub {g : ℝ → ℝ} (hf : ContinuousOn f heights) (hg : ContinuousOn g heights) :
    pair (fun t => f t-g t) (fun t => f t-g t) = pair f f - 2*pair f g + pair g g := by
  rw [pair_sub hf hg (show ContinuousOn (fun t => f t-g t) heights from hf.sub hg),swap f,swap g,pair_sub hf hg hf,pair_sub hf hg hg,swap g f]
  ring

theorem Residual.next (h : Residual f r s) (hf : ContinuousOn f heights)
    {m : ℕ} (hm : m ∉ s) :
    Residual f (fun t => r t - moment f m*mode m t) (insert m s) := by
  have hc : ContinuousOn (fun t => moment f m*mode m t) heights :=
    continuousOn_const.mul (mode_cont m)
  have he : moment r m = moment f m := by rw [h.moments,ite_eq_right hm]
  have hd : pair (fun t => r t - moment f m*mode m t) (fun t => r t - moment f m*mode m t) =
      pair r r - moment f m ^ 2 := by
    rw [diag_sub h.cont hc,pair_scale_right,pair_scale,pair_scale_right,unit_norm]
    rw [← show moment r m = pair r (mode m) from rfl,he]
    ring
  refine ⟨h.cont.sub hc,?_,?_,?_⟩
  · intro n
    rw [moment_sub h.cont hc, moment_scale,moment_mode,h.moments]
    by_cases hmn : m = n
    · subst n
      simp [hm]
    simp [hmn,Ne.symm hmn]
  · rw [hd,pair_sub h.cont hc hf,h.orth,pair_scale,swap (mode m) f]
    unfold moment
    ring
  rw [hd, Finset.sum_insert hm, ← h.dist]
  ring

theorem residual (hf : ContinuousOn f heights) (s : Finset ℕ) :
    ∃ r, Residual f r s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨f,hf,by simp,rfl,by simp⟩
  | @insert m s hm ih =>
    obtain ⟨r,hr⟩ := ih
    exact ⟨_,hr.next hf hm⟩

theorem finite_support (q : ℝ[X]) :
    ∃ s : Finset ℕ, ∀ r : ℝ → ℝ, ContinuousOn r heights →
      (∀ n ∈ s, moment r n = 0) → pair r (fun t => q.eval t) = 0 := by
  have hq : q ∈ Submodule.span ℝ (range leg) := by rw [span]; simp
  induction hq using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨n,rfl⟩ := hp
    refine ⟨{n},fun r _ hz => ?_⟩
    change pair r (wave n) = 0
    rw [← mode_scale n, pair_scale_right]
    exact mul_eq_zero_of_right _ (hz n (by simp))
  | zero => exact ⟨∅,by simp [pair]⟩
  | add p q _ _ hp hq =>
    obtain ⟨s,hs⟩ := hp
    obtain ⟨t,ht⟩ := hq
    refine ⟨s ∪ t,fun r hr hz => ?_⟩
    have hp := hs r hr fun n hn => hz n (Finset.mem_union_left _ hn)
    have hq := ht r hr fun n hn => hz n (Finset.mem_union_right _ hn)
    simp_rw [eval_add]
    rw [swap,pair_add p.continuous.continuousOn q.continuous.continuousOn hr,
        swap _ r,swap _ r,hp,hq,add_zero]
  | smul a p _ hp =>
    obtain ⟨s,hs⟩ := hp
    refine ⟨s,fun r hr hz => ?_⟩
    simp_rw [eval_smul,smul_eq_mul]
    rw [pair_scale_right,hs r hr hz,mul_zero]

theorem Residual.best (h : Residual f r s) (hf : ContinuousOn f heights)
    {g : ℝ → ℝ} (hg : ContinuousOn g heights) (he : pair r g = 0) :
    pair r r ≤ pair (fun t => f t-g t) (fun t => f t-g t) := by
  have hb := pair_nonneg (fun t => f t-g t-r t)
  rw [diag_sub (show ContinuousOn (fun t => f t-g t) heights from hf.sub hg) h.cont,pair_sub hf hg h.cont,swap f r,swap g r,h.orth,he] at hb
  linarith

end Vacuum.Fixed.Zonal
