module

public import Vacuum.Repair.Space
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Finite Cartesian derivatives in three variables
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

variable {m n : ℕ} {f g : Scalar} {x : Space}

theorem diff_regular (hf : ContDiff ℝ m f) (i : Index) (hn : n+1 ≤ m) :
    ContDiff ℝ n (diff i f) := by
  have hd : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by exact_mod_cast hn)
  exact hd.clm_apply contDiff_const

theorem jet_regular (hf : ContDiff ℝ m f) (w : Word) (hn : n + w.length ≤ m) :
    ContDiff ℝ n (jet w f) := by
  induction w generalizing n with
  | nil => exact hf.of_le (by simp at hn; exact_mod_cast hn)
  | cons i w ih =>
    rw [List.length_cons] at hn
    exact diff_regular (ih (n := n+1) (by omega)) i le_rfl

theorem jet_continuous (hf : ContDiff ℝ m f) (w : Word) (h : w.length ≤ m) :
    Continuous (jet w f) :=
  (jet_regular hf w (n := 0) (by simpa)).continuous

theorem jet_differentiable (hf : ContDiff ℝ m f) (w : Word) (h : w.length < m) :
    Differentiable ℝ (jet w f) :=
  (jet_regular hf w (n := 1) (by omega)).differentiable (by norm_num)

theorem diff_smooth (hf : ContDiff ℝ ∞ f) (i : Index) : ContDiff ℝ ∞ (diff i f) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

theorem jet_smooth (hf : ContDiff ℝ ∞ f) (w : Word) : ContDiff ℝ ∞ (jet w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact diff_smooth ih i

theorem lap_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lap f) :=
  ContDiff.sum fun i _ => diff_smooth (diff_smooth hf i) i

theorem diff_compact (hf : HasCompactSupport f) (i : Index) : HasCompactSupport (diff i f) :=
  (hf.fderiv ℝ).comp_left (g := fun L : Space →L[ℝ] ℝ => L (axis i)) rfl

theorem jet_compact (hf : HasCompactSupport f) (w : Word) : HasCompactSupport (jet w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact diff_compact ih i

theorem jet_local (h : f =ᶠ[𝓝 x] g) (w : Word) :
    jet w f =ᶠ[𝓝 x] jet w g := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    exact congrArg (fun L : Space →L[ℝ] ℝ => L (axis i)) hy

@[simp] theorem diff_const (c : ℝ) (i : Index) : diff i (fun _ => c) = 0 := by
  funext x
  simp [diff]

@[simp] theorem diff_zero (i : Index) : diff i 0 = 0 := diff_const _ _

@[simp] theorem jet_zero (w : Word) : jet w 0 = 0 := by
  induction w <;> simp [*]

theorem jet_outside {R : ℝ} (hf : ∀ x : Space, R < ‖x‖ → f x = 0)
    (w : Word) (hx : R < ‖x‖) : jet w f x = 0 := by
  have h : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact hf y hy
  simpa using (jet_local h w).eq_of_nhds

theorem diff_sub (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Index) :
    diff i (f-g) = diff i f - diff i g := by
  funext x
  rw [diff, fderiv_sub (hf x) (hg x)]
  rfl

theorem diff_add (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Index) :
    diff i (f+g) = diff i f + diff i g := by
  funext x
  rw [diff, fderiv_add (hf x) (hg x)]
  rfl

theorem lap_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    lap (f-g) = lap f - lap g := by
  funext x
  simp only [lap, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diff_sub (hf.differentiable (by simp)) (hg.differentiable (by simp)),
    diff_sub ((diff_smooth hf i).differentiable (by simp))
      ((diff_smooth hg i).differentiable (by simp))]
  rfl

end Vacuum.Repair
