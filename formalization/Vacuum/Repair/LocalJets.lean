module

public import Vacuum.Repair.SmoothSolution

/-!
# Local coordinate differentiability without extending across the puncture
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

variable {m n : ℕ} {x : Space} {f g : Scalar} {s t : ℝ}

lemma diff_regular_at (hf : ContDiffAt ℝ m f x) (i : Index) (hm : n+1 ≤ m) :
    ContDiffAt ℝ n (diff i f) x :=
  (hf.fderiv_right (m := (n : WithTop ℕ∞)) (by exact_mod_cast hm)).clm_apply contDiffAt_const

lemma jet_regular_at (hf : ContDiffAt ℝ m f x) (w : Word) (hm : n+w.length ≤ m) :
    ContDiffAt ℝ n (jet w f) x := by
  induction w generalizing n with
  | nil => exact hf.of_le (by simp at hm; exact_mod_cast hm)
  | cons i w ih =>
    rw [List.length_cons] at hm
    exact diff_regular_at (ih (n := n+1) (by omega)) i le_rfl

lemma jet_differentiable_at (hf : ContDiffAt ℝ m f x) (w : Word) (hm : w.length < m) :
    DifferentiableAt ℝ (jet w f) x :=
  (jet_regular_at hf w (n := 1) (by omega)).differentiableAt (by simp)

lemma jet_add_at (hf : ContDiffAt ℝ m f x) (hg : ContDiffAt ℝ m g x) (w : Word)
    (hw : w.length ≤ m) : jet w (f+g) x = jet w f x + jet w g x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [List.length_cons] at hw
    have he : jet w (f+g) =ᶠ[𝓝 x] jet w f + jet w g := by
      filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with y hy hy'
      exact ih hy hy' (by omega)
    simp only [jet_cons,diff,he.fderiv_eq,
      ((jet_differentiable_at hf w hw).hasFDerivAt.add
        (jet_differentiable_at hg w hw).hasFDerivAt).fderiv]
    rfl

lemma diff_mul_at (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Index) :
    diff i (f*g) x = (diff i f * g + f * diff i g) x := by
  rw [diff,(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  change f x * diff i g x + g x * diff i f x = diff i f x * g x + f x * diff i g x
  ring

lemma jet_mul_last_at (hf : ContDiffAt ℝ (m+1:ℕ) f x) (hg : ContDiffAt ℝ (m+1:ℕ) g x)
    (w : Word) (i : Index) (hw : w.length ≤ m) :
    jet (w++[i]) (f*g) x = jet w (diff i f * g) x + jet w (f * diff i g) x := by
  have he : jet [i] (f*g) =ᶠ[𝓝 x] diff i f * g + f * diff i g := by
    filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with y hy hy'
    exact diff_mul_at (hy.differentiableAt (by simp)) (hy'.differentiableAt (by simp)) i
  have hf' := diff_regular_at hf i (n := m) le_rfl
  have hg' := diff_regular_at hg i (n := m) le_rfl
  rw [jet_append,(jet_local he w).eq_of_nhds]
  exact jet_add_at (f := diff i f * g) (g := f * diff i g)
    (hf'.mul (hg.of_le (by simp))) ((hf.of_le (by simp)).mul hg') w hw

lemma diff_dilate_at (hf : DifferentiableAt ℝ f (t • x)) (c : ℝ) (i : Index) :
    diff i (dilate t c f) x = c*t * diff i f (t • x) := by
  have h := ((hf.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul t)).const_mul c)
  unfold diff dilate
  erw [h.fderiv]
  simp [mul_assoc]

lemma jet_dilate_at (hf : ContDiffAt ℝ m f (t • x)) (c : ℝ) (w : Word)
    (hw : w.length ≤ m) :
    jet w (dilate t c f) x = c*t^w.length * jet w f (t • x) := by
  induction w generalizing x with
  | nil => simp [dilate]
  | cons i w ih =>
    rw [List.length_cons] at hw
    have he : jet w (dilate t c f) =ᶠ[𝓝 x] dilate t (c*t^w.length) (jet w f) := by
      have ht : Tendsto (fun y : Space => t • y) (𝓝 x) (𝓝 (t • x)) :=
        (continuous_const_smul t).continuousAt
      filter_upwards [ht.eventually (hf.eventually (by simp))] with y hy
      exact ih hy (by omega)
    change jet [i] (jet w (dilate t c f)) x = _
    rw [(jet_local he [i]).eq_of_nhds, jet_cons, jet_nil,
      diff_dilate_at (jet_differentiable_at hf w hw), List.length_cons, pow_succ, mul_assoc c]
    rfl

lemma dilate_regular_at (hf : ContDiffAt ℝ m f (t • x)) (c : ℝ) :
    ContDiffAt ℝ m (dilate t c f) x :=
  contDiffAt_const.mul (hf.comp x (contDiff_const_smul t).contDiffAt)

end Vacuum.Repair
