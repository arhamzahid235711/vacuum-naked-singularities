module

public import Vacuum.Repair.Data

/-!
# Calculus for finite Cartesian jets
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

variable {f g : Scalar} {m : ℕ}

@[simp] lemma diff_neg (f : Scalar) (i : Index) : diff i (-f) = -diff i f := by
  funext x
  rw [diff, fderiv_neg]
  rfl

lemma diff_smul (hf : Differentiable ℝ f) (c : ℝ) (i : Index) :
    diff i (c • f) = c • diff i f := by
  funext x
  rw [diff, fderiv_const_smul (hf x)]
  rfl

lemma diff_mul (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Index) :
    diff i (f*g) = diff i f * g + f * diff i g := by
  funext x
  rw [diff, ((hf x).hasFDerivAt.mul (hg x).hasFDerivAt).fderiv]
  change f x * diff i g x + g x * diff i f x = diff i f x * g x + f x * diff i g x
  ring

lemma diff_sum {ι : Type*} (s : Finset ι) (F : ι → Scalar) (hF : ∀ j ∈ s, Differentiable ℝ (F j))
    (i : Index) : diff i (fun x => ∑ j ∈ s, F j x) = fun x => ∑ j ∈ s, diff i (F j) x := by
  funext x
  have hh := HasFDerivAt.fun_sum (A := F) (u := s) (fun j hj => (hF j hj x).hasFDerivAt)
  rw [diff, hh.fderiv]
  simp [diff]

lemma second (hf : ContDiff ℝ 2 f) (i j : Index) (x : Space) :
    diff i (diff j f) x = fderiv ℝ (fderiv ℝ f) x (axis i) (axis j) := by
  have hh : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd := (hh.differentiable one_ne_zero x).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (axis j) x)
  unfold diff
  rw [hd.fderiv]
  simp

lemma diff_comm (hf : ContDiff ℝ 2 f) (i j : Index) : diff i (diff j f) = diff j (diff i f) := by
  funext x
  rw [second hf, second hf]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _

@[simp] lemma jet_neg (f : Scalar) (w : Word) : jet w (-f) = -jet w f := by
  induction w <;> simp [*]

lemma jet_smul (hf : ContDiff ℝ m f) (c : ℝ) (w : Word) (hw : w.length ≤ m) :
    jet w (c • f) = c • jet w f := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.length_cons] at hw
    rw [jet_cons, ih (by omega), diff_smul (jet_differentiable hf w hw)]
    rfl

lemma jet_add (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) (w : Word) (hw : w.length ≤ m) :
    jet w (f+g) = jet w f + jet w g := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.length_cons] at hw
    rw [jet_cons, ih (by omega), diff_add (jet_differentiable hf w hw) (jet_differentiable hg w hw)]
    rfl

lemma jet_sub (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) (w : Word) (hw : w.length ≤ m) :
    jet w (f-g) = jet w f - jet w g := by rw [sub_eq_add_neg, jet_add (g := -g) hf hg.neg w hw, jet_neg,
    sub_eq_add_neg]

lemma jet_comm_diff (hf : ContDiff ℝ m f) (i : Index) (w : Word) (hw : w.length < m) :
    jet w (diff i f) = diff i (jet w f) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [List.length_cons] at hw
    have h : ContDiff ℝ 2 (jet w f) := by
      simpa using jet_regular hf w (n := 2) (by omega)
    rw [jet_cons, ih (by omega), diff_comm h j i]
    rfl

lemma jet_comm_diff_smooth (hf : ContDiff ℝ ∞ f) (i : Index) (w : Word) :
    jet w (diff i f) = diff i (jet w f) :=
  jet_comm_diff (contDiff_infty.mp hf (w.length+1)) i w (by omega)

end Vacuum.Repair
