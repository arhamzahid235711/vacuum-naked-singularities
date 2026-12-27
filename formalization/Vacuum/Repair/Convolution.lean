module

public import Vacuum.Repair.Shell
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Scalar convolution, exchange of derivatives, and cancellation
-/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real
namespace Vacuum.Repair

def conv (f g : Scalar) : Scalar := convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume

variable {m : ℕ} {f g h : Scalar}

lemma conv_apply (f g : Scalar) (x : Space) :
    conv f g x = ∫ y, f y * g (x-y) := convolution_mul

lemma conv_swap (f g : Scalar) (x : Space) :
    conv f g x = ∫ y, f (x-y) * g y := convolution_mul_swap

lemma conv_comm (f g : Scalar) : conv f g = conv g f := by
  funext x
  rw [conv_swap, conv_apply]
  simp_rw [mul_comm]

lemma conv_integrable (hf : Continuous f) (hc : HasCompactSupport f) (hg : Continuous g)
    (x : Space) : Integrable (fun y => f y * g (x-y)) :=
  hc.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hf hg.locallyIntegrable x

lemma conv_integrable' (hf : Continuous f) (hg : Continuous g) (hc : HasCompactSupport g)
    (x : Space) : Integrable (fun y => f y * g (x-y)) :=
  hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf.locallyIntegrable hg x

lemma conv_smooth (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hg : Continuous g) :
    ContDiff ℝ ∞ (conv f g) := by
  rw [conv_comm]
  exact hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hg.locallyIntegrable hf

lemma diff_conv_right (hf : Continuous f) (hc : HasCompactSupport g)
    (hg : ContDiff ℝ 1 g) (i : Index) : diff i (conv f g) = conv f (diff i g) := by
  funext x
  have hd := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (μ := volume) hf.locallyIntegrable hg x
  have hi := (hc.fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.mul ℝ ℝ).precompR Space) (μ := volume)
    hf.locallyIntegrable (hg.continuous_fderiv one_ne_zero) x
  rw [diff, conv, hd.fderiv, convolution_def, ContinuousLinearMap.integral_apply hi]
  rfl

lemma jet_conv_right (hf : Continuous f) (hg : ContDiff ℝ m g) (hc : HasCompactSupport g)
    (w : Word) (hw : w.length ≤ m) : jet w (conv f g) = conv f (jet w g) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.length_cons] at hw
    rw [jet_cons, ih (by omega)]
    exact diff_conv_right hf (jet_compact hc w)
      (by simpa using jet_regular hg w (n := 1) (by omega)) i

lemma jet_conv (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hg : Continuous g)
    (w : Word) : jet w (conv f g) = conv (jet w f) g := by
  rw [conv_comm, jet_conv_right hg (contDiff_infty.mp hf w.length) hc w le_rfl, conv_comm]

lemma jet_conv_split (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ m g) (hk : HasCompactSupport g) (u v : Word) (hv : v.length ≤ m) :
    jet (u ++ v) (conv f g) = conv (jet u f) (jet v g) := by
  rw [jet_append, jet_conv_right hf.continuous hg hk v hv,
    jet_conv hf hc (jet_continuous hg v hv)]

lemma conv_const (f : Scalar) (c : ℝ) :
    conv f (fun _ => c) = fun _ => (∫ x, f x) * c := by
  funext x
  rw [conv_apply, integral_mul_const]

lemma jet_const (c : ℝ) (w : Word) (hw : w ≠ []) : jet w (fun _ => c) = 0 := by
  induction w with
  | nil => contradiction
  | cons i w ih =>
    by_cases h : w = []
    · simp [h]
    · rw [jet_cons, ih h, diff_zero]

lemma jet_cancel (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (w : Word)
    (hw : w ≠ []) : (∫ x, jet w f x) = 0 := by
  have hh := jet_conv hf hc (continuous_const (y := (1:ℝ))) w
  rw [conv_const, conv_const] at hh
  rw [jet_const _ _ hw] at hh
  simpa using (congrFun hh (0:Space)).symm

lemma conv_sub_left (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hc : HasCompactSupport h) :
    conv (f-g) h = conv f h - conv g h := by
  funext x
  simp only [Pi.sub_apply, conv_apply, sub_mul]
  rw [integral_sub (conv_integrable' hf hh hc x) (conv_integrable' hg hh hc x)]

lemma conv_sub_right (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : Continuous g) (hh : Continuous h) :
    conv f (g-h) = conv f g - conv f h := by
  rw [conv_comm, conv_sub_left hg hh hf hc, conv_comm g, conv_comm h]

lemma conv_cancellation (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : Continuous g) (hz : (∫ y, f y) = 0) (x : Space) :
    conv f g x = ∫ y, f y * (g (x-y) - g x) := by
  rw [show (∫ y, f y * (g (x-y) - g x)) = conv f (g - fun _ => g x) x from rfl,
      conv_sub_right hf hc hg continuous_const, conv_const]
  simp [hz]

lemma lap_conv (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hg : Continuous g) :
    lap (conv f g) = conv (lap f) g := by
  funext x
  change (∑ i, jet [i,i] (conv f g) x) = _
  simp only [jet_conv hf hc hg, conv_apply, lap, Finset.sum_mul]
  rw [integral_finsetSum]
  · rfl
  intro i _
  exact conv_integrable (jet_smooth hf [i,i]).continuous (jet_compact hc [i,i]) hg x

end Vacuum.Repair
