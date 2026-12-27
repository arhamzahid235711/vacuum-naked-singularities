module

public import Vacuum.Repair.CompactInput

/-!
# Differentiating a compact source through the actual singular inverse

The derivative can be transferred to the source at every fixed order.
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff
namespace Vacuum.Repair

lemma conv_diff_integrable {f g : Scalar} (hf : LocallyIntegrable f)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (i : Index) :
    diff i (conv f g) = conv f (diff i g) := by
  funext x
  have hd := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (μ := volume) hf hg x
  have hi := (hc.fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.mul ℝ ℝ).precompR Space) (μ := volume)
    hf (hg.continuous_fderiv one_ne_zero) x
  rw [diff, conv, hd.fderiv, convolution_def, ContinuousLinearMap.integral_apply hi]
  rfl

namespace Newton

lemma smooth {f : Scalar} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (potential f) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) kernel_locallyIntegrable hf

theorem differentiated {f : Scalar} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (w : Word) : jet w (potential f) = potential (jet w f) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [jet_cons,ih]
    exact conv_diff_integrable kernel_locallyIntegrable
      ((jet_smooth hf w).of_le (by simp)) (jet_compact hc w) i

end Newton

namespace Potential

variable {U V : Potential} {m : ℕ} {α d a C : ℝ} {w : Word}

lemma Smooth.prolonged (h : Smooth U) (w : Word) : Smooth (prolong w U) :=
  ⟨jet_smooth h.1 w, fun i => jet_smooth (h.2 i) w⟩

lemma Compact.prolonged (h : Compact U) (w : Word) : Compact (prolong w U) :=
  ⟨jet_compact h.1 w,fun i => jet_compact (h.2 i) w⟩

lemma Smooth.newton_smooth (h : Smooth U) (hc : Compact U) : Smooth (newton U) :=
  ⟨Newton.smooth h.1 hc.1,fun i => Newton.smooth (h.2 i) (hc.2 i)⟩

theorem Smooth.newton_jet (h : Smooth U) (hc : Compact U) (w : Word) :
    prolong w (newton U) = newton (prolong w U) := by
  funext x
  exact Prod.ext (congrFun (Newton.differentiated h.1 hc.1 w) x)
    (funext fun i => congrFun (Newton.differentiated (h.2 i) (hc.2 i) w) x)

theorem Smooth.newton_bound (h : Smooth U) (hc : Compact U)
    (ha : 0 < a) (hd : 0 < d) (hd' : d < 1) (hα : 0 < α) (hα' : α < 1)
    (hw : Bound m α (d+2) a C (prolong w U)) :
    Bound (m+2) α d a (Newton.cost m d α * C) (prolong w (newton U)) := by
  rw [h.newton_jet hc]
  exact (inverse ha hd hd' hα hα' hw (hc.prolonged _)).2

end Potential
end Vacuum.Repair
