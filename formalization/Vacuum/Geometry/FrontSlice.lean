module

public import Vacuum.Geometry.AngularIncrement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The front cut integrals of ordinary derivatives and their
dyadically normalized increments. All integrals use the given
affine clock and the angular square, with no angular supremum. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open MeasureTheory Filter Set Calc Shell Complex
open scoped Topology

def FrontContinuous (F : Vec → ℝ) :=
  ∀ v ∈ doubled, ∀ z ∈ disk, ContinuousAt F (place 0 v z)

def FrontSmooth (n : ℕ) (f : Scalar) :=
  ∀ v ∈ doubled, ∀ z ∈ disk, ContDiffAt ℝ n f (place 0 v z)

variable {F G : Vec → ℝ} {f : Scalar} {v : ℝ} {n : ℕ}

theorem atRatio_front (w : RayLabels) : atRatio 0 w = place 0 w.1 w.2 := by
  simp [atRatio]

theorem FrontContinuous.slice_finite (hf : FrontContinuous F) (hv : v ∈ doubled) :
    IntegrableOn (F ∘ place 0 v) disk :=
  ContinuousOn.integrableOn_compact isCompact_Icc fun _ h =>
    ((hf _ hv _ h).comp (place_regular _ _ _ 1).continuousAt).continuousWithinAt

theorem FrontContinuous.finite (hf : FrontContinuous F) :
    IntegrableOn (F ∘ atRatio 0) chartLabels := by
  refine ContinuousOn.integrableOn_compact labels_compact (fun w hw => ?_)
  have ht : ContinuousAt F (atRatio 0 w) := by rw [atRatio_front]; exact hf _ hw.1 _ hw.2
  exact (ht.comp (atRatio_cont 0).continuousAt).continuousWithinAt

theorem FrontContinuous.product (hf : FrontContinuous F) :
    Integrable (F ∘ atRatio 0) ((volume.restrict doubled).prod (volume.restrict disk)) :=
  by rw [Measure.prod_restrict]; exact hf.finite

theorem FrontContinuous.mass (hf : FrontContinuous F) :
    cutMass 0 F = ∫ t in doubled, slice 0 t F := by
  apply (setIntegral_prod _ hf.finite).trans
  simp only [Function.comp_apply,atRatio_front,slice]

theorem FrontContinuous.rows (hf : FrontContinuous F) :
    IntegrableOn (fun v => slice 0 v F) doubled := by
  simpa only [Function.comp_apply,atRatio_front,slice,IntegrableOn] using
    hf.product.integral_prod_left

theorem FrontContinuous.columns (hf : FrontContinuous F) :
    IntegrableOn (fun z => ∫ v in doubled, F (place 0 v z)) disk := by
  simpa only [Function.comp_apply,atRatio_front,IntegrableOn] using hf.product.integral_prod_right

theorem FrontContinuous.exchange (hf : FrontContinuous F) :
    cutMass 0 F = ∫ z in disk, ∫ v in doubled, F (place 0 v z) := by
  have hh := integral_prod_symm _ hf.product
  rw [Measure.prod_restrict] at hh
  apply hh.trans
  simp only [Function.comp_apply,atRatio_front]

theorem FrontContinuous.compare (hf : FrontContinuous F) (hg : FrontContinuous G)
    (he : ∀ v ∈ doubled, ∀ z ∈ disk, F (place 0 v z) ≤ G (place 0 v z)) :
    cutMass 0 F ≤ cutMass 0 G :=
  setIntegral_mono_on hf.finite hg.finite labels_compact.measurableSet fun w hw =>
    by simp only [atRatio_front]; exact he _ hw.1 _ hw.2

theorem FrontSmooth.lower {k : ℕ} (h : FrontSmooth n f) (hk : k ≤ n) : FrontSmooth k f :=
  fun _ hv _ hz => (h _ hv _ hz).of_le (Nat.cast_le.mpr hk)

theorem FrontSmooth.finite (h : FrontSmooth n f) : FrontContinuous (sumSq n f) :=
  fun _ hv _ hz => sumSq_cont (h _ hv _ hz)

theorem FrontSmooth.cuts (h : FrontSmooth n f) : FrontContinuous (cutSq n f) :=
  fun _ hv _ hz => cutSq_cont (h _ hv _ hz)

theorem FrontSmooth.direction (h : FrontSmooth (n+1) f) (i : Slot) : FrontSmooth n (du i f) :=
  fun _ hv _ hz => du_reg (h _ hv _ hz) i

theorem angular_step (h : FrontSmooth (n+1) f) (hv : v ∈ doubled) :
    slice 0 v (cutSq n f) ≤ 2 * slice 0 1 (cutSq n f) +
      (cutWords n).card * (2 * cutMass 0 (sumSq n (du 1 f))) := by
  have hu := (h.lower (Nat.le_succ n)).cuts
  have hd := (h.direction 1).finite
  have hi : (1:ℝ) ∈ doubled := by constructor <;> norm_num
  apply (setIntegral_mono_on (hu.slice_finite hv) (((hu.slice_finite hi).const_mul 2).fun_add
    ((hd.columns.const_mul 2).const_mul (↑(cutWords n).card))) disk_measurable
      (fun z hz => angular_increment hv (fun _ ht => h _ ht _ hz))).trans_eq
  rw [integral_add ((hu.slice_finite hi).const_mul 2) ((hd.columns.const_mul 2).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,hd.exchange]
  rfl

end Vacuum.Geometry.Spin.Spherical.Round
