module

public import Vacuum.Geometry.RoundScalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The two directions of the elliptic estimate. For the incoming shape
use the bound on the scalar gradient to recover the shear. For the
outgoing shape use the gradient of the shear to recover the trace and
twist simultaneously. The angular error source is the explicit one
derived from the metric, physical frame and curvature.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Filter Complex MeasureTheory

variable {f g h : Section}

theorem density_nonneg (f : Section) (z : Point) : 0 ≤ density f z :=
  mul_nonneg (sq_nonneg _) (normSq_nonneg _)

theorem density_triangle (f g : Section) (z : Point) :
    density (f+g) z ≤ 2*density f z + 2*density g z := by
  unfold density
  rw [Pi.add_apply,mul_left_comm (2:ℝ),mul_left_comm (2:ℝ),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp only [normSq_apply,add_re,add_im]
  nlinarith [sq_nonneg ((f z).re-(g z).re),sq_nonneg ((f z).im-(g z).im)]

theorem density_neg (f : Section) : density (-f) = density f := by
  funext z
  simp [density]

def finite (f : Section) := Continuous f ∧ Integrable (density f) volume

theorem finite.neg (hf : finite f) : finite (-f) :=
  ⟨hf.1.neg,by rw [density_neg]; exact hf.2⟩

theorem finite.add (hf : finite f) (hg : finite g) : finite (f+g) := by
  have hh := hf.1.add hg.1
  have hs : Continuous scale := continuous_iff_continuousAt.mpr fun _ =>
    (scale_reg _ 0).continuousAt
  have hd : Continuous (density (f+g)) :=
    (hs.pow 2).mul (continuous_normSq.comp hh)
  refine ⟨hh,((hf.2.const_mul 2).add (hg.2.const_mul 2)).mono' hd.aestronglyMeasurable ?_⟩
  exact Eventually.of_forall fun z =>
    (Real.norm_of_nonneg (density_nonneg _ _)).trans_le (density_triangle f g z)

theorem finite.diff (hf : finite f) (hg : finite g) : finite (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mass_add (hf : finite f) (hg : finite g) : mass (f+g) ≤ 2*mass f + 2*mass g := by
  apply (integral_mono (hf.add hg).2 ((hf.2.const_mul 2).add (hg.2.const_mul 2))
    (density_triangle f g)).trans_eq
  simp only [mass,Pi.add_apply,integral_add (hf.2.const_mul 2) (hg.2.const_mul 2),
    integral_const_mul]

theorem mass_sub (hf : finite f) (hg : finite g) : mass (f-g) ≤ 2*mass f + 2*mass g := by
  rw [sub_eq_add_neg]
  apply (mass_add hf hg.neg).trans_eq
  simp only [mass,density_neg]

theorem admissible.lower {m : ℝ} (hf : admissible m f) : finite (lower m f) := by
  obtain ⟨_,h⟩ := hf
  exact ⟨h.lower_cont,h.lower_integrable⟩

theorem admissible.raise (hf : admissible 0 f) : finite (raiseScalar f) := by
  obtain ⟨_,h⟩ := hf
  have hp : Continuous weight := continuous_iff_continuousAt.mpr fun z =>
    (weight_reg z 0).continuousAt
  have hh (i : Fin 2) : Continuous (D (dir i) f) :=
    continuous_iff_continuousAt.mpr fun z => (D_diff _ (h.regular z)).continuousAt
  exact ⟨(continuous_ofReal.comp hp).mul ((hh 0).add (continuous_const.mul (hh 1))),
    h.raise_integrable⟩

theorem estimates (hf : admissible 2 f) (hg : admissible 0 g)
    (he : lower 2 f = raiseScalar g + h) :
    finite h ∧
    energy 2 f + 2*mass f ≤ 2*energy 0 g + 2*mass h ∧
    energy 0 g ≤ 2*(energy 2 f + 2*mass f) + 2*mass h := by
  have hh : finite h := by simpa [he] using hf.lower.diff hg.raise
  refine ⟨hh,?_,?_⟩
  · rw [← hodge hf,he,← raise_hodge hg]
    exact mass_add hg.raise hh
  · have hu := mass_sub hf.lower hh
    rw [hodge hf,he,add_sub_cancel_right,raise_hodge hg] at hu
    exact hu

theorem geometric_estimates {M : Lorentz} {E : Tetrad} {a : Slot} {u v : ℝ}
    (h : ∀ z, OpticalAt M E (place u v z)) (hv : M.IsVacuum)
    (ha : Normal a) (hu : u < v) (hr : admissible 2 (shear M E a u v))
    (ht : admissible 0 (scalar M E a u v)) :
    let S := shear M E a u v
    let T := scalar M E a u v
    let R := source M E a u v
    finite R ∧
    energy 2 S + 2*mass S ≤ 2*energy 0 T + 2*mass R ∧
    realEnergy (fun y => (T y).re) + realEnergy (fun y => (T y).im) ≤
      2*(energy 2 S + 2*mass S) + 2*mass R := by
  have he := estimates hr ht (codazzi h hv ha hu)
  exact ⟨he.1,he.2.1,(split_energy ht).symm.trans_le he.2.2⟩

end Vacuum.Geometry.Spin.Spherical.Round
