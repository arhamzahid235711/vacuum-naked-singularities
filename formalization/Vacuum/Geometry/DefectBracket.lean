module

public import Vacuum.Geometry.DefectScale
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
An arbitrary conormal first-order defect remains conormal after
bracketing with the exact spherical generator. The formula separates
the two possible placements of the first derivative.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.Defect

open Complex
open scoped ContDiff

variable {x : Vec} {b : Drift}

theorem conormal_diff (x : Vec) (i : Slot) : DifferentiableAt ℝ (conormal i) x :=
  (conormal_reg i 1 x).differentiableAt one_ne_zero

theorem vector_real (m : Mode) (i : Slot) (hx : x ∈ patch) :
    ContDiffAt ℝ ∞ (fun y => vectorCoeff m y i) x := by
  have he := contDiffAt_pi.mp (m.vector_reg hx.1 ∞)
  fin_cases i
  · exact contDiffAt_const.sub (m.boost.harmonic_reg x ∞)
  · exact he 1
  · exact he 2
  · exact he 3

theorem vector_deriv (m : Mode) (i j : Slot) :
    coeff (fun x => ↑(D (conormal i x) (fun y => vectorCoeff m y j) x)) :=
  coeff.real fun x hx => ((vector_real m j hx).fderiv_right (by simp)).clm_apply
    (conormal_reg i ∞ x)

theorem drift_diff (hb : ∀ i j, DifferentiableAt ℝ (b i j) x) (i : Slot) :
    DifferentiableAt ℝ (drift b i) x :=
  DifferentiableAt.fun_sum fun j _ => (hb i j).fun_smul (conormal_diff x j)

theorem D_cast {f : Vec → ℝ} (hf : DifferentiableAt ℝ f x) (a : Vec) :
    D a (fun y => (f y:ℂ)) x = ↑(D a f x) :=
  DFunLike.congr_fun (ofRealCLM.comp_hasFDerivAt hf.hasFDerivAt).fderiv a

theorem bracket_model (m : Mode) (hx : x ∈ patch) (i : Slot) :
    br m.vector (conormal i) x =
      -(∑ j, D (conormal i x) (fun y => vectorCoeff m y j) x • conormal j x) := by
  let A : Vec → Lie.Mat := fun y _ => vectorCoeff m y
  have he : m.vector = Lie.series conormal A 0 := funext (vector_decomp m)
  have hd : Lie.Diff A x :=
    fun _ j => (vector_real m j hx).differentiableAt (by simp)
  rw [he,Lie.br_series _ hd (conormal_diff x)]
  simp only [conormal_bracket,smul_zero,Finset.sum_const_zero,zero_sub]
  rfl

theorem bracket_drift (m : Mode) (hx : x ∈ patch)
    (hb : ∀ i j, DifferentiableAt ℝ (b i j) x) (i : Slot) :
    br m.vector (drift b i) x =
      (∑ j, D (m.vector x) (b i j) x • conormal j x) -
      ∑ j, b i j x • ∑ k, D (conormal j x) (fun y => vectorCoeff m y k) x • conormal k x := by
  let A : Vec → Lie.Mat := fun y i j => b i j y
  have hd : Lie.Diff A x := hb
  have he : br m.vector (drift b i) x = -br (Lie.series conormal A i) m.vector x := by
    rw [br,br,neg_sub]
    rfl
  have hh (j : Slot) : br (conormal j) m.vector x =
      ∑ k, D (conormal j x) (fun y => vectorCoeff m y k) x • conormal k x := by
    rw [← neg_inj,← bracket_model m hx]
    simp [br]
  rw [he,Lie.br_series _ hd (conormal_diff x),neg_sub]
  simp only [hh]
  rfl

theorem drift_apply (b : Drift) (i : Slot) (f : Scalar) (x : Vec) :
    D (drift b i x) f x = ∑ j, (b i j x:ℂ) * du j f x := by
  simp only [drift,du,D,map_sum,map_smul,real_smul]

theorem bracket_apply (m : Mode) (hx : x ∈ patch)
    (hb : ∀ i j, DifferentiableAt ℝ (b i j) x) (i : Slot) (f : Scalar) :
    D (br m.vector (drift b i) x) f x =
      (∑ j, travel m (velocities.field (i,j) b) x * du j f x) -
      ∑ j, (b i j x:ℂ) * ∑ k,
        ↑(D (conormal j x) (fun y => vectorCoeff m y k) x) * du k f x := by
  have hh (j : Slot) : travel m (velocities.field (i,j) b) x =
      ↑(D (m.vector x) (b i j) x) := D_cast (hb i j) _
  rw [bracket_drift m hx hb]
  simp only [hh,du,D,map_sub,map_sum,map_smul,real_smul]

end Vacuum.Geometry.Spin.Spherical.Calc.Defect
