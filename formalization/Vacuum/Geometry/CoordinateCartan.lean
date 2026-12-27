module

public import Vacuum.Geometry.Rotation
public import Vacuum.Geometry.OperatorCalculus
import Mathlib.Tactic.Abel

/-!
The connection in a moving null frame, now with an arbitrary
coordinate direction in the differentiating slot. The curvature
of its coefficient matrices is exactly the measured Riemann tensor.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

open Filter
open scoped Topology

abbrev ConnectionForm := Vec → Slot → Slot → Vec → ℝ

def matrixDerivative (A : ConnectionForm) (a b : Vec) (i j : Slot) (x : Vec) :=
  D a (A b i j) x + ∑ k, A b i k x * A a k j x

def matrixCurvature (A : ConnectionForm) (a b : Vec) (i j : Slot) (x : Vec) :=
  matrixDerivative A a b i j x - matrixDerivative A b a i j x

structure ConnectionAt (M : Lorentz) (E : Tetrad) (A : ConnectionForm) (x : Vec) : Prop
    extends FrameTwo M E x where
  diff_form : ∀ u i j, DifferentiableAt ℝ (A u i j) x
  along : ∀ᶠ y in 𝓝 x, ∀ u i, M.cov id u (E i) y = ∑ j, A u i j y • E j y

variable {M : Lorentz} {E : Tetrad} {A : ConnectionForm} {x : Vec}

theorem cov_sum (M : Lorentz) (a : Vec) {F : Slot → Vec → Vec}
    (hd : ∀ i, DifferentiableAt ℝ (F i) x) :
    M.cov id a (fun y => ∑ i, F i y) x = ∑ i, M.cov id a (F i) x := by
  simp only [Lorentz.cov,D_sum _ (fun i _ => hd i),map_sum,Finset.sum_add_distrib]

namespace ConnectionAt

variable (h : ConnectionAt M E A x)
include h

theorem twice (a b : Vec) (i : Slot) :
    M.cov id a (M.cov id b (E i)) x =
      ∑ j, matrixDerivative A a b i j x • E j x := by
  have he : M.cov id b (E i) =ᶠ[𝓝 x] fun y => ∑ k, A b i k y • E k y :=
    h.along.mono fun _ hy => hy b i
  rw [M.cov_congr a he,cov_sum M a
    (F:=fun k y => A b i k y • E k y) (fun k => (h.diff_form b i k).fun_smul (h.diff k))]
  simp only [M.cov_smul (h.diff_form _ _ _) (h.diff _),h.along.self_of_nhds,
    matrixDerivative,Finset.smul_sum,Finset.sum_smul,add_smul,smul_smul,Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact add_comm ..

theorem cartan (a b : Vec) (i : Slot) :
    M.R x a b (E i x) = ∑ j, matrixCurvature A a b i j x • E j x := by
  have he := M.cov_comm (σ:=id) (p:=x) h.here.inside contDiffAt_id (h.regular i) a b
  rw [id_eq,D_id,D_id,h.twice,h.twice] at he
  rw [← he]
  simp only [matrixCurvature,sub_smul,Finset.sum_sub_distrib]

theorem flat (hz : ∀ a b i j, matrixCurvature A a b i j x = 0) (a b c : Vec) :
    M.R x a b c = 0 := by
  have ht (i : Slot) : M.R x a b (E i x) = 0 := by simp [h.cartan,hz]
  conv_lhs => rw [h.here.expand c]
  simp only [M.R_add_right,M.R_smul_right,ht,smul_zero,add_zero]

end ConnectionAt
end Vacuum.Geometry.Spin
