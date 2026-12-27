module

public import Vacuum.Geometry.CorrectionScale
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
An exact simplification of MS-2c in this gauge. In the exceptional
row the diagonal Lie action *equals* ∂u Zᵘ. Hence the scalar correction
for one lift is simply ZP. The remaining terms are explicit.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.Repair

open Complex
open scoped ComplexConjugate ContDiff

def insertion : ℂ →L[ℝ] Lie.Rows :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (0,![0,z,0,0])
      map_add' := by
        intro z w
        apply Prod.ext <;> funext i <;> fin_cases i <;> simp
      map_smul' := by
        intro r z
        apply Prod.ext <;> funext i <;> fin_cases i <;> simp }

def exceptional (f : Scalar) (x : Vec) := insertion (normal f x)

def angular (m : Mode) (i : Slot) (x : Vec) : ℂ := ↑(m.derivative x (axis 0) i)

def remainder (m : Mode) (f : Scalar) (x : Vec) : Lie.Rows :=
  (![0,-conj (m.leakage x) * du 0 f x,0,0],
   ![3*beta m x*normal f x,-angular m 2 x*du 2 f x - angular m 3 x*du 3 f x,
      2*m.leakage x*du 0 f x,0])

theorem insertion_apply (z : ℂ) : insertion z = (0,![0,z,0,0]) := rfl

theorem angular_coeff (m : Mode) (i : Slot) : coeff (angular m i) := by
  apply coeff.real
  intro x hx
  have he : D (axis 0) m.vector =ᶠ[nhds x] fun y => m.derivative y (axis 0) :=
    (region_open.eventually_mem hx.1).mono fun _ hy => m.D_vector hy _
  have hr : ContDiffAt ℝ ∞ (D (axis 0) m.vector) x :=
    D_regular _ (m.vector_reg hx.1 ∞) (by simp)
  exact (contDiffAt_pi.mp hr i).congr_of_eventuallyEq
    (he.mono fun _ hy => (congrFun hy i).symm)

theorem diagonal (m : Mode) (x : Vec) :
    alpha m x + conj (alpha m x) + (m.generator.scale:ℂ) =
      ↑(m.derivative x (axis 0) 0) := by
  apply Complex.ext <;>
    simp [alpha,Mode.generator,Mode.spin,Lie.project,Coefficients.matrix,Coefficients.A,
      Mode.derivative]
  ring

theorem travel_normal (m : Mode) {x : Vec} {f : Scalar} (hx : x ∈ patch)
    (hf : ContDiffAt ℝ 2 f x) :
    travel m (normal f) x + (alpha m x + conj (alpha m x) + (m.generator.scale:ℂ)) *
      normal f x = normal (travel m f) x +
        (-angular m 2 x*du 2 f x - angular m 3 x*du 3 f x) := by
  have hb := br_apply hf (differentiableAt_const (axis 0))
    ((m.vector_reg hx.1 1).differentiableAt one_ne_zero)
  rw [br,D_const,sub_zero,m.D_vector hx.1] at hb
  have he : D (m.derivative x (axis 0)) f x =
      ↑(m.derivative x (axis 0) 0) * normal f x +
        angular m 2 x*du 2 f x + angular m 3 x*du 3 f x := by
    have hz : m.derivative x (axis 0) 1 = 0 := by simp [Mode.derivative]
    conv_lhs => rw [← vec_expand (m.derivative x (axis 0))]
    simp [D,normal,du,conormal,angular,Fin.sum_univ_four,real_smul,hz]
  rw [he] at hb
  rw [diagonal]
  unfold normal travel at *
  linear_combination -hb

theorem lift_exceptional (m : Mode) {x : Vec} {f : Scalar} (hx : x ∈ patch)
    (hf : ContDiffAt ℝ 2 f x) :
    m.generator.rows (exceptional f) x =
      exceptional (travel m f) x + remainder m f x := by
  have hd : DifferentiableAt ℝ (normal f) x :=
    (D_regular (axis 0) hf (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have he : D (m.generator.Z x) (exceptional f) x = insertion (travel m (normal f) x) :=
    DFunLike.congr_fun (insertion.comp_hasFDerivAt hd.hasFDerivAt).fderiv _
  have hu : conj (gamma m x) * normal f x = conj (m.leakage x) * du 0 f x := by
    rw [gamma,m.lowering,map_mul,conj_ofReal,← normal_u,U]
    ring
  have hv : gamma m x * normal f x = m.leakage x * du 0 f x := by
    rw [gamma,m.lowering,← normal_u,U]
    ring
  rw [Lie.Generator.rows,he]
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,
      Pi.smul_apply,real_smul,Lie.primed,Lie.cubic] <;>
    simp [exceptional,insertion_apply,remainder,Lie.higher,Lie.lower,beta]
  all_goals unfold gamma at hu hv
  · linear_combination hu
  · have ht := travel_normal m hx hf
    unfold alpha at ht
    linear_combination ht
  · linear_combination 2*hv

end Vacuum.Geometry.Spin.Spherical.Calc.Repair
