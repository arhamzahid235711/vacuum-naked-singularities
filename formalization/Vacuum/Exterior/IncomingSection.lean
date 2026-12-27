module

public import Vacuum.Exterior.IncomingScale

/-!
Homogeneity and the two derivatives on the normalization slice
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Incoming
open Vacuum.Instability

variable {M : Lorentz} {A : NullFields} {v : ℝ} {y : Label}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Vec → E}

def point (v : ℝ) (y : Label) := pair (-1) v y
def read (f : Vec → E) (v : ℝ) := f ∘ point v

theorem point_mem (hv : v ∈ Ioo (-1:ℝ) 0) (y : Label) : point v y ∈ negative := hv

theorem point_derivative (v : ℝ) (y : Label) :
    HasFDerivAt (point v) incl y := by
  unfold point
  rw [funext (pair_eq (-1) v)]
  exact incl.hasFDerivAt.const_add _

theorem point_regular (v : ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (point v) := by
  unfold point
  rw [funext (pair_eq (-1) v)]
  exact contDiff_const.add incl.contDiff

theorem v_derivative (v : ℝ) (y : Label) :
    HasDerivAt (fun t => point t y) (axis 1) v := by
  simp only [point,pair_eq]
  simpa only [one_smul] using!
    ((((hasDerivAt_id' v).smul_const (axis 1)).const_add ((-1:ℝ) • axis 0)).add_const (incl y))

theorem v_deriv (hf : DifferentiableAt ℝ f (point v y)) :
    HasDerivAt (fun t => read f t y) (D (axis 1) f (point v y)) v :=
  hf.hasFDerivAt.comp_hasDerivAt v (v_derivative v y)

theorem v_D (hf : DifferentiableAt ℝ f (point v y)) :
    dvAt (read f) v y = D (axis 1) f (point v y) := (v_deriv hf).deriv

theorem read_D (hf : DifferentiableAt ℝ f (point v y)) (u : Label) :
    D u (read f v) y = D (incl u) f (point v y) := by
  rw [read,D_comp u hf (point_derivative v y).differentiableAt,D,D,
    (point_derivative v y).fderiv]
  rfl

theorem stretch_deriv (v : ℝ) (y : Label) :
    HasDerivAt (fun r => stretch r (point v y)) (-(axis 0) + v • axis 1) 1 := by
  have he : (fun r => stretch r (point v y)) = fun r =>
      r • (-(axis 0) + v • axis 1) + incl y := by
    funext r
    rw [point,stretch_pair,pair_eq]
    simp [smul_add,smul_smul]
  rw [he]
  simpa using (((hasDerivAt_id' (1:ℝ)).smul_const (-(axis 0) + v • axis 1)).add_const (incl y))

theorem radial (hf : DifferentiableAt ℝ f (point v y)) :
    HasDerivAt (fun r => f (stretch r (point v y)))
      (-D (axis 0) f (point v y) + v • dvAt (read f) v y) 1 := by
  have hh : HasFDerivAt f (fderiv ℝ f (point v y)) (stretch 1 (point v y)) := by
    rw [stretch_one];exact hf.hasFDerivAt
  rw [v_D hf]
  simpa only [map_add,map_neg,map_smul] using! hh.comp_hasDerivAt 1 (stretch_deriv v y)

theorem N_D (hf : DifferentiableAt ℝ f (point v y)) (A : NullFields) :
    D (N A (point v y)) f (point v y) =
      D (axis 0) f (point v y) + D (read A.b v y) (read f v) y := by
  rw [N,pair_eq,one_smul,zero_smul,add_zero,read_D hf]
  exact map_add _ _ _


namespace Homogeneous
variable (h : Homogeneous A M) (hv : v ∈ Ioo (-1:ℝ) 0) (y : Label)
include h hv

theorem g_diff : DifferentiableAt ℝ A.g (point v y) :=
  (h.metric_regular (h.mem (point_mem hv _))).differentiableAt (by norm_num)

theorem log_diff : DifferentiableAt ℝ (Real.log ∘ A.m) (point v y) :=
  ((h.lapse_regular (h.mem (point_mem hv _))).differentiableAt
    (by norm_num)).log (h.lapse (h.mem (point_mem hv _))).ne'

theorem g_euler :
    D (axis 0) A.g (point v y) = (-2:ℝ) • read A.g v y + v • dvAt (read A.g) v y := by
  have ht : HasDerivAt (fun r => A.g (stretch r (point v y))) ((2:ℝ) • A.g (point v y)) 1 := by
    have hh := (((hasDerivAt_id' (1:ℝ)).pow 2).smul_const (A.g (point v y)))
    norm_num at hh
    exact hh.congr_of_eventuallyEq ((lt_mem_nhds (by norm_num : (0:ℝ) < 1)).mono
      fun _ hr => (h.dilation _ (point_mem hv y) _ hr).2.1)
  have he := (radial (h.g_diff hv y)).unique ht
  change _ = (-2:ℝ) • A.g (point v y) + _
  rw [neg_smul,← he]
  abel

theorem μ_euler : D (axis 0) (μ A M) (point v y) =
    read (μ A M) v y + v * dvAt (read (μ A M)) v y := by
  have hh := (hasDerivAt_id' (1:ℝ)).fun_mul (radial (h.mu_diff (point_mem hv y)))
  have he : HasDerivAt (fun r => r * μ A M (stretch r (point v y))) 0 1 :=
    (hasDerivAt_const _ (μ A M (point v y))).congr_of_eventuallyEq
      ((lt_mem_nhds (by norm_num : (0:ℝ) < 1)).mono fun _ hr => h.scaled_μ (point_mem hv y) hr)
  have hf := hh.unique he
  rw [stretch_one,smul_eq_mul] at hf
  change _ = μ A M (point v y) + _
  linarith

theorem log_euler : D (axis 0) (Real.log ∘ A.m) (point v y) =
    v * dvAt (read (Real.log ∘ A.m)) v y := by
  have he : HasDerivAt (fun r => Real.log (A.m (stretch r (point v y)))) 0 1 :=
    (hasDerivAt_const _ (Real.log (A.m (point v y)))).congr_of_eventuallyEq
      ((lt_mem_nhds (by norm_num : (0:ℝ) < 1)).mono fun _ hr =>
        congrArg _ (h.dilation _ (point_mem hv y) _ hr).1)
  have hf := (radial (h.log_diff hv y)).unique he
  rw [smul_eq_mul] at hf
  linarith

theorem sectional_jac : jac A (point v y) = Front.jac (read A.b v) y := by
  have hb := (h.shift_regular (h.mem (point_mem hv y))).differentiableAt (by norm_num)
  rw [read,Change.jac_eq (hb.comp _ (point_derivative _ _).differentiableAt)]
  ext i j
  have he := read_D hb (Angular.e i)
  rw [incl_apply] at he
  exact (congrFun he j).symm

theorem section_shape :
    Y A M (point v y) = -(read A.g v y) +
      (1/2:ℝ) • Angular.lie (read A.b v) (read A.g v) y +
      (v/2) • dvAt (read A.g) v y := by
  have he : DifferentiableAt ℝ (read A.g v) y :=
    (h.g_diff hv y).comp _ (point_derivative _ _).differentiableAt
  have hh := h.deformation (h.mem (point_mem hv y))
  rw [N_D (h.g_diff hv y),h.g_euler hv,h.sectional_jac hv] at hh
  rw [Front.lie_formula _ he]
  calc
    _ = (1/2:ℝ) • ((2:ℝ) • Y A M (point v y)) := by
      rw [smul_smul];norm_num
    _ = _ := by
      rw [hh]
      simp only [read,Function.comp_apply]
      module

theorem section_ray :
    read (μ A M) v y + v * dvAt (read (μ A M)) v y +
      Angular.act (read A.b v) (read (μ A M) v) y =
    (v * dvAt (read (Real.log ∘ A.m)) v y +
      Angular.act (read A.b v) (read (Real.log ∘ A.m) v) y) * read (μ A M) v y -
      (((read A.g v y)⁻¹ * Y A M (point v y))^2).trace := by
  have he := h.evolution (h.mem (point_mem hv y))
  rw [N_D (h.mu_diff (point_mem hv y)),N_D (h.log_diff hv y),
    h.log_euler hv,h.μ_euler hv] at he
  exact he

end Homogeneous
end Incoming
end Vacuum.Exterior
