module

public import Vacuum.Exterior.ScreenRiccati

/-!
Recovering the double-null fields from the actual Lorentzian metric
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

variable {M : Lorentz} {x : Vec} {A : NullFields}

def J (i : Fin 2) := inject (Angular.e i)
def N (A : NullFields) (x : Vec) := pair 1 0 (A.b x)
def Y (A : NullFields) (M : Lorentz) (x : Vec) := A.m x • second M x J
def μ (A : NullFields) (M : Lorentz) (x : Vec) := A.m x * operatorTrace (shape M x)

structure Chart (A : NullFields) (M : Lorentz) : Prop where
  vacuum : M.IsVacuum
  data : ∀ x ∈ M.domain, A.positive x ∧ ∀ u v, M.g x u v = A.value x u v

theorem axis_shift (b : Label) (i : Fin 2) : shift b (J i) = Angular.e i := by
  ext k
  fin_cases k <;> simp [J,inject,shift,ang,pair]

theorem null_shift (A : NullFields) (x : Vec) : shift (A.b x) (N A x) = 0 := by
  ext k
  fin_cases k <;> simp [N,pair,shift,ang]

namespace Chart

variable (h : Chart A M) (hx : x ∈ M.domain)
include h hx

theorem lapse : 0 < A.m x := (h.data _ hx).1.1

theorem positive : (A.g x).PosDef := (h.data _ hx).1.2

theorem lapse_component :
    A.m x = (-1/2:ℝ) * M.g x (axis 0) (axis 1) := by
  rw [(h.data _ hx).2,NullFields.value]
  simp [shift,ang,form,axis]
  ring

theorem lapse_regular : ContDiffAt ℝ 2 A.m x := by
  have he : ContDiffAt ℝ 2 (fun y => (-1/2:ℝ) * M.g y (axis 0) (axis 1)) x :=
    contDiffAt_const.mul (((M.regular _ hx).clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  exact he.congr_of_eventuallyEq ((M.isOpen.eventually_mem hx).mono fun _ hy =>
    h.lapse_component hy)

theorem gram : M.gram x J = A.g x := by
  ext i j
  rw [Lorentz.gram,(h.data _ hx).2,NullFields.value,axis_shift,axis_shift,Latitude.form_basis]
  simp [J,inject,pair]

theorem pairing (v : Vec) : M.g x (N A x) v = -2*A.m x*v 1 := by
  rw [(h.data _ hx).2,NullFields.value,null_shift]
  simp [N,pair,form]

theorem rescale : N A x = A.m x • K M x := by
  apply M.g_ext hx
  intro v
  rw [h.pairing hx,map_smul]
  change _ = A.m x * M.g x (K M x) v
  rw [affine_pair hx]
  ring

theorem null : M.g x (K M x) (K M x) = 0 := by
  rw [affine_pair hx]
  have hh := congrFun (h.rescale hx) 1
  change 0 = A.m x * K M x 1 at hh
  rw [(mul_eq_zero.mp hh.symm).resolve_left (h.lapse hx).ne',mul_zero]

omit hx in
theorem optical : Optical M := fun _ hy => h.null hy

theorem screen : M.IsScreen x (K M x) J := by
  refine ⟨hx,?_,h.null hx,?_,by rw [h.gram hx];exact (h.positive hx).det_pos.ne'⟩
  · intro hk
    have hh := affine_pair hx (axis 1)
    simp [hk] at hh
  intro i
  rw [M.g_symm hx,affine_pair hx]
  simp [J,inject,pair]

theorem rescale_regular : ContDiffAt ℝ 2 (N A) x :=
  ((h.lapse_regular hx).smul (regular hx)).congr_of_eventuallyEq
    ((M.isOpen.eventually_mem hx).mono fun _ hy => h.rescale hy)

theorem shift_regular : ContDiffAt ℝ 2 A.b x := by
  rw [contDiffAt_pi]
  intro i
  have hh := contDiffAt_pi.mp (h.rescale_regular hx)
  fin_cases i
  · exact hh 2
  exact hh 3

omit h hx in
theorem by_entries {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : E → Screen} {y : E}
    (hd : ∀ i j, ContDiffAt ℝ n (fun z => f z i j) y) : ContDiffAt ℝ n f y := by
  let L : (Fin 2 → Fin 2 → ℝ) →L[ℝ] Screen :=
    (Matrix.ofLinearEquiv (m := Fin 2) (n := Fin 2) (α := ℝ) ℝ).toLinearMap.toContinuousLinearMap
  exact L.contDiff.contDiffAt.comp y (f := fun z i j => f z i j)
    (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (hd i))

theorem metric_regular : ContDiffAt ℝ 2 A.g x := by
  apply by_entries
  intro i j
  have he : ContDiffAt ℝ 2 (fun y => M.g y (J i) (J j)) x :=
    ((M.regular _ hx).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [M.isOpen.eventually_mem hx] with y hy
  rw [← h.gram hy];rfl

theorem fields : A.regularAt 2 x :=
  ⟨h.lapse_regular hx,h.metric_regular hx,h.shift_regular hx⟩

theorem expansion_eq : μ A M x = ((A.g x)⁻¹ * Y A M x).trace := by
  rw [μ,expansion (h.screen hx) h.optical,h.gram hx,Y,Matrix.mul_smul,
    Matrix.trace_smul,smul_eq_mul]

theorem evolution : D (N A x) (μ A M) x =
    D (N A x) (Real.log ∘ A.m) x * μ A M x - (((A.g x)⁻¹ * Y A M x)^2).trace := by
  have hm := (h.lapse_regular hx).differentiableAt (by norm_num)
  have hn := (h.lapse hx).ne'
  have ht := operatorTrace_diff (shape_diff hx)
  have he := D_smul (N A x) hm ht
  simp only [smul_eq_mul] at he
  have hd : D (N A x) (Real.log ∘ A.m) x = D (N A x) A.m x / A.m x := by
    have hl := hm.hasFDerivAt.log hn
    rw [Function.comp_def,D,hl.fderiv]
    simp [D,div_eq_mul_inv,mul_comm]
  unfold μ
  rw [he,hd,h.rescale hx,D,map_smul,smul_eq_mul,D,map_smul,smul_eq_mul]
  have hr := projected_ray (h.screen hx) h.optical h.vacuum
  rw [h.gram hx,D] at hr
  rw [hr,Y,Matrix.mul_smul,pow_two,pow_two,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,
    Matrix.trace_smul,smul_eq_mul,smul_eq_mul]
  field_simp
  ring

end Chart
end Incoming
end Vacuum.Exterior
