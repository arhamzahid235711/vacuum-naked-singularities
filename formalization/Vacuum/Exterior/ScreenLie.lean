module

public import Vacuum.Exterior.IncomingChart

/-!
The measured Lie derivative equals twice the incoming second form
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

def incl : Label →L[ℝ] Vec :=
  (ContinuousLinearMap.proj 0 : Label →L[ℝ] ℝ).smulRight (axis 2) +
    (ContinuousLinearMap.proj 1 : Label →L[ℝ] ℝ).smulRight (axis 3)

theorem incl_apply (y : Label) : incl y = inject y := by
  ext i
  fin_cases i <;> simp [incl,inject,pair]

theorem pair_eq (u v : ℝ) (y : Label) :
    pair u v y = (u • axis 0 + v • axis 1) + incl y := by
  rw [incl_apply]
  ext i
  fin_cases i <;> simp [inject,pair]

theorem D_N (hd : DifferentiableAt ℝ A.b x) (v : Vec) :
    D v (N A) x = ∑ j, D v A.b x j • J j := by
  have he : N A = fun z => axis 0 + (incl ∘ A.b) z := by
    funext z
    simp [N,pair_eq]
  rw [he,D_add v (differentiableAt_const _) (incl.differentiableAt.comp _ hd),D_const,
    zero_add,D_comp v incl.differentiableAt hd]
  rw [D,incl.hasFDerivAt.fderiv]
  conv_lhs => rw [Change.expand (D v A.b x)]
  simp only [map_sum,map_smul,incl_apply,J]

def jac (A : NullFields) (x : Vec) : Screen := fun i j => D (J i) A.b x j

namespace Chart
variable (h : Chart A M) (hx : x ∈ M.domain)
include h hx

theorem tangent_change (i : Fin 2) (v : Vec) :
    D v M.g x (J i) (N A x) = -M.g x (J i) (D v (N A) x) := by
  have he : (fun y => M.g y (J i) (N A y)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [M.isOpen.eventually_mem hx] with y hy
    rw [M.g_symm hy,h.pairing hy]
    simp [J,inject,pair]
  have ht := D_congr he v
  rw [D_apply₂ v (M.g_diff hx) (differentiableAt_const _)
    ((h.rescale_regular hx).differentiableAt (by norm_num)),D_const,D_const,map_zero] at ht
  simpa using (eq_neg_of_add_eq_zero_left ht)

theorem metric_change (v : Vec) (i j : Fin 2) :
    D v M.g x (J i) (J j) = D v A.g x i j := by
  have he : (fun y => M.g y (J i) (J j)) =ᶠ[𝓝 x] Sheet.entry i j ∘ A.g :=
    (M.isOpen.eventually_mem hx).mono fun y hy => congrArg (fun H : Screen => H i j) (h.gram hy)
  have hm := (h.metric_regular hx).differentiableAt (by norm_num)
  rw [← D_apply₂_const v (M.g_diff hx),D_congr he,D_comp v (Sheet.entry i j).differentiableAt hm,
    D,(Sheet.entry i j).hasFDerivAt.fderiv]
  rfl

omit h in
theorem scalar_entry (i j : Fin 2) :
    Y A M x i j = 2 * A.m x * M.Γ x (J i) (J j) 1 := by
  rw [Y,Matrix.smul_apply,smul_eq_mul,second,M.g_symm hx,pair_shape hx,M.Γ_symm hx]
  ring

theorem angular_entry (i j : Fin 2) :
    M.g x (J i) (D (J j) (N A) x) = (A.g x * (jac A x).transpose) i j := by
  rw [D_N ((h.shift_regular hx).differentiableAt (by norm_num)),
    ← h.gram hx,Matrix.mul_apply,map_sum]
  simp only [map_smul,smul_eq_mul,Matrix.transpose_apply,Lorentz.gram,jac]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem deformation :
    (2:ℝ) • Y A M x =
      D (N A x) A.g x + jac A x * A.g x + A.g x * (jac A x).transpose := by
  ext i j
  have hh := M.koszul hx (J i) (J j) (N A x)
  rw [M.g_symm hx,h.pairing hx,h.tangent_change hx,h.tangent_change hx,
    h.metric_change hx,h.angular_entry hx,h.angular_entry hx] at hh
  have hs : (jac A x * A.g x) i j = (A.g x * (jac A x).transpose) j i := by
    change (jac A x * A.g x).transpose j i = _
    rw [Matrix.transpose_mul,Sheet.trans _ (h.positive hx)]
  rw [Matrix.smul_apply,smul_eq_mul,scalar_entry hx,Matrix.add_apply,Matrix.add_apply,hs]
  linarith

end Chart
end Incoming
end Vacuum.Exterior
