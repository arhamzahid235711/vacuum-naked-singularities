module

public import Vacuum.Geometry.MaxwellDivergence
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
The curvature two-form with varying last slots. The derivative of the
moving slots is computed explicitly, including all connection terms.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Lorentz

open Filter
open scoped Topology

variable (M : Lorentz) {x : Vec} {X Y : Vec → Vec}

theorem D_rm (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x) (a b c d e : Vec) :
    D a (fun y => M.rm y b c d e) x =
      M.g x (M.nablaR x a b c e) d + M.rm x (M.Γ x a b) c d e +
      M.rm x b (M.Γ x a c) d e + M.rm x b c (M.Γ x a d) e +
      M.rm x b c d (M.Γ x a e) := by
  unfold rm nablaR
  rw [D_apply₂ a (M.g_diff hx) (M.R_diff hx h₃ b c e) (differentiableAt_const d),
    M.compatibility hx, D_const, map_zero]
  simp only [map_sub, map_add, add_apply, sub_apply]
  abel

theorem nablaR_exchange (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x)
    (a b c d e : Vec) :
    M.g x (M.nablaR x a b c e) d = M.g x (M.nablaR x a d e c) b := by
  have h : (fun y => M.rm y b c d e) =ᶠ[𝓝 x] fun y => M.rm y d e b c :=
    (M.isOpen.eventually_mem hx).mono fun _ hy => M.rm_exchange hy b c d e
  have hd := D_congr h a
  rw [M.D_rm hx h₃, M.D_rm hx h₃, M.rm_exchange hx (M.Γ x a b) c,
    M.rm_exchange hx b (M.Γ x a c), M.rm_exchange hx b c (M.Γ x a d),
    M.rm_exchange hx b c d (M.Γ x a e)] at hd
  linear_combination hd

/-- One ordered half of the curvature, useful for separating the product
rule on the two input vectors from derivatives of the coefficients. -/
def orderedCurvature (x a b : Vec) : Operator :=
  D a M.Γ x b + (M.Γ x a).comp (M.Γ x b)

theorem ordered_diff (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    DifferentiableAt ℝ (fun y => M.orderedCurvature y (X y) (Y y)) x := by
  have hd := ((M.Γ_c2 hx h₃).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact ((hd.clm_apply hX).clm_apply hY).fun_add
    (((M.Γ_diff hx).clm_apply hX).clm_comp ((M.Γ_diff hx).clm_apply hY))

theorem op_comp_rule {F G : Vec → Operator} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) (a : Vec) :
    D a (fun y => (F y).comp (G y)) x =
      (F x).comp (D a G x) + (D a F x).comp (G x) := by
  rw [D, fderiv_clm_comp hF hG]
  rfl

theorem D_ordered (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) (a : Vec) :
    D a (fun y => M.orderedCurvature y (X y) (Y y)) x =
      D a (fun y => M.orderedCurvature y (X x) (Y x)) x +
      M.orderedCurvature x (D a X x) (Y x) + M.orderedCurvature x (X x) (D a Y x) := by
  have hd := ((M.Γ_c2 hx h₃).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hg := M.Γ_diff hx
  have hc (z : Vec) := differentiableAt_const (𝕜 := ℝ) (x := x) z
  unfold orderedCurvature
  simp only [D]
  change D a (fun y => fderiv ℝ M.Γ y (X y) (Y y) +
    (M.Γ y (X y)).comp (M.Γ y (Y y))) x =
    D a (fun y => fderiv ℝ M.Γ y (X x) (Y x) +
      (M.Γ y (X x)).comp (M.Γ y (Y x))) x + _ + _
  rw [D_add a ((hd.clm_apply hX).clm_apply hY)
    ((hg.clm_apply hX).clm_comp (hg.clm_apply hY)),
    D_add a ((hd.clm_apply (hc _)).clm_apply (hc _))
      ((hg.clm_apply (hc _)).clm_comp (hg.clm_apply (hc _))),
    D_apply₂ a hd hX hY, D_apply₂_const a hd,
    op_comp_rule (hg.clm_apply hX) (hg.clm_apply hY),
    op_comp_rule (hg.clm_apply (hc _)) (hg.clm_apply (hc _)),
    D_apply a hg hX, D_apply a hg hY, D_apply_const a hg, D_apply_const a hg]
  apply ContinuousLinearMap.ext
  intro v
  simp only [D, ContinuousLinearMap.comp_apply, add_apply, map_add]
  abel

theorem curvatureEnd_ordered (x a b : Vec) :
    M.curvatureEnd x a b = M.orderedCurvature x b a - M.orderedCurvature x a b := by
  unfold curvatureEnd orderedCurvature
  abel

def curvatureField (X Y : Vec → Vec) (x : Vec) : Operator := M.curvatureEnd x (X x) (Y x)

theorem curvatureField_diff (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    DifferentiableAt ℝ (M.curvatureField X Y) x := by
  unfold curvatureField
  simp only [M.curvatureEnd_ordered]
  exact (M.ordered_diff hx h₃ hY hX).fun_sub (M.ordered_diff hx h₃ hX hY)

theorem D_curvatureField (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) (a v : Vec) :
    D a (M.curvatureField X Y) x v =
      -D a (fun y => M.R y (X x) (Y x) v) x -
      M.R x (D a X x) (Y x) v - M.R x (X x) (D a Y x) v := by
  have hc (z : Vec) := differentiableAt_const (𝕜 := ℝ) (x := x) z
  have hd := M.curvatureField_diff hx h₃ (hc (X x)) (hc (Y x))
  have e : D a (fun y => M.curvatureEnd y (X x) (Y x)) x v =
      -D a (fun y => M.R y (X x) (Y x) v) x := by
    rw [← D_apply_const a (show DifferentiableAt ℝ
      (fun y => M.curvatureEnd y (X x) (Y x)) x from hd)]
    simp only [curvatureEnd_apply,D,fderiv_fun_neg,neg_apply]
  rw [← e, sub_eq_add_neg, sub_eq_add_neg, ← M.curvatureEnd_apply, ← M.curvatureEnd_apply]
  unfold curvatureField
  simp only [M.curvatureEnd_ordered]
  rw [D_sub a (M.ordered_diff hx h₃ hY hX) (M.ordered_diff hx h₃ hX hY),
    D_sub a (M.ordered_diff hx h₃ (hc _) (hc _)) (M.ordered_diff hx h₃ (hc _) (hc _)),
    M.D_ordered hx h₃ hY hX, M.D_ordered hx h₃ hX hY]
  simp only [sub_apply,add_apply]
  abel

/-- Terms generated by differentiation of the last two curvature slots. -/
def slotTerm (X Y : Vec → Vec) (x a : Vec) : Operator :=
  M.curvatureEnd x (M.cov id a X x) (Y x) + M.curvatureEnd x (X x) (M.cov id a Y x)

theorem nabla_curvatureField (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) (a v : Vec) :
    M.nablaOp (M.curvatureField X Y) x a v =
      -M.nablaR x a (X x) (Y x) v + M.slotTerm X Y x a v := by
  rw [nablaOp_apply, M.D_curvatureField hx h₃ hX hY]
  simp only [curvatureField, slotTerm, add_apply, curvatureEnd_apply, map_neg,
    nablaR, cov, D_id, id_eq, M.R_add_left, M.R_add_mid]
  abel

end Vacuum.Geometry.Lorentz
