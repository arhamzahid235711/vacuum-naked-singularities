module

public import Vacuum.Geometry.Curvature
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
Covariant and ordinary differentiation along moving fields in one chart.
The bracket is the actual differential expression for vector fields.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Filter
open scoped Topology

def br (X Y : Vec → Vec) (x : Vec) : Vec := D (X x) Y x - D (Y x) X x

theorem D_moving {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Vec → V} {X : Vec → Vec} {x : Vec}
    (hf : ContDiffAt ℝ 2 f x) (hX : DifferentiableAt ℝ X x) (u : Vec) :
    D u (fun y => D (X y) f y) x = D u (D (X x) f) x + D (D u X x) f x := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (D_apply u hd hX).trans (congrArg (· + _) (D_apply_const u hd (X x)).symm)

theorem br_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Vec → V} {X Y : Vec → Vec} {x : Vec}
    (hf : ContDiffAt ℝ 2 f x) (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    D (X x) (fun y => D (Y y) f y) x - D (Y x) (fun y => D (X y) f y) x =
      D (br X Y x) f x := by
  rw [D_moving hf hY, D_moving hf hX, D_swap (X x) (Y x) hf]
  simp [D, br]

namespace Lorentz

variable (M : Lorentz) {x : Vec} {X Y Z : Vec → Vec}

def along (X Y : Vec → Vec) (x : Vec) : Vec := M.cov id (X x) Y x

theorem br_eq (hx : x ∈ M.domain) (X Y : Vec → Vec) :
    br X Y x = M.along X Y x - M.along Y X x := by
  simp [br,along,cov,M.Γ_symm hx (X x) (Y x)]

theorem along_diff (hx : x ∈ M.domain) (hX : DifferentiableAt ℝ X x)
    (hY : ContDiffAt ℝ 2 Y x) : DifferentiableAt ℝ (M.along X Y) x := by
  have hd := (hY.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  unfold along cov
  simp only [D_id,id_eq]
  exact (hd.clm_apply hX).add (((M.Γ_diff hx).clm_apply hX).clm_apply
    (hY.differentiableAt (by norm_num)))

theorem cov_along (hx : x ∈ M.domain) (hY : DifferentiableAt ℝ Y x)
    (hZ : ContDiffAt ℝ 2 Z x) (u : Vec) :
    M.cov id u (M.along Y Z) x =
      M.cov id u (M.cov id (Y x) Z) x + M.cov id (D u Y x) Z x := by
  have hd := (hZ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hz := hZ.differentiableAt (by norm_num)
  have hg := M.Γ_diff hx
  have hc : DifferentiableAt ℝ (fun _ : Vec => Y x) x := differentiableAt_const _
  unfold along cov
  simp only [D_id,id_eq]
  erw [D_add u (hd.clm_apply hY) ((hg.clm_apply hY).clm_apply hz),
    D_add u (hd.clm_apply hc) ((hg.clm_apply hc).clm_apply hz),
    D_apply u hd hY, D_apply_const u hd, D_apply₂ u hg hY hz, D_apply₂ u hg hc hz]
  simp only [D_const,map_zero,zero_apply,add_zero]
  unfold D
  abel

theorem along_comm (hx : x ∈ M.domain) (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) (hZ : ContDiffAt ℝ 2 Z x) :
    M.along X (M.along Y Z) x - M.along Y (M.along X Z) x =
      M.R x (X x) (Y x) (Z x) + M.cov id (br X Y x) Z x := by
  have h := M.cov_comm (σ:=id) hx contDiffAt_id hZ (X x) (Y x)
  simp only [D_id,id_eq] at h
  change M.cov id (X x) (M.along Y Z) x - M.cov id (Y x) (M.along X Z) x = _
  rw [M.cov_along hx hY hZ,M.cov_along hx hX hZ,← h]
  simp only [br,cov,id_eq,D,map_sub,sub_apply]
  abel

/-- If N=−2 grad v then ∇N is self-adjoint. -/
theorem optical_symmetric (hx : x ∈ M.domain) {v : Vec → ℝ}
    (hv : ContDiffAt ℝ 2 v x) (hX : DifferentiableAt ℝ X x)
    (h : ∀ᶠ y in 𝓝 x, ∀ u, M.g y (X y) u = -2 * D u v y) (u w : Vec) :
    M.g x (M.cov id u X x) w = M.g x (M.cov id w X x) u := by
  have he (a b : Vec) : M.g x (M.cov id a X x) b + M.g x (X x) (M.Γ x a b) =
      -2 * D a (D b v) x := by
    have eq : M.pair id X (fun _ => b) =ᶠ[𝓝 x] fun y => -2 * D b v y :=
      h.mono fun _ hy => hy b
    have e := M.D_pair (σ:=id) hx differentiableAt_id hX (differentiableAt_const b) a
    rw [D_congr eq] at e
    have ed : D a (fun y => -2 * D b v y) x = -2 * D a (D b v) x := by
      rw [D,fderiv_const_mul (D_diff b hv)]
      rfl
    simp only [ed,pair,id_eq,cov,D_const,D_id,zero_add] at e
    simpa [cov] using e.symm
  have ew := he w u
  rw [M.Γ_symm hx w u, D_swap w u hv] at ew
  exact add_right_cancel ((he u w).trans ew.symm)

end Lorentz
end Vacuum.Geometry
