module

public import Vacuum.Geometry.ChartIsometry
public import Vacuum.Geometry.Riemann
import Mathlib.Tactic.Ring

/-!
Riemann and Ricci transformation laws for a genuine C³ metric
isometry in local coordinates. The equations are the coordinate
vacuum equations. Their transformation needs no extra trace or
field-equation assumptions.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Lorentz

open Filter
open scoped Topology

theorem trace_cyclic (A B : Vec →ₗ[ℝ] Vec) :
    (∑ i, A (B (axis i)) i) = ∑ i, B (A (axis i)) i := by
  have he (U V : Vec →ₗ[ℝ] Vec) (i : Fin 4) :
      U (V (axis i)) i = ∑ j, V (axis i) j * U (axis j) i := by
    conv_lhs => rw [← vec_expand (V (axis i))]
    simp [Finset.sum_apply]
  simp only [he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm ..

namespace IsometryAt

variable {M N : Lorentz} {Φ X : Vec → Vec} {x : Vec} (h : IsometryAt M N Φ x)
include h

theorem push_along {Y : Vec → Vec} (a : Vec) (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y (Φ x)) (he : Y ∘ Φ =ᶠ[𝓝 x] push Φ X) :
    N.cov id (D a Φ x) Y (Φ x) = D (M.cov id a X x) Φ x := by
  rw [← h.covariant a hX,← N.cov_congr a he]
  simp only [cov,D_comp _ hY h.diff,D_id,Function.comp_apply,id_eq]

theorem push_pair {Y : Vec → Vec} (a c : Vec) (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y (Φ x)) (he : Y ∘ Φ =ᶠ[𝓝 x] push Φ X) :
    N.g (Φ x) (N.cov id (D a Φ x) Y (Φ x)) (D c Φ x) =
      M.g x (M.cov id a X x) c := by
  rw [h.push_along a hX hY he,h.pairing]

theorem curvature (h₃ : ContDiffAt ℝ 3 Φ x) (a b c : Vec) :
    N.R (Φ x) (D a Φ x) (D b Φ x) (D c Φ x) = D (M.R x a b c) Φ x := by
  let Y := fun _ : Vec => c
  have hd := D_regular c h₃ (m:=2) (by norm_num)
  have he (i : Vec) : N.cov Φ i (D c Φ) =ᶠ[𝓝 x] push Φ (M.cov id i Y) := by
    filter_upwards [h.germ] with y hy
    simp only [push,Y,cov,D_const,D_id,zero_add,id_eq]
    exact hy.connection i c
  have hh (i : Vec) := M.cov_diff (σ:=id) h.domain (contDiffAt_id (n:=2))
    (Y:=Y) contDiffAt_const i
  rw [← N.cov_comm h.target h.smooth hd,N.cov_congr a (he b),N.cov_congr b (he a),
    h.covariant _ (hh b),h.covariant _ (hh a)]
  have ht := M.cov_comm (σ:=id) h.domain (contDiffAt_id (n:=2)) (Y:=Y) contDiffAt_const a b
  simp only [D_id,id_eq] at ht
  change _ = D (M.R x a b (Y x)) Φ x
  rw [← ht]
  simp only [D,map_sub]

theorem lowered_curvature (h₃ : ContDiffAt ℝ 3 Φ x) (a b c d : Vec) :
    N.rm (Φ x) (D a Φ x) (D b Φ x) (D c Φ x) (D d Φ x) = M.rm x a b c d := by
  rw [rm,h.curvature h₃,h.pairing]
  rfl

theorem ricci (h₃ : ContDiffAt ℝ 3 Φ x) (b c : Vec) :
    N.ric (Φ x) (D b Φ x) (D c Φ x) = M.ric x b c := by
  let A := LinearEquiv.ofBijective (fderiv ℝ Φ x).toLinearMap ⟨h.injective,h.surjective⟩
  let B := (M.REnd x b c).comp A.symm.toLinearMap
  have he (v : Vec) : N.R (Φ x) v (D b Φ x) (D c Φ x) = A (B v) := by
    obtain ⟨w,rfl⟩ := A.surjective v
    simp only [B,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,REnd_apply]
    exact h.curvature h₃ _ _ _
  unfold ric
  simp only [he]
  apply (trace_cyclic A.toLinearMap B).trans
  simp [B]

theorem vacuum (h₃ : ContDiffAt ℝ 3 Φ x) :
    (∀ b c, M.ric x b c = 0) ↔ ∀ b c, N.ric (Φ x) b c = 0 := by
  constructor
  · intro hv b c
    obtain ⟨w,rfl⟩ := h.surjective b
    obtain ⟨v,rfl⟩ := h.surjective c
    exact (h.ricci h₃ w v).trans (hv _ _)
  · intro hv b c
    exact (h.ricci h₃ b c).symm.trans (hv _ _)

end IsometryAt
end Vacuum.Geometry.Lorentz
