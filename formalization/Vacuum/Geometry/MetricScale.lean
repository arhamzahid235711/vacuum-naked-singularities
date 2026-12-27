module

public import Vacuum.Geometry.ChartCurvature
public import Vacuum.Geometry.OperatorCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Constant changes of physical units. A coordinate Lorentzian
metric scaled by c² has the original Levi-Civita connection, the same
(1,3) curvature and the same vacuum equation on the common domain. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Lorentz

open Filter ContinuousLinearMap
open scoped Topology

def hom (c : ℝ) (hc : c ≠ 0) : Vec ≃L[ℝ] Vec where
  toFun a := c • a
  invFun a := c⁻¹ • a
  map_add' _ _ := smul_add ..
  map_smul' _ _ := smul_comm ..
  left_inv _ := inv_smul_smul₀ hc _
  right_inv _ := smul_inv_smul₀ hc _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def scaleBy (M : Lorentz) (c : ℝ) (hc : c ≠ 0) : Lorentz where
  domain := M.domain
  isOpen := M.isOpen
  g x := (c^2) • M.g x
  regular x hx := (M.regular x hx).const_smul (c^2)
  tetrad x hx := by
    obtain ⟨E,hE⟩ := M.tetrad x hx
    refine ⟨E.trans (hom c hc).symm,fun u v => ?_⟩
    change c^2 * M.g x (c⁻¹ • E u) (c⁻¹ • E v) = _
    simp only [map_smul,smul_apply,smul_eq_mul,hE]
    field_simp

variable (M : Lorentz) {c : ℝ} (hc : c ≠ 0) {x : Vec}

theorem scaled_pair (x a b : Vec) :
    (M.scaleBy c hc).g x a b = c^2 * M.g x a b := rfl

theorem scaled_D (hx : x ∈ M.domain) (a b d : Vec) :
    D a (M.scaleBy c hc).g x b d = c^2 * D a M.g x b d := by
  change D a (fun y => c^2 • M.g y) x b d = _
  rw [D_smul a (differentiableAt_const _) (M.g_diff hx),D_const]
  simp only [smul_apply,add_apply,smul_eq_mul,zero_mul,add_zero]

theorem scaled_connection (hx : x ∈ M.domain) : (M.scaleBy c hc).Γ x = M.Γ x := by
  ext a b : 2
  apply (M.scaleBy c hc).g_ext hx
  intro d
  rw [(M.scaleBy c hc).koszul hx,M.scaled_pair hc,M.koszul hx,M.scaled_D hc hx,
    M.scaled_D hc hx,M.scaled_D hc hx]
  ring

theorem scaled_cov (hx : x ∈ M.domain) (a : Vec) (Y : Vec → Vec) :
    (M.scaleBy c hc).cov id a Y x = M.cov id a Y x := by
  simp only [cov,id_eq,M.scaled_connection hc hx]

theorem scaled_curvature (hx : x ∈ M.domain) (a b d : Vec) :
    (M.scaleBy c hc).R x a b d = M.R x a b d := by
  have hh : (M.scaleBy c hc).Γ =ᶠ[𝓝 x] M.Γ :=
    (M.isOpen.eventually_mem hx).mono fun _ hy => M.scaled_connection hc hy
  simp only [R,hh.self_of_nhds,D_congr hh]

theorem scaled_rm (hx : x ∈ M.domain) (a b d e : Vec) :
    (M.scaleBy c hc).rm x a b d e = c^2 * M.rm x a b d e := by
  rw [rm,rm,M.scaled_pair hc,M.scaled_curvature hc hx]

theorem scaled_ric (hx : x ∈ M.domain) (a b : Vec) :
    (M.scaleBy c hc).ric x a b = M.ric x a b := by
  simp only [ric,M.scaled_curvature hc hx]

theorem scaled_vacuum : (M.scaleBy c hc).IsVacuum ↔ M.IsVacuum := by
  constructor <;> intro h x hx a b
  · rw [← M.scaled_ric hc hx]; exact h x hx _ _
  · rw [M.scaled_ric hc hx]; exact h x hx _ _

end Vacuum.Geometry.Lorentz
