module

public import Vacuum.Cap.MetricDerivatives

/-! Differentiated Koszul identity in the genuine chart. Differentiating
the lowering identity avoids any independent assumption about derivatives
of the inverse metric. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Filter Topology

local instance : NormedAddCommGroup Lorentz.Tri :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Vec) (F := Bilinear)
local instance : NormedSpace ℝ Lorentz.Tri :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := Vec) (F := Bilinear)

variable {L : Lorentz} {x : Vec}

private theorem dk_term (hx : x ∈ L.domain) (u a b c : Vec) :
    D u (fun z => D a L.g z b c) x = fderiv ℝ (fderiv ℝ L.g) x u a b c := by
  have hd := ((L.regular x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero
  rw [D_apply₂_const u (D_diff a (L.regular x hx))]
  rw [show D a L.g = (fun z => fderiv ℝ L.g z a) by rfl, D_apply_const u hd]
  rfl

theorem differentiated_koszul (hx : x ∈ L.domain) (u a b c : Vec) :
    L.g x (D u L.Γ x a b) c =
      (1/2 : ℝ) *
        (fderiv ℝ (fderiv ℝ L.g) x u a b c +
          fderiv ℝ (fderiv ℝ L.g) x u b a c -
          fderiv ℝ (fderiv ℝ L.g) x u c a b) -
      D u L.g x (L.Γ x a b) c := by
  have he : (fun y => L.g y (L.Γ y a b) c) =ᶠ[𝓝 x]
      (fun y => (1/2 : ℝ) * (D a L.g y b c + D b L.g y a c - D c L.g y a b)) :=
    (L.isOpen.eventually_mem hx).mono fun _ hy => L.koszul hy a b c
  have hd := D_congr he u
  have hg : DifferentiableAt ℝ (fun y => L.Γ y a b) x :=
    ((L.Γ_diff hx).clm_apply (differentiableAt_const a)).clm_apply (differentiableAt_const b)
  have hv (p q r : Vec) : DifferentiableAt ℝ (fun y => D p L.g y q r) x :=
    ((D_diff p (L.regular x hx)).clm_apply (differentiableAt_const q)).clm_apply
      (differentiableAt_const r)
  have hab : DifferentiableAt ℝ (fun y => D a L.g y b c + D b L.g y a c) x :=
    (hv a b c).add (hv b a c)
  have hh : DifferentiableAt ℝ (fun y => D a L.g y b c + D b L.g y a c - D c L.g y a b) x :=
    hab.sub (hv c a b)
  have hm {F : Vec → ℝ} (hF : DifferentiableAt ℝ F x) :
      D u (fun y => (1/2 : ℝ) * F y) x = (1/2 : ℝ) * D u F x := by
    unfold D
    rw [fderiv_const_mul hF]
    rfl
  rw [D_apply₂ u (L.g_diff hx) hg (differentiableAt_const c),
    D_apply₂_const u (L.Γ_diff hx), D_const, map_zero, add_zero,
    hm hh, D_sub u hab (hv c a b),
    D_add u (hv a b c) (hv b a c), dk_term hx, dk_term hx, dk_term hx] at hd
  rw [← hd]
  ring

end Vacuum.Cap
