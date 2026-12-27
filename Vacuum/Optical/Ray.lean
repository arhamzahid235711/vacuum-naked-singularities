module

public import Vacuum.Optical.Parameter
public import Vacuum.Geometry.Sachs
public import Vacuum.Geometry.ScreenCalc
public import Mathlib.Analysis.Matrix.Normed

/-!
# Marked optics in compactified affine distance

The metric on a cut of a single generator is G(s). Its area factor is
s F(u) and its unimodular part is C(u), where u = s/(1+s). The endpoint
values are those of the continuous extensions, when available.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace Vacuum.Optical
open Geometry

structure Ray where
  G : ℝ → Screen
  C : ℝ → Screen
  F : ℝ → ℝ

namespace Ray
variable {q : Ray} {s u : ℝ}

def Y (q : Ray) (u : ℝ) := shear (q.C u) (sdiff q.C u)
def slope (q : Ray) (u : ℝ) := q.F u + u*(1-u)*deriv q.F u
def D (q : Ray) (u : ℝ) :=
  shear (q.C u) (sdiff (sdiff q.C) u - sdiff q.C u * ((q.C u)⁻¹ * sdiff q.C u))

/-- Only first derivatives are required at all interior points, including a cut.
The second derivative will be needed only almost everywhere. -/
structure Regular (q : Ray) : Prop where
  factor : ∀ s : ℝ, 0 < s → area (q.G s) = s * q.F (compact s)
  shape : ∀ s : ℝ, 0 < s → conformal (q.G s) = q.C (compact s)
  unimodular : ∀ u ∈ Ioo (0:ℝ) 1, (q.C u).det = 1
  positive : ∀ u ∈ Ioo (0:ℝ) 1, 0 < q.F u
  first : ∀ u ∈ Ioo (0:ℝ) 1, HasScreenDerivAt q.C (sdiff q.C u) u
  scalar : ∀ u ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ q.F u
  second : ∀ᵐ u ∂volume.restrict (Ioo (0:ℝ) 1),
    HasScreenDerivAt (sdiff q.C) (sdiff (sdiff q.C) u) u

theorem parameter_change {C : ℝ → Screen} {H : Screen}
    (dC : HasScreenDerivAt C H (compact s)) (hs : 0 < s) :
    HasScreenDerivAt (C ∘ compact) (((1-compact s)^2) • H) s := by
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,mul_comm]
  exact (dC i j).comp s (compact_deriv hs)


theorem Regular.area_deriv (h : q.Regular) (hs : 0 < s) :
    HasDerivAt (area ∘ q.G) (q.slope (compact s)) s := by
  have hu := compact_mem hs
  have hd := (hasDerivAt_id' s).fun_mul
    ((h.scalar _ hu).hasDerivAt.comp s (compact_deriv hs))
  have he : q.slope (compact s) = 1*q.F (compact s) +
      s*(deriv q.F (compact s) * (1-compact s)^2) := by
    unfold slope
    conv_rhs => arg 2; arg 1; rw [← affine_compact hs,affine]
    have hh := sub_pos.mpr hu.2
    field_simp
  rw [he]
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs] with t ht using h.factor t ht

theorem Regular.shear_eq (h : q.Regular) (hs : 0 < s) :
    cutShear q.G s = ((1-compact s)^2) • q.Y (compact s) := by
  have der := parameter_change (h.first _ (compact_mem hs)) hs
  have he : conformal ∘ q.G =ᶠ[𝓝 s] q.C ∘ compact := by
    filter_upwards [lt_mem_nhds hs] with t ht using h.shape t ht
  rw [cutShear,h.shape s hs,(der.congr he).sdiff_eq,Y,shear,shear,
    Matrix.mul_smul,smul_comm]


theorem Regular.Y_deriv (h : q.Regular) (hu : u ∈ Ioo (0:ℝ) 1)
    (d2 : HasScreenDerivAt (sdiff q.C) (sdiff (sdiff q.C) u) u) :
    HasScreenDerivAt q.Y (q.D u) u := by
  have hd := (h.first u hu).inv_mul d2 (by rw [h.unimodular u hu]; norm_num)
  have he := hd.smul (hasDerivAt_const u (1/2 : ℝ))
  rw [zero_smul,zero_add] at he
  exact he

theorem Regular.shear_deriv (h : q.Regular) (hs : 0 < s)
    (d2 : HasScreenDerivAt (sdiff q.C) (sdiff (sdiff q.C) (compact s)) (compact s)) :
    HasScreenDerivAt (cutShear q.G)
      ((2*(1-compact s)*(-(1-compact s)^2)) • q.Y (compact s) +
        ((1-compact s)^2) • (((1-compact s)^2) • q.D (compact s))) s := by
  have hd := parameter_change (h.Y_deriv (compact_mem hs) d2) hs
  have he := hd.smul (((compact_deriv hs).const_sub 1).pow 2)
  norm_num at he
  rw [mul_neg,neg_smul]
  apply he.congr
  filter_upwards [lt_mem_nhds hs] with t ht using h.shear_eq ht


/-- The matrix density for the once-weighted curvature measure, with respect to du. -/
def density (q : Ray) (u : ℝ) : Screen :=
  -(1-u) • (u • q.D u + (2*(1+u*deriv q.F u / q.F u)) • q.Y u)

theorem Regular.curvature_eq (h : q.Regular) :
    ∀ᵐ u ∂volume.restrict (Ioo (0:ℝ) 1),
      (jac u * affine u) • markedCurvature q.G (affine u) = q.density u := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,h.second] with u hu d2
  have hs := affine_pos hu
  have dc := compact_affine hu
  have h2 : HasScreenDerivAt (sdiff q.C)
      (sdiff (sdiff q.C) (compact (affine u))) (compact (affine u)) := by
    rw [dc]; exact d2
  rw [markedCurvature,(h.shear_deriv hs h2).sdiff_eq,(h.area_deriv hs).deriv,
      h.shear_eq hs,h.factor _ hs,dc,slope,density,jac,affine]
  have ha := hu.1
  have hb := sub_pos.mpr hu.2
  have hc := h.positive u hu
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.add_apply,Matrix.neg_apply]
  field_simp
  ring

end Ray
end Vacuum.Optical
