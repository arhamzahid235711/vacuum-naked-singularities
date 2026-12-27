module

public import Vacuum.Rough.Integration

/-!
# Quantitative excitation by a nonzero twist

Write the deformation tensor as [[s,t],[t,-s]] and the torsion as
(x,y) in a local oriented orthonormal frame. In this basis the
connection one-form is (-div e₂, div e₁). This file evaluates the
two components of each differential operator in the polar frame.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace Vacuum.Rough.Polar

variable {a : Area} {B : Drift a} {κ : ℝ}

/-- These are sufficient bounds, imposed only at the fixed, nonzero
seed. The two frame derivatives use their actual coordinate actions. -/
structure Fields (a : Area) where
  e : Drift a
  h : Drift a
  s : Scalar
  t : Scalar
  x : Scalar
  y : Scalar
  C : Point → ℝ

namespace Fields

variable (F : Fields a)

def deform (p : Point) := F.s.u p ^ 2 + F.t.u p ^ 2
def torsion (p : Point) := F.x.u p ^ 2 + F.y.u p ^ 2

def k (p : Point) := -F.h.D p
def l (p : Point) := F.e.D p

def div₁ (p : Point) :=
  (F.e.act F.s p - 2*F.k p * F.t.u p) + (F.h.act F.t p + 2*F.l p * F.s.u p)
def div₂ (p : Point) :=
  (F.e.act F.t p + 2*F.k p * F.s.u p) - (F.h.act F.s p - 2*F.l p * F.t.u p)

def err₁ (p : Point) := F.div₁ p - 4*F.x.u p
def err₂ (p : Point) := F.div₂ p - 4*F.y.u p

def force₁ (p : Point) :=
  (F.e.act F.x p - F.k p * F.y.u p) - (F.h.act F.y p + F.l p * F.x.u p)
    + (F.x.u p ^ 2 - F.y.u p ^ 2) - F.C p/4 * F.s.u p
def force₂ (p : Point) :=
  (F.e.act F.y p + F.k p * F.x.u p) + (F.h.act F.x p - F.l p * F.y.u p)
    + 2*F.x.u p*F.y.u p - F.C p/4 * F.t.u p

def j₁ := (F.s.mul F.x).add (F.t.mul F.y)
def j₂ := (F.t.mul F.x).sub (F.s.mul F.y)
def divJ (p : Point) := F.e.divergence F.j₁ p + F.h.divergence F.j₂ p

theorem identity (p : Point) :
    F.force₁ p * F.s.u p + F.force₂ p * F.t.u p =
    F.divJ p - 4*F.torsion p - (F.x.u p*F.err₁ p + F.y.u p*F.err₂ p)
      - F.C p/4*F.deform p
      + (F.s.u p * (F.x.u p ^ 2 - F.y.u p ^ 2) + 2*F.t.u p*F.x.u p*F.y.u p) := by
  simp only [force₁,force₂,divJ,Drift.divergence,j₁,j₂,Drift.act_add,Drift.act_sub,Drift.act_mul,
    err₁,err₂,div₁,div₂,k,l,torsion,deform]
  simp only [Scalar.add,Scalar.sub,Scalar.mul]
  ring

private theorem cubic {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) (x y : ℝ) :
    s*(x^2-y^2)+2*t*x*y ≤ 2*(x^2+y^2) := by
  have a := mul_le_mul_of_nonneg_right (abs_le.mp hs).2 (sq_nonneg x)
  have b := mul_le_mul_of_nonneg_right (abs_le.mp hs).1 (sq_nonneg y)
  have c := mul_nonneg (show 0 ≤ 1-t by linarith [(abs_le.mp ht).2]) (sq_nonneg (x+y))
  have d := mul_nonneg (show 0 ≤ 1+t by linarith [(abs_le.mp ht).1]) (sq_nonneg (x-y))
  linarith only [a,b,c,d]

/-- No derivatives of the O(ε²) Codazzi error are needed. -/
theorem lower (p : Point) (hs : |F.s.u p| ≤ 1) (ht : |F.t.u p| ≤ 1)
    (hc : 1 ≤ F.C p) (he : F.err₁ p ^ 2 + F.err₂ p ^ 2 ≤ κ) :
    F.deform p / 8 - κ/2 - F.divJ p ≤ 2*(F.force₁ p ^ 2 + F.force₂ p ^ 2) := by
  have h1 := F.identity p
  have h2 := cubic hs ht (F.x.u p) (F.y.u p)
  have h3 := mul_le_mul_of_nonneg_right hc
     (show 0 ≤ F.deform p by unfold deform; positivity)
  unfold deform torsion at *
  linarith only [h1,h2,h3,he,sq_nonneg (F.x.u p),sq_nonneg (F.y.u p),
    sq_nonneg (F.x.u p + F.err₁ p),sq_nonneg (F.y.u p + F.err₂ p),
    sq_nonneg (4*F.force₁ p + F.s.u p),sq_nonneg (4*F.force₂ p + F.t.u p)]

def radial (D : Scalar) (κ : ℝ) : Scalar :=
  (Scalar.const (2-4*κ)).sub ((Scalar.const 2).mul D)

theorem scale_identity {D : Scalar} {p : Point}
    (hd : D.u p = B.D p)
    (hr : D.u p - B.act D p = D.u p ^ 2/2 + F.deform p/2 - 4*κ + 2*κ*D.u p) :
    F.deform p = D.u p ^ 2 + 8*κ + B.divergence (radial D κ) p := by
  simp only [Drift.divergence,radial,Drift.act_sub,Drift.act_mul]
  have z (c : ℝ) : B.act (Scalar.const c) p = 0 := by simp [Drift.act,Scalar.const]
  rw [z,z,← hd]
  simp only [Scalar.const,Scalar.sub,Scalar.mul]
  linear_combination -2 * hr

end Fields

theorem Area.positive (a : Area) : 0 < ∫ _ : Point, (1:ℝ) ∂a.vol := by
  rw [a.integral]
  simp only [mul_one]
  apply (integral_pos_iff_support_of_nonneg_ae
    (ae.mono fun _ hp => (a.pos _ hp).le) (finite a.cont)).mpr
  have hi : 0 < cyl inside := by
    rw [open_box,Measure.restrict_apply_self,inside,Measure.prod_prod,
      Real.volume_Ioo,Real.volume_Ioo]
    apply ENNReal.mul_pos <;> exact (ENNReal.ofReal_pos.mpr (by rw [sub_zero]; positivity)).ne'
  exact hi.trans_le (measure_mono (fun _ hp => (a.pos _ hp).ne'))

/-- Scalar projections of the incoming Raychaudhuri, torsion and
stationary shear data needed for the excitation estimate. The norm of
a trace-free symmetric two-tensor in the real orthonormal screen is
twice the squared component length after squaring. -/
structure Excitation (B : Drift a) (κ : ℝ) (F : Fields a) (D : Scalar)
    {W : Type*} [NormedAddCommGroup W] (G : Point → W) : Prop where
  div : ∀ p ∈ inside, D.u p = B.D p
  ray : ∀ p ∈ inside,
    D.u p - B.act D p = D.u p ^ 2/2 + F.deform p/2 - 4*κ + 2*κ*D.u p
  spin : ∀ p ∈ inside, |F.s.u p| ≤ 1 ∧ |F.t.u p| ≤ 1
  expansion : ∀ p ∈ inside, 1 ≤ F.C p
  remainder : ∀ p ∈ inside, F.err₁ p ^ 2 + F.err₂ p ^ 2 ≤ κ
  start : ∀ p ∈ inside, F.force₁ p ^ 2 + F.force₂ p ^ 2 ≤ ‖G p‖^2

namespace Excitation
variable {W : Type*} [NormedAddCommGroup W] {F : Fields a} {D : Scalar} {G : Point → W}
  (h : Excitation B κ F D G)
include h

theorem lower {p : Point} (hp : p ∈ inside) :
    κ/2 + (1/8)*B.divergence (Fields.radial D κ) p - F.divJ p ≤ 2*‖G p‖^2 := by
  obtain ⟨hs,ht⟩ := h.spin p hp
  have he := F.scale_identity (h.div p hp) (h.ray p hp)
  have hf := F.lower p hs ht (h.expansion p hp) (h.remainder p hp)
  linarith only [he,hf,h.start p hp,sq_nonneg (D.u p)]

theorem integrated (hg : ContinuousOn G box) :
    κ/4 * (∫ _ : Point, (1:ℝ) ∂a.vol) ≤ ∫ p, ‖G p‖^2 ∂a.vol := by
  obtain ⟨he,he'⟩ := F.e.green F.j₁
  obtain ⟨hh,hh'⟩ := F.h.green F.j₂
  have hj : Integrable F.divJ a.vol := he.add hh
  have hz : (∫ p, F.divJ p ∂a.vol) = 0 := by
    unfold Fields.divJ
    rw [integral_add he hh,he',hh',add_zero]
  obtain ⟨hd,hd'⟩ := B.green (Fields.radial D κ)
  have h₀ := ((integrable_const (μ := a.vol) (κ/2)).add
    (hd.const_mul (1/8))).sub hj
  have hi := a.int (hg.norm.pow 2)
  have hv : ∀ᵐ p ∂a.vol, p ∈ inside :=
    (withDensity_absolutelyContinuous cyl (fun p => ENNReal.ofReal (a.w p))).ae_le ae
  have hw := integral_mono_ae h₀ (hi.const_mul 2) (hv.mono fun _ hp => h.lower hp)
  simp only [Pi.sub_apply,Pi.pow_apply] at hw
  rw [integral_sub ((integrable_const _).add (hd.const_mul (1/8))) hj] at hw
  simp only [Pi.add_apply] at hw
  rw [integral_add (integrable_const _) (hd.const_mul (1/8)),integral_const_mul,
    integral_const_mul,hd',hz,integral_const,smul_eq_mul] at hw
  rw [integral_const,smul_eq_mul]
  linarith

theorem positive (hk : 0 < κ) (hg : ContinuousOn G box) :
    0 < ∫ p, ‖G p‖^2 ∂a.vol :=
  (mul_pos (by positivity : 0 < κ/4) a.positive).trans_le (h.integrated hg)

end Excitation

theorem torsion_error {D : Scalar} {F : Fields a} {p : Point} {L₁ L₂ : ℝ}
    (h₁ : (2-D.u p)*F.x.u p - L₁ = F.div₁ p/2 - F.e.act D p/2)
    (h₂ : (2-D.u p)*F.y.u p - L₂ = F.div₂ p/2 - F.h.act D p/2)
    (h : 3*(F.e.act D p^2+F.h.act D p^2)+
      12*((D.u p)^2 * F.torsion p + L₁^2 + L₂^2) ≤ κ) :
    F.err₁ p^2 + F.err₂ p^2 ≤ κ := by
  have re : F.err₁ p = F.e.act D p - 2*D.u p*F.x.u p - 2*L₁ := by
    unfold Fields.err₁; linear_combination -2*h₁
  have im : F.err₂ p = F.h.act D p - 2*D.u p*F.y.u p - 2*L₂ := by
    unfold Fields.err₂; linear_combination -2*h₂
  have aux (x y z : ℝ) : (x-2*y-2*z)^2 ≤ 3*x^2 + 12*y^2 + 12*z^2 := by
    nlinarith only [sq_nonneg (x+2*y),sq_nonneg (x+2*z),sq_nonneg (2*y-2*z)]
  rw [re,im,mul_assoc 2 (D.u p),mul_assoc 2 (D.u p)]
  unfold Fields.torsion at h
  linarith only [h,aux (F.e.act D p) (D.u p*F.x.u p) L₁,aux (F.h.act D p) (D.u p*F.y.u p) L₂]

end Vacuum.Rough.Polar
