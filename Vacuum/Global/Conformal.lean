module

public import Vacuum.Global.AffineBounds

/-!
# Physical and compactified connections on a null ray

The two metrics use the same coordinates. On the physical side
D.g = Ω² A.g. Differentiating this identity proves the null acceleration
change and the temporal Hessian formula used for affine completeness.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

/-- Directional quadratic Hessian in a coordinate metric. -/
def hessian (D : CoordinateData) (T : R4 → ℝ) (x v : R4) : ℝ :=
  fderiv ℝ (fderiv ℝ T) x v v - fderiv ℝ T x (D.Γ x v v)

/-- Local, oriented conformal equality on the positive side. -/
structure ConformalJet (A D : CoordinateData) (Ω : R4 → ℝ) (x : R4) : Prop where
  src : A.LeviAt x
  tgt : D.LeviAt x
  positive : 0 < Ω x
  regular : DifferentiableAt ℝ Ω x
  metric : ∀ᶠ y in 𝓝 x, D.g y = Ω y ^ 2 • A.g y
  future : D.g x (D.T x) (A.T x) < 0

namespace ConformalJet
variable {A D : CoordinateData} {x v : R4} {Ω : R4 → ℝ}
  (h : ConformalJet A D Ω x)
include h

theorem metric_at (u z : R4) : D.g x u z = Ω x ^ 2 * A.g x u z := by
  rw [h.metric.self_of_nhds]
  rfl

theorem null (hv : A.null x v) : D.null x v := by
  have ht : FutureTimelike (D.g x) (A.T x) (D.T x) :=
    ⟨h.tgt.orient, (h.tgt.signature.symm _ _).trans_lt h.future⟩
  have hsq : 0 < Ω x ^ 2 := sq_pos_of_pos h.positive
  have hA : D.g x (A.T x) (A.T x) < 0 := by
    rw [h.metric_at]
    exact mul_neg_of_pos_of_neg hsq h.src.orient
  have hN : FutureNull (D.g x) (A.T x) v :=
    ⟨by rw [h.metric_at,hv.1,mul_zero], by rw [h.metric_at]; exact mul_neg_of_pos_of_neg hsq hv.2⟩
  exact ⟨hN.1,h.tgt.signature.future_pair hA ht hN⟩

theorem metric_deriv (w u z : R4) : fderiv ℝ D.g x w u z =
    Ω x ^ 2 * fderiv ℝ A.g x w u z + 2 * Ω x * fderiv ℝ Ω x w * A.g x u z := by
  have hD := (h.tgt.deriv.hasFDerivAt.clm_apply
    (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const z x)
  have hA := (h.src.deriv.hasFDerivAt.clm_apply
    (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const z x)
  have he := hD.unique (((h.regular.hasFDerivAt.pow 2).mul hA).congr_of_eventuallyEq
    (h.metric.mono fun y hy => by simp [hy]))
  have he' := congrArg (fun f : R4 →L[ℝ] ℝ => f w) he
  simp at he'
  rw [he']
  ring

/-- Difference of the symbols, paired against a third vector. -/
def pair (A D : CoordinateData) (x w u z : R4) :=
  D.g x (D.Γ x w u - A.Γ x w u) z

theorem pair_symmetric (w u z : R4) : pair A D x w u z = pair A D x u w z := by
  unfold pair
  rw [h.src.symm w u, h.tgt.symm w u]

theorem pair_identity (w u z : R4) :
    pair A D x w u z + pair A D x w z u =
      2 * fderiv ℝ Ω x w / Ω x * D.g x u z := by
  have hd := h.metric_deriv w u z
  rw [h.src.compat, h.tgt.compat] at hd
  have hscale : 2 * fderiv ℝ Ω x w / Ω x * D.g x u z =
      2 * Ω x * fderiv ℝ Ω x w * A.g x u z := by
    rw [h.metric_at]
    field_simp [h.positive.ne']
  rw [hscale, pair, pair, h.tgt.signature.symm (D.Γ x w z - A.Γ x w z)]
  simp [map_sub]
  rw [h.metric_at (A.Γ x w u), h.metric_at u (A.Γ x w z)]
  linarith only [hd]

/-- Null geodesic acceleration changes only by the tangential term. -/
theorem null_connection (hv : A.null x v) :
    D.Γ x v v - A.Γ x v v = (2 * fderiv ℝ Ω x v / Ω x) • v := by
  apply sub_eq_zero.mp
  apply h.tgt.signature.nondegenerate
  intro z
  have hz := h.pair_identity z v v
  rw [(h.null hv).1, mul_zero, h.pair_symmetric z v] at hz
  have hp : pair A D x v v z = 2 * fderiv ℝ Ω x v / Ω x * D.g x v z := by
    linarith only [hz,h.pair_identity v v z]
  have he : D.g x (D.Γ x v v - A.Γ x v v) z =
      D.g x ((2 * fderiv ℝ Ω x v / Ω x) • v) z := by
    rw [map_smul]
    exact hp
  rw [map_sub]
  simpa using sub_eq_zero.mpr he

theorem null_hessian (T : R4 → ℝ) (hv : A.null x v) :
    hessian A T x v - 2 * fderiv ℝ Ω x v * fderiv ℝ T x v / Ω x = hessian D T x v := by
  have he := congrArg (fderiv ℝ T x) (h.null_connection hv)
  rw [map_sub, map_smul, smul_eq_mul] at he
  unfold hessian
  rw [show 2 * fderiv ℝ Ω x v * fderiv ℝ T x v / Ω x =
    (2 * fderiv ℝ Ω x v / Ω x) * fderiv ℝ T x v by ring]
  linarith only [he]

end ConformalJet
end Vacuum.Global
