module

public import Vacuum.Global.ConstantDilation

/-!
# The normalized derivative along a homothety (MS-R2)

Write J = t⁻¹ dΦ where Φ pulls back the target metric to t² times
the source metric. We prove the exact equation for J and the first
derivative bound used in the chart-retention argument.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

def scaledJet (t : ℝ) (Φ : R4 → R4) (x : R4) : End4 := t⁻¹ • fderiv ℝ Φ x

theorem jet_scale {t : ℝ} (ht : 0 < t) (Φ : R4 → R4) (x : R4) :
    fderiv ℝ Φ x = t • scaledJet t Φ x := by
  rw [scaledJet,smul_inv_smul₀ ht.ne']

theorem jet_eval {t : ℝ} (ht : 0 < t) (Φ : R4 → R4) (x v : R4) :
    fderiv ℝ Φ x v = t • scaledJet t Φ x v := by
  rw [jet_scale ht]
  rfl

theorem norm_apply₂ {B : Symbol4} {C : ℝ} (h : ‖B‖ ≤ C) (v w : R4) :
    ‖B v w‖ ≤ C * ‖v‖ * ‖w‖ :=
  (B.le_opNorm₂ v w).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (norm_nonneg _))

/-- A bound for JΓ(v,w) − t Γ'(Jv,Jw) as a bilinear map. -/
theorem scaled_ode_bound {B G G' : Symbol4} {J : End4} {M t : ℝ}
    (ht : 0 < t) (hM : 0 ≤ M) (hG : ‖G‖ ≤ M) (hG' : ‖G'‖ ≤ M)
    (he : ∀ v w, B v w = J (G v w) - t • G' (J v) (J w)) :
    ‖B‖ ≤ M * ‖J‖ + t * M * ‖J‖ ^ 2 := by
  apply B.opNorm_le_bound (by positivity)
  intro v
  apply (B v).opNorm_le_bound (by positivity)
  intro w
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have h₁ := (J.le_opNorm (G v w)).trans (mul_le_mul_of_nonneg_left
    (norm_apply₂ hG v w) (norm_nonneg J))
  have h₂ := (norm_apply₂ hG' (J v) (J w)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (J.le_opNorm v) hM) (J.le_opNorm w)
    (norm_nonneg _) (by positivity))
  rw [norm_smul,Real.norm_of_nonneg ht.le]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ ht.le]

namespace IsometryJet
variable {A D : CoordinateData} {t : ℝ} {Φ : R4 → R4} {x : R4}
  (h : IsometryJet (A.scaled t) D Φ x)
include h

theorem scaled_metric (ht : 0 < t) (v w : R4) :
    A.g x v w = D.g (Φ x) (scaledJet t Φ x v) (scaledJet t Φ x w) := by
  have hm := h.metric_at v w
  rw [CoordinateData.scaled_g, jet_eval ht _ _ v, jet_eval ht _ _ w] at hm
  simp only [map_smul,smul_eq_mul] at hm
  apply mul_left_cancel₀ (sq_pos_of_pos ht).ne'
  rw [hm]
  change t * (t * D.g (Φ x) (scaledJet t Φ x v) (scaledJet t Φ x w)) = _
  ring

theorem scaled_invertible (ht : 0 < t) : (scaledJet t Φ x).IsInvertible := by
  obtain ⟨B,hB⟩ := h.invertible
  let L := (LinearEquiv.smulOfNeZero ℝ R4 t⁻¹ (inv_ne_zero ht.ne')).toContinuousLinearEquiv
  exact ⟨B.trans L,by rw [scaledJet,← hB]; rfl⟩

theorem scaled_derivative :
    HasFDerivAt (scaledJet t Φ) (fderiv ℝ (scaledJet t Φ) x) x :=
  (h.J_deriv.const_smul (t⁻¹ : ℝ)).differentiableAt.hasFDerivAt

theorem scaled_connection (ht : 0 < t) (v w : R4) :
    fderiv ℝ (scaledJet t Φ) x v w = scaledJet t Φ x (A.Γ x v w) -
      t • D.Γ (Φ x) (scaledJet t Φ x v) (scaledJet t Φ x w) := by
  have hd : HasFDerivAt (scaledJet t Φ)
      (t⁻¹ • fderiv ℝ (fderiv ℝ Φ) x) x := h.J_deriv.const_smul t⁻¹
  rw [hd.fderiv]
  change t⁻¹ • (fderiv ℝ (fderiv ℝ Φ) x v w) = _
  rw [eq_sub_of_add_eq (h.connection v w),smul_sub]
  congr 1
  rw [jet_eval ht Φ x v,jet_eval ht Φ x w]
  simp [smul_smul,ht.ne']

theorem scaled_bound {M L : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (hL : 0 < L) (he : t * L ≤ 1)
    (hG : ‖A.Γ x‖ ≤ M) (hG' : ‖D.Γ (Φ x)‖ ≤ M) (hJ : ‖scaledJet t Φ x‖ ≤ 2 * L) :
    ‖fderiv ℝ (scaledJet t Φ) x‖ ≤ 6 * M * L := by
  refine (scaled_ode_bound ht hM hG hG' (h.scaled_connection ht)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left hJ hM
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hJ 2)
    (mul_nonneg ht.le hM)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left he (mul_nonneg hM hL.le)]

end IsometryJet
end Vacuum.Global
