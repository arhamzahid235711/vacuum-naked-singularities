module

public import Vacuum.Global.ScalePropagation

/-!
# A nearly parallel coframe in the fixed source chart (MS-R2)

Normalize the target differential by its value at the centre of
a small ball. The inverse matrix estimate follows from the metric
identity, without a uniform bound on its condition number.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace Vacuum.Global

theorem Lorentzian.dual_bound {g : Bilinear4} (h : Lorentzian g) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, ‖v‖ ≤ C * ‖g v‖ := by
  have hp (v : R4) (hv : v ∈ sphere (0 : R4) 1) : 0 < ‖g v‖ := by
    apply norm_pos_iff.mpr
    intro he
    have h₀ := h.nondegenerate (u := v) fun w => by rw [he]; rfl
    simp [h₀] at hv
  obtain ⟨c,hc,hmin⟩ := (isCompact_sphere (0 : R4) 1).exists_forall_le'
    g.continuous.norm.continuousOn hp
  refine ⟨c⁻¹,inv_pos.mpr hc,fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hpos := norm_pos_iff.mpr hv
  have he : ‖v‖⁻¹ • v ∈ sphere (0 : R4) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hpos.ne']
  have hh : c ≤ ‖g (‖v‖⁻¹ • v)‖ := hmin _ he
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),
    le_inv_mul_iff₀ hpos] at hh
  rw [le_inv_mul_iff₀ hc,mul_comm]
  exact hh

theorem metric_inverse_bound {g g' : Bilinear4} {J : End4} {C : ℝ}
    (h : ∀ v, ‖v‖ ≤ C * ‖g v‖) (hc : 0 < C)
    (hJ : J.IsInvertible) (he : ∀ v w, g v w = g' (J v) (J w)) :
    ‖J.inverse‖ ≤ C * ‖g'‖ * ‖J‖ := by
  apply J.inverse.opNorm_le_bound (by positivity)
  intro u
  refine (h (J.inverse u)).trans ?_
  have eq : g (J.inverse u) = (g' u).comp J := by
    ext v
    rw [he,show J (J.inverse u) = u from (hJ.inverse_apply_eq.mp rfl).symm]
    rfl
  rw [eq]
  have hb := ((g' u).opNorm_comp_le J).trans
    (mul_le_mul_of_nonneg_right (g'.le_opNorm u) (norm_nonneg J))
  exact (mul_le_mul_of_nonneg_left hb hc.le).trans (le_of_eq (by ring))

/-- Pointwise postcomposition with a fixed matrix. -/
def postMatrix (P : End4) : End4 →L[ℝ] End4 := ContinuousLinearMap.compL ℝ R4 R4 R4 P

/-- The right side of the equation dP(v)w = P Γ(v,w). -/
def parallelRhs (P : End4) (G : Symbol4) : Symbol4 := (postMatrix P).comp G

theorem parallelRhs_apply (P : End4) (G : Symbol4) (u v : R4) :
    parallelRhs P G u v = P (G u v) := rfl

theorem parallelRhs_bound (P : End4) (G : Symbol4) :
    ‖parallelRhs P G‖ ≤ ‖P‖ * ‖G‖ := by
  refine ((postMatrix P).opNorm_comp_le G).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg G))
  apply (postMatrix P).opNorm_le_bound (norm_nonneg _)
  exact fun J => P.opNorm_comp_le J

def normalizedFrame (t : ℝ) (Φ : R4 → R4) (z x : R4) : End4 :=
  postMatrix (scaledJet t Φ z).inverse (scaledJet t Φ x)

/-- The approximate parallel equation, normalized at z. No size
assumption on the derivative or value away from z is included. -/
structure ApproxFrame (G : R4 → Symbol4) (z : R4) (S : Set R4)
    (P : R4 → End4) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  anchor : P z = ContinuousLinearMap.id ℝ R4
  reg : ∀ x ∈ S, HasFDerivAt P (fderiv ℝ P x) x
  residual : ∀ x ∈ S, ‖fderiv ℝ P x - parallelRhs (P x) (G x)‖ ≤ δ

namespace IsometryJet
variable {A D : CoordinateData} {t : ℝ} {Φ : R4 → R4} {x z : R4}
  (h : IsometryJet (A.scaled t) D Φ x)
include h

theorem normalized_derivative :
    HasFDerivAt (normalizedFrame t Φ z)
      (parallelRhs (scaledJet t Φ z).inverse (fderiv ℝ (scaledJet t Φ) x)) x :=
  (postMatrix (scaledJet t Φ z).inverse).hasFDerivAt.comp x h.scaled_derivative

theorem normalized_residual (ht : 0 < t) :
    ‖fderiv ℝ (normalizedFrame t Φ z) x -
      parallelRhs (normalizedFrame t Φ z x) (A.Γ x)‖ ≤
      ‖(scaledJet t Φ z).inverse‖ * t * ‖D.Γ (Φ x)‖ * ‖scaledJet t Φ x‖ ^ 2 := by
  rw [(h.normalized_derivative (z := z)).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let J := scaledJet t Φ x
  let K := (scaledJet t Φ z).inverse
  change ‖K (fderiv ℝ (scaledJet t Φ) x u v) - K (J (A.Γ x u v))‖ ≤ _
  rw [h.scaled_connection ht,map_sub,show K (scaledJet t Φ x (A.Γ x u v)) -
      K (t • D.Γ (Φ x) (J u) (J v)) - K (J (A.Γ x u v)) =
      -K (t • D.Γ (Φ x) (J u) (J v)) from sub_right_comm _ _ _ |>.trans (by simp [J]),
    norm_neg,map_smul,norm_smul,Real.norm_of_nonneg ht.le]
  have h₁ := ((D.Γ (Φ x)).le_opNorm₂ (J u) (J v)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (J.le_opNorm u) (norm_nonneg (D.Γ (Φ x)))) (J.le_opNorm v)
      (norm_nonneg _) (by positivity))
  have h₂ := (K.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg K))
  exact (mul_le_mul_of_nonneg_left h₂ ht.le).trans (le_of_eq (by dsimp [J,K]; ring))

end IsometryJet
end Vacuum.Global
