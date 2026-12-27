module

public import Vacuum.Global.TimelikeConformal

/-!
# Ambient timelike data and scalar exit estimates

For this upper bound the single direction V − ηA in the future timelike
cone suffices. We require no physical-coordinate size control on A.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

/-- In the target chart V and A are the ambient velocity and covariant
acceleration. The condition pulls back under every oriented local isometry. -/
structure TimelikeTest (D : CoordinateData) (x V A : R4) (η B : ℝ) : Prop where
  forward : D.timelike x V
  cone : D.timelike x (V - η • A)
  size : |D.g x V V| ≤ B

theorem IsometryJet.test_pull {A D : CoordinateData} {Φ : R4 → R4} {x v a : R4}
    {η B : ℝ} (h : IsometryJet A D Φ x)
    (ht : TimelikeTest D (Φ x) (fderiv ℝ Φ x v) (fderiv ℝ Φ x a) η B) :
    TimelikeTest A x v a η B := by
  refine ⟨h.timelike_pull ht.forward,h.timelike_pull ?_,by rw [h.metric_at]; exact ht.size⟩
  rw [map_sub,map_smul]
  exact ht.cone

/-- The pointwise version of the compactified geometric hypotheses. Only
ordinary first metric derivatives are used. -/
structure TimelikeControlAt (D : CoordinateData) (T Ω : R4 → ℝ) (x : R4) (C M : ℝ) : Prop where
  time : ContDiffAt ℝ 2 T x
  top : T x ≤ M
  temporal : ∀ v, D.timelike x v → 0 < fderiv ℝ T x v
  factor : ∀ v, D.timelike x v → -C * fderiv ℝ T x v ≤ fderiv ℝ Ω x v ∧ fderiv ℝ Ω x v ≤ 0
  hess : ∀ v, D.timelike x v → hessian D T x v ≤ C * (fderiv ℝ T x v) ^ 2
  gradient : ∃ G : R4, (∀ v, D.g x G v = fderiv ℝ Ω x v) ∧ |fderiv ℝ T x G| ≤ C

namespace TimelikeControlAt
variable {A D : CoordinateData} {T Ω : R4 → ℝ} {x v a : R4} {C M η B K : ℝ}

theorem acceleration (h : TimelikeControlAt D T Ω x C M) (hj : ConformalJet A D Ω x)
    (ht : TimelikeTest A x v a η B) (hη : 0 < η)
    (hK : max C (max η⁻¹ (B * C)) ≤ K) :
    hessian A T x v + fderiv ℝ T x a - 2 * fderiv ℝ Ω x v * fderiv ℝ T x v / Ω x ≤
      K * ((fderiv ℝ T x v) ^ 2 + fderiv ℝ T x v + Ω x) := by
  obtain ⟨hKC,hK⟩ := max_le_iff.mp hK
  obtain ⟨hKη,hKB⟩ := max_le_iff.mp hK
  obtain ⟨G,hG,hGT⟩ := h.gradient
  have ht' := hj.timelike ht.forward
  have hw := h.temporal _ ht'
  have ha := h.temporal _ (hj.timelike ht.cone)
  rw [map_sub,map_smul,smul_eq_mul] at ha
  have ha' : fderiv ℝ T x a ≤ K * fderiv ℝ T x v := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hKη hw.le)
    rw [inv_mul_eq_div,le_div_iff₀ hη]
    linarith only [ha]
  have htrace : -(A.g x v v * fderiv ℝ T x G) ≤ K := by
    apply le_trans (neg_le_abs _)
    rw [abs_mul]
    exact (mul_le_mul ht.size hGT (abs_nonneg _) ((abs_nonneg _).trans ht.size)).trans hKB
  have hh := (h.hess _ ht').trans (mul_le_mul_of_nonneg_right hKC (sq_nonneg _))
  linarith only [ha',hh,mul_le_mul_of_nonneg_left htrace hj.positive.le,hj.full_hessian T hG v]

/-- Scalar estimates in a changing chart. The distinguished scalars S and R
are only required to have the relevant germs at this parameter. -/
theorem scalar {z V : ℝ → R4} {S R : ℝ → ℝ} {t : ℝ}
    (h : TimelikeControlAt D T Ω (z t) C M) (hj : ConformalJet A D Ω (z t))
    (hz : ∀ᶠ u in 𝓝 t, HasDerivAt z (V u) u) (hv : HasDerivAt V a t)
    (ht : TimelikeTest A (z t) (V t) (a + A.Γ (z t) (V t) (V t)) η B)
    (hη : 0 < η) (hK : max C (max η⁻¹ (B * C)) ≤ K)
    (hS : S =ᶠ[𝓝 t] T ∘ z) (hR : R =ᶠ[𝓝 t] Ω ∘ z) :
    TimelikeScalarAt S (deriv S) R K M t := by
  obtain ⟨hd,hd'⟩ := temporal_acceleration A h.time hz hv
  have hsd := hd.congr_of_eventuallyEq hS
  have hrd := (hj.regular.hasFDerivAt.comp_hasDerivAt (f := z) t hz.self_of_nhds).congr_of_eventuallyEq hR
  have ht' := hj.timelike ht.forward
  have hw := h.temporal _ ht'
  obtain ⟨hlo,hhi⟩ := h.factor _ ht'
  refine ⟨by rw [hS.self_of_nhds]; exact h.top,by rw [hsd.deriv]; exact hw,
    by rw [hR.self_of_nhds]; exact hj.positive,hsd.differentiableAt.hasDerivAt,
    _,_,hd'.congr_of_eventuallyEq hS.deriv,hrd,?_,hhi,?_⟩
  · rw [hsd.deriv]
    exact (mul_le_mul_of_nonneg_right (neg_le_neg (max_le_iff.mp hK).1) hw.le).trans hlo
  rw [hsd.deriv,hR.self_of_nhds]
  exact h.acceleration hj ht hη hK

end TimelikeControlAt
end Vacuum.Global
