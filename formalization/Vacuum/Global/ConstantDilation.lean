module

public import Vacuum.Global.CausalLink

/-!
# Homotheties and the Levi-Civita connection

A fixed dilation scales the metric by t² and preserves the connection.
The same isometry-jet API therefore handles charts of a contracting
homothetic family, with no derivative taken in its scale parameter.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

abbrev End4 := R4 →L[ℝ] R4

namespace CoordinateData

def scaled (D : CoordinateData) (t : ℝ) : CoordinateData where
  g y := (t ^ 2) • D.g y
  T := D.T
  Γ := D.Γ

theorem scaled_g (D : CoordinateData) (t : ℝ) (x v w : R4) :
    (D.scaled t).g x v w = t ^ 2 * D.g x v w := rfl

theorem LeviAt.scaled {D : CoordinateData} {t : ℝ} {x : R4}
    (h : D.LeviAt x) (ht : 0 < t) : (D.scaled t).LeviAt x := by
  have hd : HasFDerivAt (D.scaled t).g ((t ^ 2) • fderiv ℝ D.g x) x :=
    h.deriv.hasFDerivAt.const_smul (t ^ 2)
  refine ⟨⟨hd.continuousAt,h.time,h.symbol,?_,mul_neg_of_pos_of_neg
    (sq_pos_of_pos ht) h.orient⟩,hd.differentiableAt,h.symm,?_⟩
  · obtain ⟨A,hA⟩ := h.signature
    let L := (LinearEquiv.smulOfNeZero ℝ R4 t⁻¹ (inv_ne_zero ht.ne')).toContinuousLinearEquiv
    refine ⟨A.trans L, fun v w => ?_⟩
    change (D.scaled t).g x (t⁻¹ • A v) (t⁻¹ • A w) = mink v w
    rw [scaled_g]
    simp [hA]
    field_simp
  intro w u v
  rw [hd.fderiv,scaled_g,scaled_g]
  change t ^ 2 * fderiv ℝ D.g x w u v = t ^ 2 * D.g x (D.Γ x w u) v +
    t ^ 2 * D.g x u (D.Γ x w v)
  rw [h.compat,mul_add]

end CoordinateData

namespace IsometryJet
variable {A D E : CoordinateData} {Φ Ψ Θ : R4 → R4} {x : R4}

/-- Composition of isometric germs, allowing any common representative
of the composite on a neighborhood of the base point. -/
theorem comp_jet (h : IsometryJet A D Φ x) (k : IsometryJet D E Ψ (Φ x))
    (he : Θ =ᶠ[𝓝 x] Ψ ∘ Φ) : IsometryJet A E Θ x := by
  have h₀ : Θ x = Ψ (Φ x) := he.self_of_nhds
  have hJ : fderiv ℝ Θ x = (fderiv ℝ Ψ (Φ x)).comp (fderiv ℝ Φ x) :=
    ((k.deriv.comp _ h.deriv).congr_of_eventuallyEq he).fderiv
  refine ⟨h.src,by rw [h₀]; exact k.tgt,(k.reg.comp _ h.reg).congr_of_eventuallyEq he,?_,?_⟩
  · have hf := h.reg.continuousAt.tendsto
    filter_upwards [h.metric,hf.eventually k.metric,he,he.fderiv (𝕜 := ℝ),
      h.reg.eventually (by norm_num),hf.eventually (k.reg.eventually (by norm_num))]
      with y hm hn hy hdy hΦ hΨ
    intro u v
    rw [hm,hn,hy,hdy,fderiv_comp y (hΨ.differentiableAt (by norm_num))
      (hΦ.differentiableAt (by norm_num))]
    rfl
  rw [h₀,hJ]
  exact (k.timelike_push (h.timelike_push ⟨h.src.orient,h.src.orient⟩)).2

end IsometryJet
end Vacuum.Global
