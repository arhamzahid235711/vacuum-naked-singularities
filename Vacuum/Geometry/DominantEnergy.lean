module

public import Vacuum.Geometry.MaxwellModel
public import Vacuum.Geometry.OperatorCalculus
import Mathlib.Tactic.Linarith

/-!
Pull the stress current back by an orthonormal tetrad. The energy controls
all independent components of the form and the flux through a spacelike
slice is comparable with explicit constants from its normal.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

/-- Components of an endomorphism in a fixed linear frame. -/
def inFrame (E : Vec ≃L[ℝ] Vec) (A : Operator) : Operator :=
  E.symm.toContinuousLinearMap.comp (A.comp E.toContinuousLinearMap)

theorem inFrame_apply (E : Vec ≃L[ℝ] Vec) (A : Operator) (v : Vec) :
    inFrame E A v = E.symm (A (E v)) := rfl

theorem inFrame_comp (E : Vec ≃L[ℝ] Vec) (A B : Operator) :
    inFrame E (A.comp B) = (inFrame E A).comp (inFrame E B) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [inFrame_apply,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.apply_symm_apply]

theorem inFrame_trace (E : Vec ≃L[ℝ] Vec) (A : Operator) :
    operatorTrace (inFrame E A) = operatorTrace A := by
  rw [inFrame,operatorTrace_cycle]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  simp

theorem inFrame_zero (E : Vec ≃L[ℝ] Vec) (A : Operator) :
    inFrame E A = 0 ↔ A = 0 := by
  refine ⟨fun h => ?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    have e := DFunLike.congr_fun h (E.symm v)
    simpa [inFrame_apply] using e
  · rintro rfl
    apply ContinuousLinearMap.ext
    intro v
    simp [inFrame_apply]

namespace Lorentz

variable {M : Lorentz} {x : Vec} {A : Operator} {E : Vec ≃L[ℝ] Vec}

def Orthonormal (M : Lorentz) (x : Vec) (E : Vec ≃L[ℝ] Vec) : Prop :=
  ∀ u v, M.g x (E u) (E v) = minkowski u v

theorem Orthonormal.skew (e : M.Orthonormal x E) (h : M.Skew x A) :
    flat.Skew 0 (inFrame E A) := by
  intro u v
  change minkowski _ _ + minkowski _ _ = 0
  rw [inFrame_apply, inFrame_apply, ← e, ← e, E.apply_symm_apply, E.apply_symm_apply]
  exact h _ _

theorem Orthonormal.form (e : M.Orthonormal x E) (A : Operator) (u v : Vec) :
    M.form x A (E u) (E v) = flat.form 0 (inFrame E A) u v := by
  change M.g x (A (E u)) (E v) = minkowski _ _
  rw [inFrame_apply, ← e, E.apply_symm_apply]

theorem inFrame_current (E : Vec ≃L[ℝ] Vec) (A : Operator) (u : Vec) :
    E.symm (stressCurrent A (E u)) = stressCurrent (inFrame E A) u := by
  rw [stressCurrent, stressCurrent, map_sub, map_smul, E.symm_apply_apply,
    ← inFrame_comp, inFrame_trace, inFrame_apply,inFrame_apply,E.apply_symm_apply]

theorem Orthonormal.current_causal (e : M.Orthonormal x E) (h : M.Skew x A) :
    FutureCausal (E.symm (stressCurrent A (E (axis 0)))) := by
  rw [inFrame_current]
  exact (e.skew h).model_current_causal

theorem Orthonormal.energy (e : M.Orthonormal x E) (h : M.Skew x A) :
    M.stress x A (E (axis 0)) (E (axis 0)) = modelEnergy (inFrame E A) := by
  have he := h.current_pair (E (axis 0)) (E (axis 0))
  conv_lhs at he =>
    rw [← E.apply_symm_apply (stressCurrent A _),e,minkowski_axis,inFrame_current,
      (e.skew h).model_current_time]
  simpa [sign] using he.symm

theorem Orthonormal.energy_zero (e : M.Orthonormal x E) (h : M.Skew x A) :
    M.stress x A (E (axis 0)) (E (axis 0)) = 0 ↔ A = 0 := by
  rw [e.energy h, (e.skew h).model_energy_zero, inFrame_zero]

/-- Flux bound for an arbitrary second multiplier expressed in the frame.
When u₀ > r the lower coefficient is strictly positive. -/
theorem Orthonormal.flux_bounds (e : M.Orthonormal x E) (h : M.Skew x A)
    (u : Vec) {r : ℝ} (hr : 0 ≤ r) (hu : sqSpace (space u) ≤ r^2) :
    (u 0 - r) * modelEnergy (inFrame E A) ≤ M.stress x A (E (axis 0)) (E u) ∧
    M.stress x A (E (axis 0)) (E u) ≤ (u 0 + r) * modelEnergy (inFrame E A) := by
  have he := (e.current_causal h).flux_bounds u hr hu
  rw [← e,E.apply_symm_apply,h.current_pair,neg_neg,inFrame_current,
    (e.skew h).model_current_time] at he
  exact he

theorem Orthonormal.strict_flux (e : M.Orthonormal x E) (h : M.Skew x A)
    (u : Vec) {r : ℝ} (hr : 0 ≤ r) (hu : sqSpace (space u) ≤ r^2)
    (ht : r < u 0) (ha : A ≠ 0) : 0 < M.stress x A (E (axis 0)) (E u) := by
  have hn : modelEnergy (inFrame E A) ≠ 0 :=
    mt ((e.skew h).model_energy_zero.trans (inFrame_zero E A)).mp ha
  exact (mul_pos (sub_pos.mpr ht) (lt_of_le_of_ne (modelEnergy_nonneg _) hn.symm)).trans_le
    (e.flux_bounds h u hr hu).1

end Lorentz
end Vacuum.Geometry
