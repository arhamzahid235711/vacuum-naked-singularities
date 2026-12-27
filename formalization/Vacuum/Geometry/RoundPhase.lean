module

public import Vacuum.Geometry.RoundModes
public import Vacuum.Geometry.DyadCurvature
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Derivative of the spin multiplier at each of the five weights.
Both off-diagonal couplings have their required adjacent multiplier.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Complex
open scoped ComplexConjugate

variable {x : Vec}

theorem chart_phase_diff (h : angles x ∈ punctured) : DifferentiableAt ℝ changePhase x :=
  (unit_diff h).comp x angles.differentiableAt

theorem conj_phase_diff (h : angles x ∈ punctured) :
    DifferentiableAt ℝ (fun y => conj (changePhase y)) x :=
  conjCLE.differentiableAt.comp x (chart_phase_diff h)

theorem changePhase_norm (h : angles x ∈ punctured) : normSq (changePhase x) = 1 := by
  rw [normSq_eq_norm_sq,changePhase,norm_unit h,one_pow]

theorem changePhase_conj (h : angles x ∈ punctured) (a : Vec) :
    D a (fun y => conj (changePhase y)) x = conj (D a changePhase x) := by
  change D _ (conjCLE.toContinuousLinearMap ∘ changePhase) _ = _
  rw [D_comp _ conjCLE.toContinuousLinearMap.differentiableAt (chart_phase_diff h)]
  rw [D,ContinuousLinearMap.fderiv]
  rfl

theorem dyad_diff (h : angles x ∈ punctured) (i : Fin 5) :
    DifferentiableAt ℝ (fun y => dyadPhase (changePhase y) i) x := by
  fin_cases i
  · exact (chart_phase_diff h).pow 2
  · exact chart_phase_diff h
  · exact differentiableAt_const _
  · exact conj_phase_diff h
  · exact (conj_phase_diff h).pow 2

theorem dyad_derivative (m : Mode) (h : angles x ∈ punctured) (i : Fin 5) :
    D (m.vector x) (fun y => dyadPhase (changePhase y) i) x =
      (4-2*(i.val:ℂ)) * ((m.spin x).A - ((counterpart m).spin (changeChart x)).A) *
        dyadPhase (changePhase x) i := by
  have hd := chart_phase_diff h
  have hc := conj_phase_diff h
  have ha : (m.spin x).A - ((counterpart m).spin (changeChart x)).A =
      I * (((counterpart m).spin (changeChart x)).p - ((m.spin x).p : ℂ)) / 2 := by
    apply Complex.ext <;>
      simp [Coefficients.A,Mode.spin,counterpart,mode_normal m x h]
    ring
  rw [ha]
  fin_cases i <;>
    simp [dyadPhase,sq,D_product hd hd,D_product hc hc,changePhase_conj h,
      counterpart_phase m h] <;> ring_nf <;> simp

theorem rotate_next {q p : ℂ} {Y V : Pack} (hq : normSq q = 1)
    (he : ∀ i, V i = p * dyadPhase q i * Y i) (i : Fin 5) :
    q * next V i = p * dyadPhase q i * next Y i := by
  have hu : q * conj q = 1 := by rw [mul_conj,hq,ofReal_one]
  fin_cases i <;> simp [next,he,dyadPhase,sq] <;>
    first | ring1 | linear_combination p * Y 3 * hu |
      linear_combination p * conj q * Y 4 * hu

theorem rotate_prev {q p : ℂ} {Y V : Pack} (hq : normSq q = 1)
    (he : ∀ i, V i = p * dyadPhase q i * Y i) (i : Fin 5) :
    conj q * prev V i = p * dyadPhase q i * prev Y i := by
  have hu : q * conj q = 1 := by rw [mul_conj,hq,ofReal_one]
  fin_cases i <;> simp [prev,he,dyadPhase,sq] <;>
    first | ring1 | linear_combination p * q * Y 0 * hu |
      linear_combination p * Y 1 * hu

end Vacuum.Geometry.Spin.Spherical.Round
