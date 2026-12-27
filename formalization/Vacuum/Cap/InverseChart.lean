module

public import Vacuum.Cap.PassingCharts

/-!
# The reverse transition of the spherical null frames

Only the forward transition is needed on the approximating gauges. The
inverse uses the conjugate phase at the inverted point, including its
effect on the two screen vectors.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Switch

open Geometry Spin Spherical Round Set Filter
open scoped Topology ComplexConjugate

variable {M N : Lorentz} {E F : Tetrad} {x : Vec}

theorem here (hx : angles x ∈ punctured) : ∀ᶠ y in 𝓝 x, angles y ∈ punctured :=
  angles.continuous.continuousAt.eventually (punctured_open.eventually_mem hx)

theorem there (hx : angles x ∈ punctured) : angles (changeChart x) ∈ punctured := by
  rw [change_angles]
  exact invert_mem hx

theorem twice (hx : angles x ∈ punctured) : changeChart (changeChart x) = x := by
  rw [change_apply,change_u,change_v,change_angles,invert_involutive hx,place_angles]

theorem inverse_D (hx : angles x ∈ punctured) (v : Vec) :
    D (D v changeChart x) changeChart (changeChart x) = v := by
  have h (u : Vec) (hu : angles u ∈ punctured) :=
    (chart_smooth hu 1).differentiableAt one_ne_zero
  rw [← D_comp v (h _ (there hx)) (h _ hx)]
  exact (D_congr ((here hx).mono fun _ hy => twice hy :
    changeChart ∘ changeChart =ᶠ[𝓝 x] id) v).trans (D_id _ _)

theorem reverse_phase (hx : angles x ∈ punctured) :
    changePhase (changeChart x) = conj (changePhase x) := by
  simp [changePhase,change_angles,unit,invert_complex hx,div_eq_mul_inv,mul_comm]

theorem smooth (hx : angles x ∈ punctured) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n changePhase x := by
  have hc : ContDiffAt ℝ n complexCoord (angles x) := by
    have hv (i : Fin 2) : ContDiffAt ℝ n (fun z : Point => (z i : ℂ)) (angles x) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_apply ℝ _ _ _)
    exact (hv 0).add ((contDiffAt_const (c:=Complex.I)).mul (hv 1))
  have hn := Complex.conjCLE.contDiff.contDiffAt.comp _ hc
  have hr := hn.neg.mul (hc.inv (complexCoord_nonzero hx))
  simp only [Pi.inv_def,← div_eq_mul_inv] at hr
  exact hr.comp _ angles.contDiff.contDiffAt

theorem uncouple {u v a b : Vec} {q : ℂ} (hn : Complex.normSq q = 1)
    (h₁ : u = q.re • a - q.im • b) (h₂ : v = q.im • a + q.re • b) :
    a = (conj q).re • u - (conj q).im • v ∧
    b = (conj q).im • u + (conj q).re • v := by
  rw [Complex.normSq_apply] at hn
  simp only [h₁,h₂,Complex.conj_re,Complex.conj_im]
  constructor
  · ext i
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination -a i * hn
  · ext i
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination -b i * hn

theorem undo {y : Vec} (hy : angles y ∈ punctured)
    (hn : Complex.normSq (changePhase (changeChart y)) = 1)
    (h₁ : F 2 (changeChart (changeChart y)) =
      D (rotated₁ E (changeChart y) (changePhase (changeChart y))) changeChart (changeChart y))
    (h₂ : F 3 (changeChart (changeChart y)) =
      D (rotated₂ E (changeChart y) (changePhase (changeChart y))) changeChart (changeChart y)) :
    Complex.normSq (changePhase y) = 1 ∧
      E 2 (changeChart y) = D (rotated₁ F y (changePhase y)) changeChart y ∧
      E 3 (changeChart y) = D (rotated₂ F y (changePhase y)) changeChart y := by
  have h₁' := congrArg (fun w => D w changeChart (changeChart (changeChart y))) h₁
  have h₂' := congrArg (fun w => D w changeChart (changeChart (changeChart y))) h₂
  rw [inverse_D (there hy),twice hy] at h₁' h₂'
  have h := uncouple hn h₁' h₂'
  rw [reverse_phase hy,Complex.conj_conj] at h
  rw [reverse_phase hy,Complex.normSq_conj] at hn
  simp only [rotated₁,rotated₂,D,map_sub,map_smul,map_add]
  exact ⟨hn,h⟩

theorem backward (hx : angles x ∈ punctured)
    (h : TransitionAt M N E F changeChart changePhase (changeChart x)) :
    TransitionAt N M F E changeChart changePhase x := by
  have hc := (chart_smooth hx 0).continuousAt
  have ht := h.isometry.target
  have hf := h.right
  rw [twice hx] at ht hf
  refine ⟨⟨ht,h.isometry.domain,chart_smooth hx 2,?_⟩,hf,h.left,?_,?_⟩
  · filter_upwards [here hx,hc.eventually h.isometry.metric] with y hy hh v w
    have hu := hh (D v changeChart y) (D w changeChart y)
    rw [inverse_D hy,inverse_D hy,twice hy] at hu
    exact hu.symm
  · filter_upwards [here hx,hc.eventually h.normal] with y hy hh i hi
    have hu := congrArg (fun w => D w changeChart (changeChart (changeChart y))) (hh i hi)
    rw [inverse_D (there hy),twice hy] at hu
    exact hu.symm
  filter_upwards [here hx,hc.eventually h.turn] with y hy hh
  exact undo hy hh.1 hh.2.1 hh.2.2

theorem reverse {u v : ℝ} (h : joined M N E F u v) : joined N M F E u v := by
  intro z hz
  have he : angles (place u v z) ∈ punctured := by rwa [angle_place]
  apply backward he
  rw [transition]
  exact h _ (invert_mem hz)

end Vacuum.Cap.Switch
