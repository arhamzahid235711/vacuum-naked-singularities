module

public import Vacuum.Geometry.Screen
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Entrywise differentiation on the two-dimensional cut. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry
namespace HasScreenDerivAt

open Filter
open scoped Topology

variable {G H : ℝ → Screen} {g h : Screen} {t : ℝ}

theorem unique (dG : HasScreenDerivAt G g t) (dG' : HasScreenDerivAt G h t) :
    g = h := dG.sdiff_eq.symm.trans dG'.sdiff_eq

theorem congr (dG : HasScreenDerivAt G g t) (eq : H =ᶠ[𝓝 t] G) :
    HasScreenDerivAt H g t := by
  intro i j
  apply (dG i j).congr_of_eventuallyEq
  exact eq.mono fun _ h => congrFun (congrFun h i) j

theorem const (A : Screen) (t : ℝ) : HasScreenDerivAt (fun _ => A) 0 t :=
  fun i j => hasDerivAt_const t (A i j)

theorem add (dG : HasScreenDerivAt G g t) (dH : HasScreenDerivAt H h t) :
    HasScreenDerivAt (fun s => G s + H s) (g + h) t :=
  fun i j => (dG i j).fun_add (dH i j)

theorem sub (dG : HasScreenDerivAt G g t) (dH : HasScreenDerivAt H h t) :
    HasScreenDerivAt (fun s => G s - H s) (g - h) t :=
  fun i j => (dG i j).fun_sub (dH i j)

theorem smul {f : ℝ → ℝ} {f' : ℝ} (dG : HasScreenDerivAt G g t) (df : HasDerivAt f f' t) :
    HasScreenDerivAt (fun s => f s • G s) (f' • G t + f t • g) t :=
  fun i j => df.fun_mul (dG i j)

theorem smul_const {f : ℝ → ℝ} {f' : ℝ} (A : Screen) (df : HasDerivAt f f' t) :
    HasScreenDerivAt (fun s => f s • A) (f' • A) t :=
  fun i j => df.mul_const (A i j)

theorem mul (dG : HasScreenDerivAt G g t) (dH : HasScreenDerivAt H h t) :
    HasScreenDerivAt (fun s => G s * H s) (g * H t + G t * h) t := by
  intro i j
  have h₀ := (dG i 0).fun_mul (dH 0 j)
  have h₁ := (dG i 1).fun_mul (dH 1 j)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply]
  convert h₀.fun_add h₁ using 1
  ring

theorem trace (dG : HasScreenDerivAt G g t) :
    HasDerivAt (fun s => (G s).trace) g.trace t := by
  simp only [Matrix.trace_fin_two]
  exact (dG 0 0).fun_add (dG 1 1)

theorem det (dG : HasScreenDerivAt G g t) :
    HasDerivAt (fun s => (G s).det)
      (g 0 0 * G t 1 1 + G t 0 0 * g 1 1 - (g 0 1 * G t 1 0 + G t 0 1 * g 1 0)) t := by
  simp only [Matrix.det_fin_two]
  exact ((dG 0 0).fun_mul (dG 1 1)).fun_sub ((dG 0 1).fun_mul (dG 1 0))

theorem adjugate (dG : HasScreenDerivAt G g t) :
    HasScreenDerivAt (fun s => (G s).adjugate) g.adjugate t := by
  intro i j
  rw [Matrix.adjugate_fin_two g]
  simp_rw [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact dG 1 1
  · exact (dG 0 1).neg
  · exact (dG 1 0).neg
  · exact dG 0 0

theorem inverse_aux (dG : HasScreenDerivAt G g t) (hn : (G t).det ≠ 0) :
    ∃ Y, HasScreenDerivAt (fun s => (G s)⁻¹) Y t := by
  have hr := dG.adjugate.smul (dG.det.fun_inv hn)
  refine ⟨_, hr.congr ?_⟩
  filter_upwards with s
  rw [Matrix.inv_def, Ring.inverse_eq_inv']

/-- Implicit differentiation of G X = H. Invertibility is needed only at t. -/
theorem inv_mul (dG : HasScreenDerivAt G g t) (dH : HasScreenDerivAt H h t)
    (hn : (G t).det ≠ 0) :
    HasScreenDerivAt (fun s => (G s)⁻¹ * H s)
      ((G t)⁻¹ * (h - g * ((G t)⁻¹ * H t))) t := by
  obtain ⟨Y,dY⟩ := dG.inverse_aux hn
  have hr := dY.mul dH
  have he : (fun s => G s * ((G s)⁻¹ * H s)) =ᶠ[𝓝 t] H := by
    filter_upwards [dG.det.continuousAt.eventually_ne hn] with s hs
    exact Matrix.mul_nonsing_inv_cancel_left _ _ (IsUnit.mk0 _ hs)
  have hm := (dG.mul hr).unique (dH.congr he)
  rw [← hm, add_sub_cancel_left, Matrix.nonsing_inv_mul_cancel_left _ _ (IsUnit.mk0 _ hn)]
  exact hr

theorem inv (dG : HasScreenDerivAt G g t) (hn : (G t).det ≠ 0) :
    HasScreenDerivAt (fun s => (G s)⁻¹) (-((G t)⁻¹ * (g * (G t)⁻¹))) t := by
  simpa only [mul_one, zero_sub, mul_neg] using dG.inv_mul (const 1 t) hn

end HasScreenDerivAt
end Vacuum.Geometry
