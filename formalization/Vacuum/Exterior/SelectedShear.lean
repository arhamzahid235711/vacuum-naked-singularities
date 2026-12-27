module

public import Vacuum.Exterior.GlobalInverse

/-!
The selected shear, its cost at fixed damping and its terminal trace
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Change
open Vacuum.Exterior.Angular Front Forward

open Rotation Travel
namespace Atlas

variable {n : ℕ} {κ s β ε z : ℝ} {J : ℝ → Axial.Jet} {A B : Front}

variable (a : Atlas n κ s β ε z J A B) (S : A.Push κ) (T : B.Push κ)
include a

omit a in
def selected (S : A.Push κ) : Front := {A with h := S.inverse A.shearSource}

/-- The mixed tensor may be expensive at fixed twist. This estimate is not
used to select the length of the characteristic sheet. -/
theorem fixed_cost {P F : ℝ} (hp : ∀ y, price (A.g y) ≤ P)
    (hf : ∀ y, ‖(A.g y)⁻¹ * A.shearSource y‖ ≤ F) (x : Label) :
    ‖(A.g x)⁻¹ * (selected S).h x‖ ≤ P * F / (ε^2/5) := by
  have hd : 0 < ε^2/5 := by have := a.twist; positivity
  let L := ContinuousLinearMap.mul ℝ Screen (A.g x)⁻¹
  have hi := (a.inverse_at S x).1
  change ‖L (S.inverse A.shearSource x)‖ ≤ _
  rw [Travel.inverse,map_neg,norm_neg,← L.integral_comp_comm hi]
  have h := A.source_algebra a.first.regular.positive a.first.regular.metric
  have h₀ := (price_nonneg _).trans (hp x)
  have hB := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) 0).const_mul (P * F)
  refine (norm_integral_le_of_norm_le hB ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have he := transport_bound S a.first.regular (fun y => (h y).1) (fun y => (h y).2)
      a.damping (le_of_lt ht) x
    exact he.trans ((mul_le_mul (mul_le_mul_of_nonneg_right (hp _) (Real.exp_pos _).le)
      (hf _) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hd),mul_zero,Real.exp_zero]
  ring

theorem terminal_finite {u v : ℝ} (hv : v ∈ Ioc 0 u) :
    terminal (A := selected S) S u v = S.finite A.shearSource (elapsed u v) := by
  funext x
  change S.inverse A.shearSource x - S.apply (S.inverse A.shearSource) _ x = _
  rw [S.inverse_step (a.first.db.of_le (by simp)) ((A.regular_operator a.first.ds).of_le
    (by simp)) (K := univ) (fun y _ => (a.inverse_at S y).1) (fun _ _ => mapsTo_univ _ _)
    (nonnegative_time hv) (mem_univ x),Travel.finite]
  abel

theorem terminal_match {u v : ℝ} (hv : v ∈ Ioc 0 u) :
    pulls (terminal (A := selected S) S u v) (terminal (A := selected T) T u v) := by
  intro x hx
  have h := a.inverse_pulls S T
  have he := a.agree.evolve a.first a.second a.profile S T h (nonnegative_time hv) x hx
  change S.inverse A.shearSource x - S.apply (S.inverse A.shearSource) (elapsed u v) x =
    matrix x (T.inverse B.shearSource (inversion x) -
      T.apply (T.inverse B.shearSource) (elapsed u v) (inversion x))
  rw [map_sub,h x hx,he]

theorem terminal_rate {K : Set Label} (hK : IsCompact K) :
    ∃ C ≥ (0:ℝ), ∀ u v, v ∈ Ioc 0 u → size n
      (terminal (A := selected S) S u v - (selected S).h) K (C * (v/u)^(ε^2/8)) := by
  obtain ⟨T⟩ := a.flip.exists_flow
  obtain ⟨C,hC,h⟩ := a.decay_fixed S hK (a.inverse_smooth S) (a.flip.inverse_smooth T)
    (a.inverse_pulls S T)
  refine ⟨C,hC,fun u v hv j hj x hx => ?_⟩
  have he : terminal (A := selected S) S u v - (selected S).h =
      -(S.apply (S.inverse A.shearSource) (elapsed u v)) := by
    ext1 y
    simp [terminal,shearTime,selected]
    rfl
  have hu := hv.1.trans_le hv.2
  rw [he,iteratedFDeriv_neg_apply,norm_neg,Real.rpow_def_of_pos (div_pos hv.1 hu),
    Real.log_div hv.1.ne' hu.ne',
    show (Real.log v - Real.log u) * (ε^2/8) = -(ε^2/8) * elapsed u v by unfold elapsed; ring]
  exact h _ (nonnegative_time hv) j hj x hx

end Atlas
end Change
end Vacuum.Exterior
