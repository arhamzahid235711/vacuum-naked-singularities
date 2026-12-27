module

public import Vacuum.Global.FrameDerivative

/-!
# Outer negative-side verification of all pointwise timelike estimates

A quantitative Hessian estimate follows from a first derivative frame germ
by metric compatibility. We make no assumption on Γ beyond being the
Levi-Civita symbol at the point.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

theorem CoordinateData.LeviAt.koszul_diagonal {D : CoordinateData} {x : R4}
    (h : D.LeviAt x) (v z : R4) :
    D.g x (D.Γ x v v) z = fderiv ℝ D.g x v v z - fderiv ℝ D.g x z v v / 2 := by
  rw [h.compat,h.compat,h.symm z v,h.signature.symm (D.Γ x v z)]
  ring

namespace OuterFrame
variable {D : CoordinateData} {x : R4} (F : OuterFrame D x)

def q : R4 := ![-1 / 2, -(1 + F.s.L 0) / 2, F.s.e₁ 0, F.s.e₂ 0]

theorem q_bound : ‖F.q‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i <;> simp [q] <;>
    constructor <;> linarith only [abs_le.mp F.drift,abs_le.mp F.tilt₁,abs_le.mp F.tilt₂]

theorem time_gradient (v : R4) :
    D.g x v (F.s.synth F.N F.q) = fderiv ℝ outerTime x v := by
  obtain ⟨a,rfl⟩ := F.inward.onto v
  rw [F.inward.gram,outerTime_eval]
  simp [q,NullScreen.synth,F.Nu,F.Nx,F.Lx,F.first,F.second]
  ring

theorem coeff_bound (a : R4) (hv : D.timelike x (F.s.synth F.N a)) :
    ‖a‖ ≤ 2 * fderiv ℝ outerTime x (F.s.synth F.N a) := by
  refine le_trans ?_ (F.time_bound hv).2
  obtain ⟨h₀,h₁,h₂,h₃⟩ := F.inward.timelike_components hv
  rw [pi_norm_le_iff_of_nonneg (add_pos h₀ h₁).le]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |a 0| ≤ _
    rw [abs_of_pos h₀]
    exact le_add_of_nonneg_right h₁.le
  · change |a 1| ≤ _
    rw [abs_of_pos h₁]
    exact le_add_of_nonneg_left h₀.le
  · exact h₂
  · exact h₃

namespace Germ
variable {F} {C : ℝ} (G : F.Germ C)
include G

theorem hessian_bound (h : D.LeviAt x) (v : R4) (hv : D.timelike x v) :
    hessian D outerTime x v ≤ 72 * C ^ 3 * (fderiv ℝ outerTime x v) ^ 2 := by
  obtain ⟨a,rfl⟩ := F.inward.onto v
  have h₁ := G.metric_derivative h a a F.q
  have h₂ := G.metric_derivative h F.q a a
  have hp := G.positive
  have hma : ‖a‖ ^ 2 ≤ (2 * fderiv ℝ outerTime x (F.s.synth F.N a)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (F.coeff_bound a hv) _
  have hmb := mul_le_mul_of_nonneg_left hma (pow_nonneg hp 3)
  have hmq := mul_le_mul_of_nonneg_left F.q_bound
    (show 0 ≤ C ^ 3 * ‖a‖ ^ 2 by positivity)
  rw [hessian,outerTime_second,← F.time_gradient,h.koszul_diagonal]
  change (0 : ℝ) - _ ≤ _
  linarith only [abs_le.mp h₁,abs_le.mp h₂,hmb,hmq]

/-- The raw frame hypotheses imply all the geometric hypotheses of
the timelike obstruction, uniformly in the margin from x = 1. -/
theorem control (h : D.LeviAt x) (hu : x 0 ≤ 0) (hx : x 1 ≤ 1) :
    TimelikeControlAt D outerTime outerFactor x (max 2 (72 * C ^ 3)) 2 := by
  refine ⟨outerTime_smooth x,by unfold outerTime; linarith only [hu,hx],
    F.temporal,?_,?_,(1 / 2 : ℝ) • F.N,F.factor_gradient,?_⟩
  · intro v hv
    obtain ⟨hlo,hhi⟩ := F.factor _ hv
    exact ⟨(mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _))
      (F.temporal _ hv).le).trans hlo,hhi⟩
  · intro v hv
    exact (G.hessian_bound h _ hv).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  rw [F.factor_trace]
  exact le_trans (by norm_num : |(1 / 2 : ℝ)| ≤ 2) (le_max_left _ _)

end Germ
end OuterFrame
end Vacuum.Global
