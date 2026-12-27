module

public import Vacuum.Global.TimelikeControl
public import Vacuum.Global.NullNormal

/-!
# Temporal and conformal directions of the outer negative-side frame

The coordinate order is u, x, ω₁, ω₂, and the vector order is L,N,e₁,e₂.
We use exactly the affine functions u + 1 + x and 1 − x. This calculation
does not ask for an extension of the limiting metric through x = 1.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

namespace NullScreen.Inward
variable {g : Bilinear4} {T N : R4} {s : NullScreen g T}

/-- The null frame's bilinear form in coefficient coordinates. -/
theorem gram (h : s.Inward N) (a b : R4) :
    g (s.synth N a) (s.synth N b) =
      -2 * (a 0 * b 1 + a 1 * b 0) + a 2 * b 2 + a 3 * b 3 := by
  obtain ⟨hl,hn,h₁,h₂⟩ := h.components b
  have hs : s.synth N a = a 0 • s.L + a 1 • N + a 2 • s.e₁ + a 3 • s.e₂ := rfl
  rw [hs]
  simp [hl,hn,h₁,h₂]
  ring

/-- Orthogonal spacelike velocities in a future timelike vector are
controlled by the sum of the two positive null coefficients. -/
theorem timelike_components (h : s.Inward N) {a : R4}
    (hv : FutureTimelike g T (s.synth N a)) :
    0 < a 0 ∧ 0 < a 1 ∧ |a 2| ≤ a 0 + a 1 ∧ |a 3| ≤ a 0 + a 1 := by
  obtain ⟨hl,hn,_⟩ := h.components a
  have hL := s.signature.future_pair s.orientation hv s.outgoing
  have hN := s.signature.future_pair s.orientation hv h.null
  rw [s.signature.symm,hl] at hL
  rw [s.signature.symm,hn] at hN
  have h₀ : 0 < a 0 := by linarith only [hN]
  have h₁ : 0 < a 1 := by linarith only [hL]
  have hq := hv.1
  rw [h.gram] at hq
  refine ⟨h₀,h₁,abs_le_of_sq_le_sq ?_ (add_pos h₀ h₁).le,
    abs_le_of_sq_le_sq ?_ (add_pos h₀ h₁).le⟩
  · linarith only [hq,sq_nonneg (a 0 - a 1),sq_nonneg (a 3)]
  · linarith only [hq,sq_nonneg (a 0 - a 1),sq_nonneg (a 2)]

end NullScreen.Inward

def outerTime (x : R4) : ℝ := x 0 + 1 + x 1
def outerFactor (x : R4) : ℝ := 1 - x 1

theorem outerTime_smooth (x : R4) : ContDiffAt ℝ 2 outerTime x :=
  ((contDiffAt_apply ℝ _ 0 x).add contDiffAt_const).add (contDiffAt_apply ℝ _ 1 x)

theorem outerTime_deriv (x : R4) :
    fderiv ℝ outerTime x = (ContinuousLinearMap.proj 0 : R4 →L[ℝ] ℝ) + ContinuousLinearMap.proj 1 :=
  (((hasFDerivAt_apply (𝕜 := ℝ) 0 x).add_const 1).add (hasFDerivAt_apply 1 x)).fderiv

theorem outerTime_eval (x v : R4) : fderiv ℝ outerTime x v = v 0 + v 1 := by
  rw [outerTime_deriv]; rfl

theorem outerTime_second (x : R4) : fderiv ℝ (fderiv ℝ outerTime) x = 0 := by
  rw [funext outerTime_deriv]
  exact fderiv_const_apply _

theorem outerFactor_eval (x v : R4) : fderiv ℝ outerFactor x v = -v 1 := by
  rw [show fderiv ℝ outerFactor x = -ContinuousLinearMap.proj 1 from
    ((hasFDerivAt_apply (𝕜 := ℝ) 1 x).const_sub 1).fderiv]
  rfl

/-- A frame at an outer point. The tilt margins below are consequences
of the small outgoing drift and the small screen u components. -/
structure OuterFrame (D : CoordinateData) (x : R4) where
  s : NullScreen (D.g x) (D.T x)
  N : R4
  inward : s.Inward N
  Nu : N 0 = 1
  Nx : N 1 = 0
  Lx : s.L 1 = 1
  first : s.e₁ 1 = 0
  second : s.e₂ 1 = 0
  drift : |s.L 0| ≤ 1 / 4
  tilt₁ : |s.e₁ 0| ≤ 1 / 8
  tilt₂ : |s.e₂ 0| ≤ 1 / 8

namespace OuterFrame
variable {D : CoordinateData} {x : R4} (F : OuterFrame D x)

/-- The incoming null vector, with exactly one half of its original
normalization, is the compactified gradient of Ω. -/
theorem factor_gradient (v : R4) :
    D.g x ((1 / 2 : ℝ) • F.N) v = fderiv ℝ outerFactor x v := by
  obtain ⟨a,rfl⟩ := F.inward.onto v
  rw [F.s.signature.symm,map_smul,smul_eq_mul,F.s.signature.symm _ F.N, (F.inward.components a).2.1,outerFactor_eval]
  simp only [NullScreen.synth,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,F.Lx,F.Nx,F.first,F.second]
  ring

theorem factor_trace : fderiv ℝ outerTime x ((1 / 2 : ℝ) • F.N) = 1 / 2 := by
  rw [outerTime_eval]
  simp [F.Nu,F.Nx]

theorem time_bound {a : R4} (hv : D.timelike x (F.s.synth F.N a)) :
    0 < fderiv ℝ outerTime x (F.s.synth F.N a) ∧
    a 0 + a 1 ≤ 2 * fderiv ℝ outerTime x (F.s.synth F.N a) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := F.inward.timelike_components hv
  have hL := mul_le_mul_of_nonneg_left (abs_le.mp F.drift).1 h₀.le
  have hX : -(a 2 * F.s.e₁ 0) ≤ (a 0 + a 1) * (1 / 8) := (neg_le_abs (a 2 * F.s.e₁ 0)).trans (by
    rw [abs_mul]
    exact mul_le_mul h₂ F.tilt₁ (abs_nonneg _) (add_pos h₀ h₁).le)
  have hY : -(a 3 * F.s.e₂ 0) ≤ (a 0 + a 1) * (1 / 8) := (neg_le_abs (a 3 * F.s.e₂ 0)).trans (by
    rw [abs_mul]
    exact mul_le_mul h₃ F.tilt₂ (abs_nonneg _) (add_pos h₀ h₁).le)
  rw [outerTime_eval]
  simp only [NullScreen.synth,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,F.Nu,F.Nx,F.Lx,F.first,F.second]
  constructor <;> linarith only [hL,hX,hY,h₀,h₁]

include F

theorem temporal (v : R4) (hv : D.timelike x v) : 0 < fderiv ℝ outerTime x v := by
  obtain ⟨a,rfl⟩ := F.inward.onto v
  exact (F.time_bound hv).1

theorem factor (v : R4) (hv : D.timelike x v) :
    -2 * fderiv ℝ outerTime x v ≤ fderiv ℝ outerFactor x v ∧
    fderiv ℝ outerFactor x v ≤ 0 := by
  obtain ⟨a,rfl⟩ := F.inward.onto v
  obtain ⟨h₀,h₁,_⟩ := F.inward.timelike_components hv
  rw [← F.factor_gradient,F.s.signature.symm,map_smul,smul_eq_mul,F.s.signature.symm _ F.N,
    (F.inward.components a).2.1]
  constructor <;> linarith only [(F.time_bound hv).2,h₀,h₁]

end OuterFrame
end Vacuum.Global
