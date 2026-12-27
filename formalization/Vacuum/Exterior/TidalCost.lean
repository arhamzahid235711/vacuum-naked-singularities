module

public import Vacuum.Exterior.Shape

/-!
# The shear cost in the moving metric
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Sheet
open Vacuum.Exterior.ODE

theorem trans (g : Screen) (hg : g.PosDef) : g.transpose = g :=
  (Matrix.conjTranspose_eq_transpose_of_trivial g).symm.trans hg.isHermitian.eq

theorem symmetry (G : Screen) : (sym G).transpose = sym G := by
  simp [sym,add_comm]

theorem norm_sym (G : Screen) : ‖sym G‖ ≤ ‖G‖ := by
  rw [sym,norm_smul]
  have hn := norm_add_le G G.transpose
  rw [Matrix.frobenius_norm_transpose] at hn
  norm_num
  linarith

def shear (m g : Screen) := g⁻¹ * sym (m * g)
def cost (m g : Screen) := ((shear m g) * (shear m g)).trace

theorem shear_id (m : Screen) {g : Screen} (hg : g.PosDef) :
    g * shear m g = sym (m*g) := by
  rw [shear,← mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),
    one_mul]

theorem shear_trace (m : Screen) {g : Screen} (hg : g.PosDef) :
    (shear m g).trace = m.trace := by
  have hl : (g⁻¹ * (m*g)).trace = m.trace := by
    rw [Matrix.trace_mul_comm, mul_assoc, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),mul_one]
  have hr : (g⁻¹ * (m*g).transpose).trace = m.trace := by
    rw [Matrix.transpose_mul,trans g hg,← mul_assoc,Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),one_mul,Matrix.trace_transpose]
  rw [shear,sym,Matrix.mul_smul,mul_add,Matrix.trace_smul,Matrix.trace_add,hl,hr,
    smul_eq_mul]
  ring

theorem cost_nonneg {m g : Screen} (ht : m.trace = 0) (hg : g.PosDef) :
    0 ≤ cost m g := by
  apply shear_energy_nonneg (trans g hg) hg.det_pos
  · rw [shear_id m hg,symmetry]
  · rw [shear_trace m hg,ht]

theorem shear_scale (m : Screen) {g : Screen} (hg : g.PosDef) {r : ℝ} (hr : 0 < r) :
    shear m (r • g) = shear m g := by
  have he : (r • g) * shear m g = (r • g) * shear m (r • g) := by
    rw [shear_id m (hg.smul hr),Matrix.smul_mul,shear_id m hg,Matrix.mul_smul]
    simp only [sym,Matrix.transpose_smul,smul_add,smul_comm r (1/2:ℝ)]
  have hh := congrArg ((r • g)⁻¹ * ·) he
  rwa [← mul_assoc,← mul_assoc,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (hg.smul hr).det_pos.ne'), one_mul,one_mul,eq_comm] at hh

theorem cost_scale (m : Screen) {g : Screen} (hg : g.PosDef) {r : ℝ} (hr : 0 < r) :
    cost m (r • g) = cost m g := by rw [cost,shear_scale m hg hr,cost]

theorem cost_le (m g : Screen) : cost m g ≤ (‖g⁻¹‖ * (‖m‖ * ‖g‖))^2 := by
  have he : ∀ S : Screen, (S*S).trace ≤ ‖S‖^2 := by
    intro S
    simp only [Optical.frobenius_two,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    nlinarith [sq_nonneg (S 1 0 - S 0 1)]
  apply (he (shear m g)).trans
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ((norm_sym (m*g)).trans
     (norm_mul_le _ _)) (norm_nonneg _))) 2


def tr : Screen →L[ℝ] ℝ := entry 0 0 + entry 1 1

theorem tr_apply (G : Screen) : tr G = G.trace :=
  (Matrix.trace_fin_two _).symm

def adj : Screen →L[ℝ] Screen := tr.smulRight (1 : Screen) - ContinuousLinearMap.id ℝ _

theorem adj_apply (G : Screen) : adj G = G.adjugate := by
  change tr G • (1 : Screen) - G = _
  rw [tr_apply,Matrix.trace_fin_two,Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

def average : Screen →L[ℝ] Screen :=
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ _ + transpose)

variable {Y : ℝ} (h : 0 ≤ Y) {M : ODE.Path Y Screen}

/-- The denominator is independent of the affine position. -/
def tidal (M : ODE.Path Y Screen) (g : Screen) : ODE.Path Y Screen :=
  let K := shape h M g
  let Ξ := ContinuousLinearMap.compLeftContinuous ℝ _ average (M * K)
  let J := ContinuousLinearMap.compLeftContinuous ℝ _ adj K
  (g.det)⁻¹ • (J * Ξ)

def density (M : ODE.Path Y Screen) (g : Screen) : ODE.Path Y ℝ :=
  ContinuousLinearMap.compLeftContinuous ℝ _ tr (tidal h M g * tidal h M g)

theorem tidal_val (hm : budget h M < 1) (ht : ∀ t, (M t).trace = 0) (g : Screen)
    (x : Icc (0:ℝ) Y) : tidal h M g x = shear (M x) (shape h M g x) := by
  rw [shear,Matrix.inv_def,Ring.inverse_eq_inv',shape_det h g hm ht,Matrix.smul_mul]
  change g.det⁻¹ • (adj (shape h M g x) * sym (M x * shape h M g x)) = _
  rw [adj_apply]

theorem density_val (hm : budget h M < 1) (ht : ∀ t, (M t).trace = 0) (g : Screen)
    (x : Icc (0:ℝ) Y) : density h M g x = cost (M x) (shape h M g x) := by
  change tr (tidal h M g x * tidal h M g x) = _
  rw [tr_apply,tidal_val h hm ht,cost]

def distortion (g : Screen) := (16 * ‖g⁻¹‖ * ‖g‖)^2

theorem density_bound {g : Screen} (hg : g.PosDef) (hm : budget h M ≤ 1/4)
    (ht : ∀ t, (M t).trace = 0) (x : Icc (0:ℝ) Y) :
    ‖density h M g x‖ ≤ distortion g * ‖M x‖ ^ 2 := by
  have hf := hm.trans_lt (by norm_num : (1:ℝ)/4 < 1)
  rw [density_val h hf ht, Real.norm_of_nonneg
    (cost_nonneg (ht x) (shape_pos h hg hf ht x))]
  refine (cost_le _ _).trans ?_
  have hn := mul_le_mul (shape_inverse_le h hm ht g x)
    (mul_le_mul_of_nonneg_left (shape_le h hm g x) (norm_nonneg (M x)))
      (by positivity) (by positivity)
  exact (pow_le_pow_left₀ (by positivity) hn 2).trans (by rw [distortion]; apply le_of_eq; ring)

end Sheet
end Vacuum.Exterior
