module

public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Axial spectral coordinates for GC-027b–e

The even axisymmetric sector has one real coefficient at each degree
2i. At order m a coordinate is the coefficient multiplied by the m-th
power of √(1+λ), for λ = ℓ(ℓ+1). The offset 0 includes the mean in the
expansion and the displacement. The offset 1 starts the round curl
at degree two. The identification of the geometric fields with their
spectral coefficients is a separate input.
-/

@[expose] public section
noncomputable section
open Filter Topology Metric Set
open scoped ENNReal
namespace Vacuum.Fixed

/-- Real ℓ² coordinates, after applying the Sobolev weights. -/
abbrev Coeff := lp (fun _ : ℕ ↦ ℝ) 2

/-- Eigenvalue of −Δ on the even degree 2i. -/
def eigen (i : ℕ) : ℝ := (2 * i : ℝ) * (2 * i + 1)

/-- Weight of one angular derivative. -/
def freq (i : ℕ) : ℝ := Real.sqrt (1 + eigen i)

@[simp] theorem eigen_zero : eigen 0 = 0 := by simp [eigen]

theorem eigen_nonneg (i : ℕ) : 0 ≤ eigen i := by unfold eigen; positivity

theorem six_le_eigen_succ (i : ℕ) : 6 ≤ eigen (i + 1) := by
  unfold eigen
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

theorem freq_sq (i : ℕ) : freq i ^ 2 = 1 + eigen i :=
  Real.sq_sqrt (by linarith [eigen_nonneg i])

theorem one_add_le_freq (i : ℕ) : (i : ℝ) + 1 ≤ freq i := by
  apply Real.le_sqrt_of_sq_le
  unfold eigen
  nlinarith

theorem one_le_freq (i : ℕ) : 1 ≤ freq i :=
  Real.one_le_sqrt.mpr (by linarith [eigen_nonneg i])

theorem freq_pos (i : ℕ) : 0 < freq i := zero_lt_one.trans_le (one_le_freq i)

/-- No first harmonic, with the constant mode retained. -/
theorem eigen_gap (i : ℕ) : 4 * (1 + eigen i) ≤ 7 * |2 - eigen i| := by
  cases i with
  | zero => norm_num
  | succ j =>
    have h := six_le_eigen_succ j
    rw [abs_of_nonpos (by linarith : 2 - eigen (j+1) ≤ 0)]
    linarith

theorem shift_ne (i : ℕ) : 2 - eigen i ≠ 0 := by
  intro h
  have hg := eigen_gap i
  rw [h, abs_zero] at hg
  linarith [eigen_nonneg i]

/-- Round multiplier for Δ+2 from H^(m+2) to H^m. -/
def shift (i : ℕ) : ℝ := (2 - eigen i) / (1 + eigen i)

theorem shift_nonzero (i : ℕ) : shift i ≠ 0 :=
  div_ne_zero (shift_ne i) (by linarith [eigen_nonneg i])

theorem shift_lower (i : ℕ) : 4 / 7 ≤ |shift i| := by
  have h : 0 < 1 + eigen i := by linarith [eigen_nonneg i]
  rw [shift, abs_div, abs_of_pos h, le_div_iff₀ h]
  linarith [eigen_gap i]

theorem shift_upper (i : ℕ) : |shift i| ≤ 2 := by
  have h : 0 < 1 + eigen i := by linarith [eigen_nonneg i]
  rw [shift, abs_div, abs_of_pos h, div_le_iff₀ h, abs_le]
  constructor <;> linarith [eigen_nonneg i]

theorem shift_inv_bound (i : ℕ) : |(shift i)⁻¹| ≤ 7 / 4 := by
  rw [abs_inv, inv_le_comm₀ (abs_pos.mpr (shift_nonzero i)) (by norm_num)]
  norm_num
  linarith [shift_lower i]

theorem norm_coord (x : Coeff) (i : ℕ) : ‖x i‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by norm_num) x i

theorem cont_coord (i : ℕ) : Continuous (fun x : Coeff ↦ x i) :=
  (lp.lipschitzWith_one_eval 2 i).continuous

/-- Bounded spectral multiplier, including characteristic functions of bands. -/
def diagonal (m : ℕ → ℝ) (b : ℝ) (hb : 0 ≤ b) (hm : ∀ i, |m i| ≤ b) :
    Coeff →L[ℝ] Coeff :=
  let F (x : Coeff) (i : ℕ) := m i * x i
  have h : ∀ x : Coeff, ∀ i, ‖F x i‖ ≤ ‖(b • x : Coeff) i‖ := by
    intro x i
    change ‖m i * x i‖ ≤ ‖b * x i‖
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hb, Real.norm_eq_abs (m i)]
    exact mul_le_mul_of_nonneg_right (hm i) (norm_nonneg _)
  let L : Coeff →ₗ[ℝ] Coeff :=
    { toFun := fun x ↦ ⟨F x, (lp.memℓp (b • x)).mono' (h x)⟩
      map_add' := fun x y ↦ lp.ext (funext fun i ↦ mul_add (m i) (x i) (y i))
      map_smul' := fun a x ↦ lp.ext (funext fun i ↦ mul_left_comm (m i) a (x i)) }
  L.mkContinuous b fun x ↦ by
    calc ‖L x‖ ≤ ‖b • x‖ := lp.norm_mono (by norm_num) (h x)
      _ = b * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hb]

@[simp] theorem diagonal_apply (m : ℕ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hm : ∀ i, |m i| ≤ b) (x : Coeff) (i : ℕ) :
    diagonal m b hb hm x i = m i * x i := rfl

theorem norm_diag_le (m : ℕ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hm : ∀ i, |m i| ≤ b) (x : Coeff) :
    ‖diagonal m b hb hm x‖ ≤ b * ‖x‖ := by
  have h : ‖diagonal m b hb hm x‖ ≤ ‖b • x‖ := by
    apply lp.norm_mono (by norm_num)
    intro i
    change ‖m i * x i‖ ≤ ‖b * x i‖
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hb, Real.norm_eq_abs (m i)]
    exact mul_le_mul_of_nonneg_right (hm i) (norm_nonneg _)
  rwa [norm_smul, Real.norm_of_nonneg hb] at h

/-- Inclusion in the space with one fewer derivative. -/
def lower (j : ℕ) : Coeff →L[ℝ] Coeff :=
  diagonal (fun i ↦ (freq (i+j))⁻¹) 1 zero_le_one fun i ↦ by
    rw [abs_of_pos (inv_pos.mpr (freq_pos _))]
    exact inv_le_one_of_one_le₀ (one_le_freq _)

@[simp] theorem lower_apply (j : ℕ) (x : Coeff) (i : ℕ) :
    lower j x i = (freq (i+j))⁻¹ * x i := rfl

theorem lower_injective (j : ℕ) : Function.Injective (lower j) := by
  intro x y h
  apply lp.ext
  funext i
  exact mul_left_cancel₀ (inv_ne_zero (freq_pos (i+j)).ne')
    (congrArg (fun z : Coeff ↦ z i) h)

end Vacuum.Fixed
