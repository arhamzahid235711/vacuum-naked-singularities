module

public import Vacuum.Geometry.ShellIntegrated
public import Vacuum.Geometry.VolumeDivergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The exact physical volume density of a normalized incoming chart.
No assumption that the parallel screen is tangent to the cuts enters
the determinant. The scale-invariant angular bound controls the
reciprocal density uniformly through the shifted front.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

open Matrix

variable {M : Lorentz} {E : Tetrad} {x : Vec} {B : ℝ}

def frameRows (E : Tetrad) (x : Vec) : Vacuum.Geometry.Rows := fun i => E i x

def cross (E : Tetrad) (x : Vec) := E 2 x 2 * E 3 x 3 - E 2 x 3 * E 3 x 2

theorem normalGram_det : (Matrix.of normalGram).det = -4 := by
  rw [det_succ_row_zero,Fin.sum_univ_four]
  norm_num [normalGram,det_fin_three,Fin.succAbove]

theorem NullAt.determinant (h : NullAt M E x) :
    (Matrix.of (frameRows E x)).det ^ 2 * M.detG x = -4 := by
  let T := frameRows E x
  have he : Matrix.of T * Matrix.of (bilinearRows (M.g x)) * (Matrix.of T)ᵀ =
      Matrix.of normalGram := by
    ext i j
    rw [rows_product]
    exact h.gram i j
  have hd := congrArg Matrix.det he
  rw [det_mul,det_mul,det_transpose,normalGram_det] at hd
  rw [Lorentz.detG,Rows.det_eq]
  unfold T at hd
  linarith only [hd]

namespace Shell

theorem NormalizedAt.v_coordinates (h : NormalizedAt M E x) :
    E 1 x 1 = 1 ∧ E 2 x 1 = 0 ∧ E 3 x 1 = 0 := by
  have he (i : Slot) := (h.dual.self_of_nhds (E i x)).symm.trans (h.here.gram 0 i)
  have ha := he 1
  have hb := he 2
  have hc := he 3
  simp [normalGram] at ha hb hc
  exact ⟨by linarith,by linarith,by linarith⟩

theorem NormalizedAt.determinant (h : NormalizedAt M E x) :
    (Matrix.of (frameRows E x)).det = cross E x := by
  obtain ⟨ha,hb,hc⟩ := h.v_coordinates
  rw [det_succ_row_zero,Fin.sum_univ_four]
  simp [frameRows,h.incoming,det_fin_three,cross,ha,hb,hc]

theorem NormalizedAt.density (h : NormalizedAt M E x) :
    |cross E x| * M.volumeDensity x = 2 := by
  have hd := h.here.determinant
  rw [h.determinant] at hd
  have hh := M.volume_pos h.here.inside
  have he : (|cross E x| * M.volumeDensity x)^2 = 4 := by
    rw [mul_pow,sq_abs,Lorentz.volumeDensity,Real.sq_sqrt (neg_pos.mpr (M.detG_neg h.here.inside)).le]
    linarith only [hd]
  nlinarith only [he,mul_nonneg (abs_nonneg (cross E x)) hh.le]

theorem NormalizedAt.density_lower (h : NormalizedAt M E x) (hb : AngularBound E x B) :
    (x 1)^2 ≤ B^2 * M.volumeDensity x := by
  have h₁ := hb 2 (.inl rfl) 2 (.inl rfl)
  have h₂ := hb 3 (.inr rfl) 3 (.inr rfl)
  have h₃ := hb 2 (.inl rfl) 3 (.inr rfl)
  have h₄ := hb 3 (.inr rfl) 2 (.inl rfl)
  have hp := (abs_nonneg _).trans h₁
  have he : x 1 ^ 2 * |cross E x| ≤ 2 * B^2 := by
    rw [← abs_of_nonneg (sq_nonneg (x 1)),← abs_mul,show x 1 ^ 2 * cross E x =
      x 1 * E 2 x 2 * (x 1 * E 3 x 3) - x 1 * E 2 x 3 * (x 1 * E 3 x 2)
      by unfold cross; ring]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul (x 1 * E 2 x 3),two_mul, sq B]
    exact add_le_add (mul_le_mul h₁ h₂ (abs_nonneg _) hp) (mul_le_mul h₃ h₄ (abs_nonneg _) hp)
  have ht := mul_le_mul_of_nonneg_right he (M.volume_pos h.here.inside).le
  rw [mul_assoc,h.density] at ht
  linarith only [ht]

end Shell
end Vacuum.Geometry.Spin
