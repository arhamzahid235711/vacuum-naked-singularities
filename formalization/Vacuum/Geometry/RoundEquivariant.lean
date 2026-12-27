module

public import Vacuum.Geometry.RoundCommutator
import Mathlib.Tactic.Ring

/-!
First-order equivariance for arbitrary rotations of both the
spin-two divergence and the spin-zero gradient system.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Complex

variable {z : Point} {f : Section} {δ : ℝ}

theorem commutes (b : Direction) (m : ℝ) (hδ : δ = 1 ∨ δ = -1)
    (hf : ContDiffAt ℝ 2 f z) :
    edth δ m (lie b m f) z = lie b (m+δ) (edth δ m f) z := by
  change ↑(weight z) * (D (dir 0) (lie b m f) z + δ * I * D (dir 1) (lie b m f) z) +
    m * ((δ:ℂ) * z 0 + I * z 1) * lie b m f z =
    X b z * D (dir 0) (edth δ m f) z + Y b z * D (dir 1) (edth δ m f) z +
    ↑(m+δ) * I * phase b z * edth δ m f z
  rw [d_lie _ _ _ hf,d_lie _ _ _ hf,d_edth _ _ _ hf,d_edth _ _ _ hf,D_swap (dir 0) (dir 1) hf]
  simp only [d_X,d_Y,d_phase,d_weight,lie,edth,X,Y,rate]
  rcases hδ with rfl|rfl <;> simp [dir] <;> ring_nf <;> simp [I_sq] <;> ring

theorem lower_lie (b : Direction) (m : ℝ) (hf : ContDiffAt ℝ 2 f z) :
    lower m (lie b m f) z = lie b (m-1) (lower m f) z := by
  rw [← edth_lower,← edth_lower,sub_eq_add_neg]
  exact commutes b m (.inr rfl) hf

theorem raise_lie (b : Direction) (hf : ContDiffAt ℝ 2 f z) :
    raiseScalar (lie b 0 f) z = lie b 1 (raiseScalar f) z := by
  simpa [edth_raise] using commutes b 0 (.inl rfl) hf

end Vacuum.Geometry.Spin.Spherical.Round
