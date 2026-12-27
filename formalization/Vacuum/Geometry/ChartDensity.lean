module

public import Vacuum.Geometry.ChartIsometry
public import Vacuum.Geometry.VolumeDivergence
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.Ring

/-!
Change of the coordinate Lorentzian volume density, including
orientation-reversing charts. The derivative determinant is derived
from the actual pointwise metric identity.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Lorentz.IsometryAt

open Matrix

variable {M N : Lorentz} {Φ : Vec → Vec} {x : Vec} (h : M.IsometryAt N Φ x)
include h

theorem det_change : M.detG x = (fderiv ℝ Φ x).det ^ 2 * N.detG (Φ x) := by
  let T : Rows := fun i => D (axis i) Φ x
  have hm : Matrix.of T * Matrix.of (bilinearRows (N.g (Φ x))) * (Matrix.of T)ᵀ =
      Matrix.of (bilinearRows (M.g x)) := by
    ext i j
    rw [rows_product]
    exact h.pairing _ _
  have hd := congrArg Matrix.det hm
  rw [det_mul,det_mul,det_transpose] at hd
  have he : (Matrix.of T)ᵀ = LinearMap.toMatrix' (fderiv ℝ Φ x).toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    rfl
  rw [detG,detG,Rows.det_eq,Rows.det_eq,ContinuousLinearMap.det,← LinearMap.det_toMatrix',
    ← he,det_transpose,← hd]
  ring

theorem volume_change :
    M.volumeDensity x = |(fderiv ℝ Φ x).det| * N.volumeDensity (Φ x) := by
  rw [volumeDensity,volumeDensity,h.det_change,← mul_neg,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs]

end Vacuum.Geometry.Lorentz.IsometryAt
