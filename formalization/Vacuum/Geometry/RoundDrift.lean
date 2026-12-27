module

public import Vacuum.Geometry.RoundDelta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The horizontal screen drift and transverse shift satisfy one
complex transport equation for each coordinate. Its difference
from the tilted flat solution contains the *difference* boost,
not the full boost, multiplying the transverse unit vector.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Complex Filter
open scoped Topology ComplexConjugate

def screenCoord (E : Tetrad) (j : Slot) (x : Vec) : ℂ := ⟨E 2 x j,E 3 x j⟩

def deltaCoord (E : Tetrad) (f : Vec → ℝ) (z : Slopes) (j : Slot) :=
  screenCoord E j - screenCoord (tiltScreen f z) j

variable {M : Lorentz} {E : Tetrad} {f : Vec → ℝ} {z : Slopes} {x : Vec}

theorem screen_diff (ho : OpticalAt M E x) (j : Slot) :
    DifferentiableAt ℝ (screenCoord E j) x :=
  mk_diff (differentiableAt_pi.mp (ho.diff 2) j) (differentiableAt_pi.mp (ho.diff 3) j)

theorem N_screen (ho : OpticalAt M E x) (ha : E 0 =ᶠ[𝓝 x] fun _ => axis 0) (j : Slot) :
    D (axis 0) (screenCoord E j) x =
      -boostPair M E x * ↑(axis 0 j) - shapeScalar M E 0 x * screenCoord E j x -
      Bm M E x * conj (screenCoord E j x) := by
  have hh : ∀ᶠ y in 𝓝 x, E 0 y = E 0 x := by rwa [ha.self_of_nhds]
  unfold screenCoord
  rw [D_mk (differentiableAt_pi.mp (ho.diff 2) j) (differentiableAt_pi.mp (ho.diff 3) j),
    D_component _ _ (ho.diff 2),D_component _ _ (ho.diff 3),← (show E 0 x = axis 0 from ha.self_of_nhds),
    ho.coordinates _ hh,ho.coordinates _ hh,ha.self_of_nhds]
  apply Complex.ext <;> simp [shapeScalar,Bm,boostPair,ho.rot_symm 3 2,mul_re,mul_im] <;> ring

theorem Steady.speed_diff (h : Steady f z x) : DifferentiableAt ℝ (tiltSpeed f) x := by
  unfold tiltSpeed
  simp only [div_eq_mul_inv]
  exact (factor_diff _).fun_mul ((shifted_diff h.diff).fun_inv h.positive.ne')

theorem Steady.N_speed (h : Steady f z x) :
    D (axis 0) (tiltSpeed f) x = tiltSpeed f x / shifted f x := by
  have he : (fun y => shifted f y * tiltSpeed f y) =ᶠ[𝓝 x] factor := by
    filter_upwards [(shifted_diff h.diff).continuousAt.eventually
      (lt_mem_nhds h.positive)] with y hy
    exact mul_div_cancel₀ _ (show 0 < shifted f y from hy).ne'
  have hu := D_congr he (axis 0)
  rw [D_product (shifted_diff h.diff) h.speed_diff,h.N_shifted,D_factor] at hu
  simp at hu
  rw [eq_div_iff h.positive.ne']
  linear_combination hu

theorem Steady.drift_diff (h : Steady f z x) (i : Slot) :
    DifferentiableAt ℝ (tiltDrift f z i) x :=
  (h.slopes i).fun_sub (h.speed_diff.fun_mul (D_diff (axis i) h.regular))

theorem Steady.N_drift (h : Steady f z x) (i : Slot) :
    D (axis 0) (tiltDrift f z i) x =
      -z i x / shifted f x + tiltDrift f z i x / shifted f x := by
  have hu : D (axis 0) (D (axis i) f) x = 0 := by
    rw [D_swap _ _ h.regular,D_congr h.fixed,D_const]
  unfold tiltDrift
  rw [D_sub _ (h.slopes _) (h.speed_diff.fun_mul (D_diff _ h.regular)),
    D_product h.speed_diff (D_diff _ h.regular),hu,h.N_speed,h.slope_fixed]
  ring

theorem Steady.coord_diff (h : Steady f z x) (i j : Slot) :
    DifferentiableAt ℝ (fun y => tiltScreen f z i y j) x :=
  (h.speed_diff.fun_mul (differentiableAt_const (axis i j))).fun_add
    ((h.drift_diff i).fun_mul (differentiableAt_const (axis 0 j)))

theorem Steady.N_coord (h : Steady f z x) (i j : Slot) :
    D (axis 0) (fun y => tiltScreen f z i y j) x =
      -z i x / shifted f x * axis 0 j + tiltScreen f z i x j / shifted f x := by
  simp only [tiltScreen,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [D_add _ (h.speed_diff.fun_mul (differentiableAt_const _))
      ((h.drift_diff i).fun_mul (differentiableAt_const _)),
    D_product h.speed_diff (differentiableAt_const _),
    D_product (h.drift_diff i) (differentiableAt_const _),D_const,D_const,h.N_drift,h.N_speed]
  ring

theorem Steady.N_screen (h : Steady f z x) (j : Slot) :
    D (axis 0) (screenCoord (tiltScreen f z) j) x =
      -tiltBoost f z x * ↑(axis 0 j) - tiltTrace f x * screenCoord (tiltScreen f z) j x := by
  unfold screenCoord
  rw [D_mk (h.coord_diff _ _) (h.coord_diff _ _),h.N_coord,h.N_coord]
  have hp := h.positive.ne'
  apply Complex.ext <;> simp [tiltBoost,tiltTrace,mul_re,mul_im,div_eq_mul_inv] <;>
    split <;> field_simp

theorem N_delta_coord (ho : OpticalAt M E x) (ha : E 0 =ᶠ[𝓝 x] fun _ => axis 0)
    (h : Steady f z x) (j : Slot) :
    D (axis 0) (deltaCoord E f z j) x =
      -deltaBoost M E f z x * ↑(axis 0 j) - shapeScalar M E 0 x * deltaCoord E f z j x -
      deltaTrace M E f x * screenCoord (tiltScreen f z) j x -
      Bm M E x * conj (screenCoord E j x) := by
  have he : DifferentiableAt ℝ (screenCoord (tiltScreen f z) j) x :=
    mk_diff (h.coord_diff _ _) (h.coord_diff _ _)
  change D (axis 0) (fun y => screenCoord E j y - screenCoord (tiltScreen f z) j y) x = _
  rw [D_sub _ (screen_diff ho j) he,N_screen ho ha,h.N_screen,deltaBoost,deltaTrace,deltaCoord,
    Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,ho.scalarN_eq,incomingTrace]
  ring

end Vacuum.Geometry.Spin.Spherical.Round
