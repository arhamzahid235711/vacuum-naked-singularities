module

public import Vacuum.Geometry.RoundTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Evolution of the deviations from the tilted comparison, in the
affine u coordinate. The linear restoring coefficient of the trace
is exactly 2/R. In the boost equation the shear multiplies only the
physical boost. Here the slope and offset are extended constantly
along N, as in the prescribed comparison.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Complex Filter
open scoped Topology ComplexConjugate

structure Steady (f : Vec → ℝ) (z : Slopes) (x : Vec) : Prop where
  regular : ContDiffAt ℝ 2 f x
  positive : 0 < shifted f x
  fixed : D (axis 0) f =ᶠ[𝓝 x] fun _ => 0
  slopes : ∀ i, DifferentiableAt ℝ (z i) x
  slope_fixed : ∀ i, D (axis 0) (z i) x = 0

def deltaBoost (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes) :=
  boostPair M E - tiltBoost f z

variable {M : Lorentz} {E : Tetrad} {f : Vec → ℝ} {z : Slopes} {x : Vec}

theorem Steady.diff (h : Steady f z x) : DifferentiableAt ℝ f x :=
  h.regular.differentiableAt (by simp)

theorem Steady.N_shifted (h : Steady f z x) : D (axis 0) (shifted f) x = -1 := by
  unfold shifted
  rw [D_sub _ (radius_diff x) h.diff,D_radius,h.fixed.self_of_nhds]
  simp

theorem Steady.N_trace (h : Steady f z x) :
    D (axis 0) (tiltTrace f) x = -(tiltTrace f x)^2 := by
  have he := d_tiltTrace h.diff h.positive (axis 0)
  rw [h.N_shifted,ofReal_neg,ofReal_one,neg_mul_neg,mul_one] at he
  have hp := ofReal_ne_zero.mpr h.positive.ne'
  apply mul_right_cancel₀ hp
  rw [he,tiltTrace]
  push_cast
  field_simp

def slope (z : Slopes) (x : Vec) : ℂ := ⟨z 2 x,z 3 x⟩

theorem tiltBoost_eq (z : Slopes) (f : Vec → ℝ) :
    tiltBoost f z = fun x => -slope z x * tiltTrace f x := by
  funext x
  have he : slope z x = ↑(z 2 x) + I * ↑(z 3 x) := by
    apply Complex.ext <;> simp [slope]
  rw [he,tiltBoost,tiltTrace]
  push_cast
  ring

theorem Steady.boost_diff (h : Steady f z x) :
    DifferentiableAt ℝ (tiltBoost f z) x := by
  rw [tiltBoost_eq]
  have he : DifferentiableAt ℝ (slope z) x := mk_diff (h.slopes _) (h.slopes _)
  exact he.neg.fun_mul (tiltTrace_diff h.diff h.positive)

theorem Steady.N_boost (h : Steady f z x) :
    D (axis 0) (tiltBoost f z) x = -tiltTrace f x * tiltBoost f z x := by
  have he : DifferentiableAt ℝ (slope z) x := mk_diff (h.slopes _) (h.slopes _)
  have hd : D (axis 0) (fun y => -slope z y) x = 0 := by
    have hh : D (axis 0) (slope z) x = 0 := by
      unfold slope
      rw [D_mk (h.slopes _) (h.slopes _),h.slope_fixed,h.slope_fixed]
      rfl
    rw [D,fderiv_fun_neg]
    exact neg_eq_zero.mpr hh
  have hh : DifferentiableAt ℝ (fun y => -slope z y) x := he.neg
  rw [tiltBoost_eq,D_product hh (tiltTrace_diff h.diff h.positive),hd,h.N_trace]
  ring

theorem N_delta_trace (ho : OpticalAt M E x) (hv : M.IsVacuum)
    (ha : E 0 x = axis 0) (h : Steady f z x) :
    D (axis 0) (deltaTrace M E f) x =
      -2 * tiltTrace f x * deltaTrace M E f x -
        (deltaTrace M E f x)^2 - Bm M E x * conj (Bm M E x) := by
  have hd : deltaTrace M E f =ᶠ[𝓝 x] fun y => shapeScalar M E 0 y - tiltTrace f y :=
    ho.optical_near.mono fun _ hy => congrArg (· - _) hy.scalarN_eq.symm
  have hh := N_incoming ho hv
  rw [ha] at hh
  rw [D_congr hd,D_sub _ (ho.scalar_diff _) (tiltTrace_diff h.diff h.positive),
    hh,h.N_trace,hd.self_of_nhds]
  ring

theorem N_delta_boost (ho : OpticalAt M E x) (hv : M.IsVacuum)
    (ha : E 0 x = axis 0) (h : Steady f z x) :
    D (axis 0) (deltaBoost M E f z) x =
      W M E x 1 - shapeScalar M E 0 x * deltaBoost M E f z x -
        deltaTrace M E f x * tiltBoost f z x - Bm M E x * conj (boostPair M E x) := by
  have hh := N_boost ho hv
  rw [ha] at hh
  have hb (i : Slot) : DifferentiableAt ℝ (boost M E i) x := div_diff (ho.rot_diff i 0 1).neg 2
  have he : DifferentiableAt ℝ (boostPair M E) x := mk_diff (hb _) (hb _)
  change D (axis 0) (fun y => boostPair M E y - tiltBoost f z y) x = _
  rw [D_sub _ he h.boost_diff,hh,h.N_boost,deltaBoost,deltaTrace,Pi.sub_apply,
    Pi.sub_apply,ho.scalarN_eq,incomingTrace]
  ring

end Vacuum.Geometry.Spin.Spherical.Round
