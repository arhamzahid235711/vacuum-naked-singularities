module

public import Vacuum.Geometry.CollarTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The D₁ f contribution to the transformed frame is independent
of the metric perturbation, by normalization of the affine clock.
It cancels before charging any derivative in the frame error. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Round Complex
open scoped Topology ComplexConjugate

variable {f : Vec → ℝ} {z : Slopes} {x : Vec} {i : Slot} {n : ℕ}

def lowerCoord (Y : Tetrad) (f : Vec → ℝ) (z : Slopes) (i j : Slot) (x : Vec) : ℝ :=
  liftedFrame Y f z i x j -
    (axis 1 i * D (axis 1) f x + liftedFrame Y f z i x 2 * D (axis 2) f x +
      liftedFrame Y f z i x 3 * D (axis 3) f x) * axis 0 j

@[simp] theorem shifted_speed (f : Vec → ℝ) (x : Vec) :
    speed (shiftMap f x) = tiltSpeed f x := by simp [speed,factor,tiltSpeed]

theorem screen_model (hi : Horizontal i) (f : Vec → ℝ) (z : Slopes) (j : Slot) (x : Vec) :
    lowerCoord field f z i j x = tiltScreen f z i x j := by
  rw [lowerCoord,lift_screen hi]
  fin_cases j <;> rcases hi with rfl|rfl <;>
    simp [tiltScreen,tiltDrift,field]

theorem shift_model (f : Vec → ℝ) (z : Slopes) (j : Slot) (x : Vec) :
    (↑(lowerCoord field f z 1 j x) : ℂ) = tiltLongCoord f z j x := by
  fin_cases j <;> apply Complex.ext <;>
    simp [lowerCoord,tiltLongCoord,realTwice,Round.slope,screenCoord,
      tiltScreen,tiltDrift,field] <;> ring

theorem expanded (a : Vec) (f : Vec → ℝ) (x : Vec) :
    D a f x = ∑ i, a i * D (axis i) f x := by
  unfold D
  conv_lhs => rw [← vec_expand a]
  simp only [map_sum,map_smul,smul_eq_mul]

namespace CollarPoint

theorem raw_time (p : CollarPoint n) :
    ∀ᶠ y in 𝓝 p.x, ∀ i, p.Y i (shiftMap p.f y) 1 = axis 1 i := by
  have hd := p.overlap.iso.smooth.continuousAt.eventually (p.near.dual _ p.raw)
  filter_upwards [p.gauge,hd] with x hx hy
  intro i
  have he := (hy (p.Y i (shiftMap p.f x))).symm.trans (hx.raw.here.gram 0 i)
  fin_cases i <;> simp [normalGram] at he ⊢ <;> linarith

theorem frame_law (p : CollarPoint n) (i j : Slot) :
    (fun y => p.E i y j) =ᶠ[𝓝 p.x] lowerCoord p.Y p.f p.z i j := by
  filter_upwards [p.gauge,p.raw_time] with x hx ht
  have hv : liftedFrame p.Y p.f p.z i x 1 = axis 1 i := by
    fin_cases i <;> simp [liftedFrame,Fin.sum_univ_four,ht,mix]
  have he := hx.frame.self_of_nhds i
  rw [D_shift (hx.steady.regular.differentiableAt (by simp))] at he
  have h₁ := congrFun he 1
  have h₂ := congrFun he 2
  have h₃ := congrFun he 3
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hv] at h₁ h₂ h₃
  norm_num at h₁ h₂ h₃
  have hh := congrFun he j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh
  rw [expanded _ p.f,Fin.sum_univ_four,hx.steady.fixed.self_of_nhds,h₁,h₂,h₃,
    mul_zero,zero_add] at hh
  apply (eq_sub_iff_add_eq).mpr
  rwa [axis_apply 1 i]

end CollarPoint
end Vacuum.Geometry.Spin.Spherical.Launch
