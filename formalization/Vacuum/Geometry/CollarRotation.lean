module

public import Vacuum.Geometry.CollarFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact horizontal affine-gauge transformation of the connection.
The derivative of the rotation cancels in every coefficient needed
as an incoming initial value. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell
open scoped Topology

variable {M N : Lorentz} {E Y : Tetrad} {f : Vec → ℝ} {z : Slopes}
  {x : Vec} {n : ℕ}

@[simp] theorem lift_in (Y : Tetrad) (f : Vec → ℝ) (z : Slopes) :
    liftedFrame Y f z 0 = Y 0 ∘ shiftMap f := by
  funext x
  simp [liftedFrame,mix]

@[simp] theorem lift_out (Y : Tetrad) (f : Vec → ℝ) (z : Slopes) (x : Vec) :
    liftedFrame Y f z 1 x = (z 2 x*z 2 x + z 3 x*z 3 x) • Y 0 (shiftMap f x) +
      Y 1 (shiftMap f x) + (2*z 2 x) • Y 2 (shiftMap f x) + (2*z 3 x) • Y 3 (shiftMap f x) := by
  simp [liftedFrame,Fin.sum_univ_four,mix]

theorem lift_screen {j : Slot} (hj : Horizontal j) (Y : Tetrad) (f : Vec → ℝ) (z : Slopes) :
    liftedFrame Y f z j = fun x => Y j (shiftMap f x) + z j x • Y 0 (shiftMap f x) := by
  funext x
  rcases hj with rfl|rfl <;> simp [liftedFrame,Fin.sum_univ_four,mix,add_comm]

structure GaugeAt (M N : Lorentz) (E Y : Tetrad) (f : Vec → ℝ) (z : Slopes) (x : Vec) : Prop
    extends TiltedAt M N E Y f z x where
  screen : FrameAt M E x
  raw : OpticalAt N Y (shiftMap f x)
  steady : Steady f z x

theorem CollarPoint.gauge (p : CollarPoint n) :
    ∀ᶠ x in 𝓝 p.x, GaugeAt p.M p.N p.E p.Y p.f p.z x := by
  have hr := p.overlap.iso.smooth.continuousAt.eventually
    (p.near.regular _ p.raw).optical_near
  filter_upwards [p.overlap.iso.germ,eventually_eventually_nhds.mpr p.overlap.frame,
    p.optical.optical_near,hr,p.tilt.steady] with y hy he hm hn hz
  exact ⟨⟨hy,he⟩,hm.toFrameAt,hn,hz⟩

def along (N : Lorentz) (Y : Tetrad) (f : Vec → ℝ) (z : Slopes)
    (i j k : Slot) (x : Vec) : ℝ :=
  ∑ a, mix z i a x * rot N Y a j k (shiftMap f x)

theorem along_eq (N : Lorentz) (Y : Tetrad) (f : Vec → ℝ) (z : Slopes)
    (i j k : Slot) (x : Vec) :
    along N Y f z i j k x =
      connection N Y (shiftMap f x) (liftedFrame Y f z i x) j k := by
  simp only [along,liftedFrame,rot,connection,Lorentz.cov,D_id,id_eq]
  simp [Fin.sum_univ_four,D,mul_add]
  abel

namespace GaugeAt

variable (h : GaugeAt M N E Y f z x)
include h

theorem moved (i j k : Slot) :
    rot M E i j k x = N.g (shiftMap f x)
      (N.cov (shiftMap f) (E i x) (liftedFrame Y f z j) x) (liftedFrame Y f z k x) := by
  have he : Lorentz.push (shiftMap f) (E j) =ᶠ[𝓝 x] liftedFrame Y f z j :=
    h.frame.mono fun _ hy => hy j
  rw [← N.cov_congr _ he,h.iso.covariant _ (h.screen.diff j),← h.frame.self_of_nhds k,
    h.iso.pairing]
  rfl

theorem cov (i j : Slot) :
    N.cov (shiftMap f) (E i x) (Y j ∘ shiftMap f) x =
      N.cov id (liftedFrame Y f z i x) (Y j) (shiftMap f x) := by
  simp only [Lorentz.cov,D_comp _ (h.raw.diff j) (h.iso.smooth.differentiableAt (by simp)),
    Function.comp_apply,h.frame.self_of_nhds,D_id,id_eq]

theorem cov_screen (i : Slot) :
    N.cov (shiftMap f) (E i x) (liftedFrame Y f z 2) x =
      N.cov id (liftedFrame Y f z i x) (Y 2) (shiftMap f x) +
      z 2 x • N.cov id (liftedFrame Y f z i x) (Y 0) (shiftMap f x) +
      D (E i x) (z 2) x • Y 0 (shiftMap f x) := by
  rw [← h.cov,← h.cov,lift_screen (.inl rfl)]
  have hd (j : Slot) : DifferentiableAt ℝ (fun y => Y j (shiftMap f y)) x := (h.raw.diff j).comp x (h.iso.smooth.differentiableAt (by simp))
  simp only [Lorentz.cov,D_add _ (hd 2) ((h.steady.slopes 2).fun_smul (hd 0)),
    D_smul _ (h.steady.slopes 2) (hd 0),map_add,map_smul,smul_add,Function.comp_def]
  abel

end GaugeAt
end Vacuum.Geometry.Spin.Spherical.Launch
