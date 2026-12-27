module

public import Vacuum.Geometry.TiltRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The tilt, angular frame, and boost in (G8) expressed as products
of the reciprocal, the slope and a single extra angular derivative
of the shift. The only angular derivatives of the comparison trace
needed in (G10) are recovered from this same data.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Set Filter
open scoped Topology ContDiff

variable {f : Vec → ℝ} {x : Vec} {i : Slot}

theorem du_real (hf : DifferentiableAt ℝ f x) (hi : Horizontal i) :
    du i (liftReal f) x = ↑(D (axis i) f x) := by
  have he : conormal i x = axis i := by
    rcases hi with rfl|rfl <;> simp [conormal]
  rw [du,he]
  exact DFunLike.congr_fun (ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv _

theorem tilt_directional (hf : DifferentiableAt ℝ f x) (hp : 0 < shifted f x)
    (hi : Horizontal i) :
    du i (tiltTrace f) x =
      -(tiltTrace f x * (tiltTrace f x * du i (liftReal f) x)) := by
  have he : conormal i x = axis i := by
    rcases hi with rfl|rfl <;> simp [conormal]
  have hd : D (axis i) (shifted f) x = -D (axis i) f x := by
    unfold shifted
    rw [D_sub _ (radius_diff x) hf,D_radius]
    rcases hi with rfl|rfl <;> simp
  have hs := d_tiltTrace hf hp (axis i)
  rw [hd,ofReal_neg,neg_mul_neg] at hs
  rw [du_real hf hi,du,he]
  apply mul_right_cancel₀ (ofReal_ne_zero.mpr hp.ne')
  rw [hs]
  unfold tiltTrace
  push_cast
  field_simp [ofReal_ne_zero.mpr hp.ne']

theorem tilt_grad_eq (hf : DifferentiableAt ℝ f x) (hp : 0 < shifted f x) :
    tiltGrad f x = -(tiltTrace f x * (tiltTrace f x * slopeGrad f x)) := by
  rw [tiltGrad,tilt_directional hf hp (.inl rfl),tilt_directional hf hp (.inr rfl),slopeGrad]
  ring

theorem tilt_c_eq (hf : DifferentiableAt ℝ f x) (z : Slopes) :
    tiltC f z x = slope z x + rawA x * (tiltTrace f x * slopeGrad f x) := by
  have hc : tiltC f z x = ↑(tiltDrift f z 2 x) + I * ↑(tiltDrift f z 3 x) := by
    apply Complex.ext <;> simp [tiltC,screenCoord,tiltScreen]
  have hz : slope z x = ↑(z 2 x) + I * ↑(z 3 x) := by
    apply Complex.ext <;> simp [slope]
  rw [hc,hz,slopeGrad,du_real hf (.inl rfl),du_real hf (.inr rfl)]
  simp [tiltDrift,tiltSpeed,tiltTrace,rawA]
  ring

theorem rawA_coeff : Calc.coeff rawA :=
  fun x _ => (raw_coeff 0 0 x ∞).1

namespace TiltSample

variable {K : Set Vec}

theorem boost (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    Fit (fun s : TiltSample n K => tiltBoost s.f s.z) := by
  apply ((trace_times (slope_fit n K) hc hk).scale (-1)).eq
  intro s y
  rw [tiltBoost_eq]
  ring

theorem c_fit (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    Fit (fun s : TiltSample n K => tiltC s.f s.z) := by
  have h := (trace_times (gradient_fit n K) hc hk).smooth rawA_coeff hc hk mem
  apply ((slope_fit n K).add h).congr
  intro s
  filter_upwards [s.regular.eventually (Inputs.finite _)] with y hy
  exact (tilt_c_eq (hy.differentiableAt (by simp)) _).symm

theorem grad_fit (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    Fit (fun s : TiltSample n K => tiltGrad s.f) := by
  have h := trace_times (trace_times (gradient_fit n K) hc hk) hc hk
  apply (h.scale (-1)).congr
  intro s
  filter_upwards [s.regular.eventually (Inputs.finite _),
    (shifted_diff (s.regular.differentiableAt (by simp))).continuousAt.eventually
      (lt_mem_nhds s.positive)] with y hy hp
  rw [neg_one_mul,tilt_grad_eq (hy.differentiableAt (by simp)) hp]

end TiltSample
end Vacuum.Geometry.Spin.Spherical.Round
