module

public import Vacuum.Geometry.RatedFeedback
public import Vacuum.Geometry.RoundTiltSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Uniform conormal estimates for the tilted reciprocal radius from
f and z. Exactly n derivatives and one more horizontal derivative
of f enter the displayed norm. The inverse estimate uses only a
fixed low-order smallness threshold.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Set Filter
open scoped Topology

def liftReal (f : Vec → ℝ) (x : Vec) : ℂ := ↑(f x)

def slopeGrad (f : Vec → ℝ) (x : Vec) :=
  du 2 (liftReal f) x + I * du 3 (liftReal f) x

def tiltSize (n : ℕ) (f : Vec → ℝ) (z : Slopes) (x : Vec) :=
  sumSq n (liftReal f) x + angularSum n (liftReal f) x + sumSq n (slope z) x

def relative (f : Vec → ℝ) (x : Vec) := rho x * liftReal f x

variable {n k : ℕ} {K : Set Vec} {f : Vec → ℝ} {z : Slopes} {x : Vec}

theorem tiltSize_nonneg (n : ℕ) (f : Vec → ℝ) (z : Slopes) (x : Vec) :
    0 ≤ tiltSize n f z x :=
  add_nonneg (add_nonneg (sumSq_nonneg ..) (angularSum_nonneg ..)) (sumSq_nonneg ..)

theorem tiltSize_input (n : ℕ) (f : Vec → ℝ) (z : Slopes) (x : Vec) :
    sumSq n (liftReal f) x ≤ tiltSize n f z x :=
  (le_add_of_nonneg_right (angularSum_nonneg ..)).trans (le_add_of_nonneg_right (sumSq_nonneg ..))

theorem gap_regular (hf : ContDiffAt ℝ n f x) (hx : x ∈ Calc.patch) (hp : 0 < shifted f x) :
    ContDiffAt ℝ n (tiltGap f) x := by
  have hr : ContDiffAt ℝ n radius x := by unfold radius; fun_prop
  have ht : ContDiffAt ℝ n (tiltTrace f) x :=
    ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_const.div (hr.sub hf) hp.ne')
  exact ht.add ((rho_coeff _ hx).of_le (by simp))

theorem gap_equation (hf : DifferentiableAt ℝ f x) (hx : x ∈ Calc.patch)
    (hp : 0 < shifted f x) :
    tiltGap f =ᶠ[𝓝 x] fun y => -(rho y * relative f y) + relative f y * tiltGap f y := by
  filter_upwards [Calc.patch_open.eventually_mem hx,
    (shifted_diff hf).continuousAt.eventually (lt_mem_nhds hp)] with y hy hh
  have ht := ofReal_ne_zero.mpr (show 0 < shifted f y from hh).ne'
  have hr := ofReal_ne_zero.mpr (radius_pos hy.1).ne'
  simp [tiltGap,relative,rho,polar,tiltTrace,liftReal]
  field_simp
  simp [shifted]
  ring

theorem tilt_threshold (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ {x : Vec} {f : Vec → ℝ} {z : Slopes},
      x ∈ K → ContDiffAt ℝ (↑(n+1:ℕ)) f x → tiltSize (low n) f z x ≤ η →
        absorption n (relative f) x := by
  obtain ⟨A,hA,ha⟩ := rho_coeff.bounded (low n) hc hk
  let C := 4 * (productConstant n + productConstant (low n)) * productConstant (low n) * A
  have ht := productConstant_nonneg n
  have hs := productConstant_nonneg (low n)
  have hh : 0 ≤ C := by unfold C; positivity
  refine ⟨(1+C)⁻¹,by positivity,inv_le_one_of_one_le₀ (by linarith),?_⟩
  intro x f z hx hf hz
  have hr : ContDiffAt ℝ (low n) rho x := (rho_coeff _ (hk hx)).of_le (by simp)
  have hl : ContDiffAt ℝ (low n) (liftReal f) x :=
    ofRealCLM.contDiff.contDiffAt.comp x
      (hf.of_le (Nat.cast_le.mpr ((low_le n).trans (Nat.le_succ _))))
  have hu := (sumSq_rough hr hl).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (ha x hx) ((tiltSize_input _ _ _ _).trans hz) (sumSq_nonneg ..) hA) hs)
  apply (mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ 4 * (productConstant n + productConstant (low n)))).trans
  rw [← mul_assoc,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (show C ≤ 1+C by linarith)
    (by positivity : 0 ≤ (1+C)⁻¹)).trans_eq (mul_inv_cancel₀ (by positivity))

end Vacuum.Geometry.Spin.Spherical.Round
