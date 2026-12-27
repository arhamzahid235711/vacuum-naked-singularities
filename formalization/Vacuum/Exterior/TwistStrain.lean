module

public import Vacuum.Exterior.DriftStrain

/-!
The prescribed seed in physical Cartesian coordinates
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Latitude
open Axial Fixed Meridian Rotation
open Vacuum.Instability

open Forward
variable {s ε c : ℝ} {S : Seed}

def seedJet (S : Seed) (ε c t : ℝ) : Jet :=
  ⟨0,c - ε * Zonal.beta S.a t,0,-ε * Zonal.integrand S.a t⟩

theorem seed_velocity (S : Seed) (ε c : ℝ) : Velocity (seedJet S ε c) := by
  refine ⟨fun _ _ => (hasDerivAt_const _ _).hasDerivWithinAt,?_,
    continuousOn_const,continuousOn_const.mul S.cutoff.regular.continuous.continuousOn⟩
  intro t ht
  simpa only [seedJet,neg_mul] using! (((S.cutoff.derivative t).const_mul ε).const_sub c).hasDerivWithinAt
    (s := Icc (-1:ℝ) 1)

theorem seed_derivative (S : Seed) (ε c t : ℝ) :
    R t * (seedJet S ε c t).dh = -ε * S.a t := by
  have hh : R t * Zonal.integrand S.a t = S.a t := by
    simpa only [Zonal.seed,Zonal.smoothTwist,S.cutoff.derivative_eq] using! S.cutoff.normalization t
  rw [seedJet,mul_left_comm,hh]

theorem drift_regular (S : Seed) (ε c s : ℝ) (n : ℕ) :
    ContDiff ℝ n (drift s (seedJet S ε c)) := by
  have hh := S.cutoff.beta_smooth.of_le (show (n : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) by simp)
  have ht : ContDiff ℝ n (lat s) := by
    have hw := w_smooth n
    unfold lat
    fun_prop
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [drift,seedJet] <;> fun_prop

theorem twist_drift (S : Seed) (εSR : ℝ) :
    S.twist εSR = drift 1 (seedJet S (S.d * εSR) 0) := by
  funext x
  have he : Instability.height (skyChart north x) = -lat 1 x := by
    simp [Instability.height,north_formula]
  ext i
  fin_cases i <;> simp [Seed.twist,he,rotate,drift,seedJet,S.cutoff.beta_odd]

theorem seed_div (S : Seed) (ε c : ℝ) (hs : s^2 = 1) (x : Label) :
    Angular.divV Instability.round (drift s (seedJet S ε c)) x = 0 := by
  rw [(seed_velocity S ε c).round_div hs x
    ((drift_regular S ε c s 1).differentiable one_ne_zero _)]
  simp [div,lap,seedJet]

theorem seed_strain (S : Seed) (ε c : ℝ) (hs : s^2 = 1) (x : Label)
    {a : Label → ℝ} (ha : ∀ y, 0 < a y) (hd : DifferentiableAt ℝ a x) :
    strain (metric a) (drift s (seedJet S ε c)) x = 2 * ε^2 * (S.a (lat s x))^2 := by
  rw [(seed_velocity S ε c).strain hs x ((drift_regular S ε c s 1).differentiable one_ne_zero _)
    ha hd,show (seedJet S ε c _).dp = 0 from rfl,zero_pow (by decide),zero_add,
    mul_assoc,← mul_pow,seed_derivative,mul_pow,neg_sq,mul_assoc]

theorem twist_strain (S : Seed) (εSR : ℝ) (x : Label) :
    strain Instability.round (S.twist εSR) x =
      2 * (S.d * εSR)^2 * (S.a (Instability.height (skyChart north x)))^2 := by
  have he : Instability.height (skyChart north x) = -lat 1 x := by
    simp [Instability.height,north_formula]
  rw [he,S.cutoff.even,twist_drift,show Instability.round = metric (fun y => w y^2) from
    funext Slice.round_eq]
  exact seed_strain _ _ _ (by norm_num) _ (fun y => sq_pos_of_pos (w_pos _))
    (((w_smooth 1).pow 2).differentiable one_ne_zero _)

end Latitude
end Vacuum.Exterior
