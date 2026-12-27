module

public import Vacuum.Fixed.HighSeed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth cutoff at the prescribed polar scale

The northern branch is the smooth step at θ/γ − 1. The reflected
branch equals one on the northern hemisphere. Their product is
smooth in height despite the singular derivative of arccos at
the endpoints, since a factor vanishes in each pole neighborhood.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology
open scoped ContDiff
namespace Vacuum.Fixed.Zonal
open Meridian

def ramp (γ θ : ℝ) := smoothTransition (θ/γ-1)
def exampleCutoff (γ t : ℝ) := ramp γ (arccos t) * ramp γ (arccos (-t))

variable {γ : ℝ}

theorem ramp_zero (h : 0 < γ) {θ : ℝ} (ht : θ ≤ γ) : ramp γ θ = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one h).mpr ht))

theorem ramp_one (h : 0 < γ) {θ : ℝ} (ht : 2*γ ≤ θ) : ramp γ θ = 1 := by
  apply smoothTransition.one_of_one_le
  exact le_sub_iff_add_le.mpr ((le_div_iff₀ h).mpr (by linarith))

theorem ramp_mono (h : 0 < γ) : Monotone (ramp γ) := by
  intro x y hxy
  apply smoothTransition.monotone
  linarith [div_le_div_of_nonneg_right hxy h.le]

theorem ramp_smooth (γ : ℝ) : ContDiff ℝ ∞ (ramp γ) := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  exact hs.comp (f := fun θ => θ/γ-1) (by fun_prop)

theorem example_reflect (γ t : ℝ) : exampleCutoff γ (-t) = exampleCutoff γ t := by
  unfold exampleCutoff
  rw [neg_neg,mul_comm]

theorem example_range (γ t : ℝ) : exampleCutoff γ t ∈ Icc (0:ℝ) 1 := by
  have ha (x) : 0 ≤ ramp γ x := smoothTransition.nonneg _
  have hb (x) : ramp γ x ≤ 1 := smoothTransition.le_one _
  exact ⟨mul_nonneg (ha _) (ha _),(mul_le_of_le_one_left (ha _) (hb _)).trans (hb _)⟩

theorem example_poles (h : 0 < γ) (t : ℝ) (ht : R t = 0) :
    exampleCutoff γ =ᶠ[𝓝 t] fun _ => 0 := by
  have he : t = 1 ∨ t = -1 := by
    unfold R at ht
    exact sq_eq_one_iff.mp (sub_eq_zero.mp ht).symm
  rcases he with rfl | rfl
  · have hh : ∀ᶠ s in 𝓝 (1:ℝ), arccos s < γ :=
      continuous_arccos.continuousAt.eventually_lt_const (by rwa [arccos_one])
    filter_upwards [hh] with s hs
    rw [exampleCutoff,ramp_zero h hs.le,zero_mul]
  have hh : ∀ᶠ s in 𝓝 (-1:ℝ), arccos (-s) < γ :=
    (continuous_arccos.comp continuous_neg).continuousAt.eventually_lt_const
      (by simpa using h)
  filter_upwards [hh] with s hs
  rw [exampleCutoff,ramp_zero h hs.le,mul_zero]

theorem example_smooth (h : 0 < γ) : ContDiff ℝ ∞ (exampleCutoff γ) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : R t = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (example_poles h t ht)
  have ht₀ : t ≠ -1 := fun he => ht (by norm_num [R,he])
  have ht₁ : t ≠ 1 := fun he => ht (by norm_num [R,he])
  have hn : ContDiffAt ℝ ∞ (fun t : ℝ => -t) t := by fun_prop
  exact ((ramp_smooth γ).contDiffAt.comp t (contDiffAt_arccos ht₀ ht₁)).mul
    ((ramp_smooth γ).contDiffAt.comp t
      ((contDiffAt_arccos (x := -t) (by simpa) (by intro e; apply ht₀; linarith)).comp t hn))

theorem example_north (h : 0 < γ) (hs : 2*γ ≤ π/2) {θ : ℝ}
    (ht : θ ∈ Icc 0 (π/2)) : exampleCutoff γ (-cos θ) = ramp γ θ := by
  rw [exampleCutoff,arccos_neg,neg_neg,arccos_cos ht.1 (by linarith [ht.2,pi_pos]),
    ramp_one h (show 2*γ ≤ π-θ by linarith [ht.2]),one_mul]

theorem example_cutoff (h : 0 < γ) (hs : 2*γ ≤ π/2) : Cutoff (exampleCutoff γ) := by
  refine ⟨example_smooth h,fun t _ => (example_range γ t).1,example_reflect γ,?_,example_poles h⟩
  rw [exampleCutoff,neg_zero,arccos_zero,ramp_one h hs,one_mul]

theorem example_angular (h : 0 < γ) (hs : 2*γ ≤ π/2) :
    (∀ θ ∈ Icc (0:ℝ) γ, exampleCutoff γ (-cos θ) = 0) ∧
    (∀ θ ∈ Icc (2*γ) (π/2), exampleCutoff γ (-cos θ) = 1) ∧
    MonotoneOn (fun θ => exampleCutoff γ (-cos θ)) (Icc 0 (π/2)) := by
  refine ⟨fun θ ht => ?_,fun θ ht => ?_,fun x hx y hy hxy => ?_⟩
  · exact (example_north h hs ⟨ht.1,by linarith [ht.2]⟩).trans (ramp_zero h ht.2)
  · exact (example_north h hs ⟨by linarith [ht.1],ht.2⟩).trans (ramp_one h ht.1)
  dsimp only
  rw [example_north h hs hx,example_north h hs hy]
  exact ramp_mono h hxy

end Vacuum.Fixed.Zonal
