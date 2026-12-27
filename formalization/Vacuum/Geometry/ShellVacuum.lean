module

public import Vacuum.Geometry.CoefficientSizes
public import Vacuum.Geometry.ShellIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Order-zero closure for the physical, corrected current in MS-2d.
No curvature or curvature derivative occurs on the right. In particular
there is no pointwise bound assumed on W₀. The explicit remainder is
integrable in s and the one projected derivative mP occurs in (10).
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Shell

open Complex

variable {M : Lorentz} {E : Tetrad} {u v : Vec → ℝ} {x : Vec} {U : Polar} {δ : ℝ}

def derivativeCost (M : Lorentz) (E : Tetrad) (x : Vec) (v : ℝ) : ℝ :=
  v^2 * normSq (mD E x (correction M E))

def sourceBound (δ v s : ℝ) : ℝ := amplitude δ v ^ 2 * envelope s

theorem derivativeCost_nonneg (M : Lorentz) (E : Tetrad) (x : Vec) (v : ℝ) :
    0 ≤ derivativeCost M E x v := mul_nonneg (sq_nonneg _) (normSq_nonneg _)

theorem sourceBound_nonneg (δ v s : ℝ) : 0 ≤ sourceBound δ v s :=
  mul_nonneg (sq_nonneg _) (envelope_nonneg _)

theorem physical_forcing (ho : OpticalAt M E x) (U : Polar) (s v : ℝ) :
    forcing s v U (W M E x) (correction M E x) (physicalL M E x) (physicalN M E x) =
      v^2 * ∑ i, rowWeight s i *
        (normSq ((deviations M E x U).L (W M E x) (mD E x (correction M E)) i) +
         normSq ((deviations M E x U).N (W M E x) (correction M E x) (cubic M E x) i)) := by
  unfold forcing rowSquare
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [L_deviation,N_deviation ho,mul_left_comm]

theorem Small.forcing_estimate (e : Small M E u v x U δ)
    (h : ChartAt M E u v x) (ho : OpticalAt M E x)
    (hr : (v x-u x)*U.ρ=1) (hd : δ ≤ 1/16384) :
    forcing (ratio u v x) (v x) U (W M E x) (correction M E x)
      (physicalL M E x) (physicalN M E x) ≤
      6400*δ^2*density (ratio u v x) (W M E x) +
      8*derivativeCost M E x (v x) + 17*sourceBound δ (v x) (ratio u v x) := by
  have hw := (e.row_size h).ledger h.band (W M E x) (correction M E x)
    (mD E x (correction M E)) (cubic M E x)
  rw [physical_forcing ho]
  apply (mul_le_mul_of_nonneg_left hw (sq_nonneg (v x))).trans
  have hp : 6400*δ^2 ≤ 1 := by nlinarith [e.nonneg]
  have ht := mul_le_of_le_one_left
    (mul_nonneg (by linarith [h.band.strong] : 0 ≤ singular (ratio u v x))
      (normSq_nonneg (correction M E x))) hp
  have hc := ht.trans (e.scale_correction h)
  have he : v x ^ 2 * amplitude δ (v x) = δ^2 := by
    rw [amplitude,mul_div_cancel₀ _ (pow_ne_zero _ h.positive.ne')]
  unfold derivativeCost sourceBound
  rw [mul_add,mul_add,← mul_assoc (v x ^ 2) (6400*amplitude δ (v x)),← mul_assoc,
    mul_comm (v x ^ 2) 6400,mul_assoc (6400:ℝ) (v x ^ 2),he,buffer]
  linarith only [hc,e.scale_cubic h hr hd]

/-- The amplitude condition depends only on the fixed cutoff. -/
def SmallEnough (C : Cutoff) (δ : ℝ) : Prop :=
  δ ≤ 1/16384 ∧ 6144*6400*δ^2 ≤ C.μ/512

theorem small_exists (C : Cutoff) : ∃ δ, 0 < δ ∧ SmallEnough C δ := by
  refine ⟨C.μ/2^36,by have := C.size.1; positivity,?_,?_⟩
  · linarith [C.size.2]
  · nlinarith [C.size.1,C.size.2]

theorem ChartAt.vacuum_estimate (h : ChartAt M E u v x) (ho : OpticalAt M E x)
    (hv : M.IsVacuum) (h₃ : ContDiffAt ℝ 3 M.g x)
    (hr : (v x-u x)*U.ρ=1) (e : Small M E u v x U δ)
    (C : Cutoff) (hd : SmallEnough C δ) :
    M.divergence (fun y => physicalCurrent M E y (C.weights u v)) x +
        (C.μ/512)*density (ratio u v x) (W M E x) ≤
      131072*(sourceBound δ (v x) (ratio u v x) + derivativeCost M E x (v x)) := by
  have h₁ := h.damped_vacuum ho hv h₃ hr (e.close h ho) (by linarith [hd.1]) C
  have h₂ := e.forcing_estimate h ho hr hd.1
  have h₄ := mul_le_mul_of_nonneg_right hd.2 (density_nonnegative (ratio u v x) (W M E x))
  have h₅ : singular (ratio u v x)*normSq (correction M E x) ≤
      sourceBound δ (v x) (ratio u v x) := e.scale_correction h
  linarith only [h₁,h₂,h₄,h₅,sourceBound_nonneg δ (v x) (ratio u v x),
    derivativeCost_nonneg M E x (v x)]

end Vacuum.Geometry.Spin.Shell
