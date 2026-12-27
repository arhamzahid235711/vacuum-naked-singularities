module

public import Vacuum.Geometry.ShellProduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Pointwise, quantitative form of the MS-2d bulk inequality. This
separates the differential calculation from the nonlinear estimates
on commuted physical row errors. The coefficient ε may differ from
the size of the data. All constants are independent of the lower
bound for |u| and of the scale v.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Shell

open Complex

def density (s : ℝ) (Y : Pack) : ℝ :=
  power s * normSq (Y 0) + normSq (Y 1) +
    singular s * (normSq (Y 2)+normSq (Y 3)+normSq (Y 4))

def rowWeight (s : ℝ) (i : Slot) : ℝ := if i=0 then power s else 1

def forcing (s v : ℝ) (U : Polar) (Y : Pack) (P : ℂ) (p q : Slot → ℂ) : ℝ :=
  ∑ i, rowWeight s i * rowSquare v U i (Y i.castSucc) (secondSlot Y P i) (p i) (q i)

theorem forcing_nonneg (s v : ℝ) (U : Polar) (Y : Pack) (P : ℂ) (p q : Slot → ℂ) :
    0 ≤ forcing s v U Y P p q := by
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg _ (row_nonneg _ _ _ _ _ _ _)
  unfold rowWeight
  split
  · exact Band.pow_nonneg s
  · exact zero_le_one

variable {M : Lorentz} {E : Tetrad} {u v : Vec → ℝ} {x : Vec} {U : Polar}
  {ε s : ℝ} {Y : Vec → Pack} {P : Vec → ℂ}

theorem Cutoff.row_bound (C : Cutoff) (h : Band s) (v : ℝ)
    (U : Polar) (Y : Pack) (P : ℂ) (p q : Slot → ℂ) :
    rowCost C s v U Y P p q ≤ 3*forcing s v U Y P p q := by
  unfold rowCost forcing
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (row_nonneg _ _ _ _ _ _ _)
  by_cases hi : i=0
  · subst i
    simp only [rowWeight,ite_true]
    linarith [C.k₀_le h,Band.pow_nonneg s]
  · simpa [rowWeight,hi] using (C.k_bounds h hi).2

theorem Cutoff.controls (C : Cutoff) (h : Band s) (Y : Pack) (P : ℂ) :
    C.μ * density s Y ≤ 2*C.dissipation s Y P + 2*singular s * normSq P := by
  have h₀ := mul_le_mul_of_nonneg_right (C.gain h) (normSq_nonneg (Y 0))
  have h₁ := mul_le_of_le_one_left (normSq_nonneg (Y 1))
    (by linarith [C.size.2] : C.μ ≤ 1)
  have hv : C.μ * (power s*normSq (Y 0)+normSq (Y 1)) ≤ vFlux (C.k s) Y := by
    linarith only [h₀,h₁,C.v_lower s Y,normSq_nonneg (Y 2),normSq_nonneg (Y 3)]
  have ht : C.μ * (normSq (Y 2)+normSq (Y 3)+normSq (Y 4)) ≤
      2*uFlux (C.k s) Y P + 2*normSq P := by
    have hn := add_nonneg (add_nonneg (normSq_nonneg (Y 2)) (normSq_nonneg (Y 3)))
      (normSq_nonneg (Y 4))
    apply (mul_le_of_le_one_left hn (by linarith [C.size.2] : C.μ ≤ 1)).trans
    linarith only [square_sum_bound (Y 2) P,C.u_lower s Y P,normSq_nonneg (Y 3),
      normSq_nonneg (Y 4)]
  have hu := mul_le_mul_of_nonneg_left ht (by linarith [h.strong] : 0 ≤ singular s)
  unfold dissipation density
  linarith only [hv,hu,C.v_nonneg s Y]

/-- This estimate does not use an equation for any derivative of P
along L. The only source slots are the two measured principal rows. -/
theorem ChartAt.damped_pairs (h : ChartAt M E u v x)
    (hr : (v x-u x)*U.ρ=1) (hc : Close M E u v x U ε) (he : ε ≤ 1/4096)
    (C : Cutoff) (hy : ∀ i, DifferentiableAt ℝ (fun y => Y y i) x)
    (hp : DifferentiableAt ℝ P x) (p q : Slot → ℂ)
    (hl : ∀ i, principalL E (left Y i) (right Y P i) x = p i)
    (hn : ∀ i, principalN E (left Y i) (right Y P i) x = q i) :
    M.divergence (weighted E (C.weights u v) Y P) x +
        (C.μ/256)*density (ratio u v x) (Y x) ≤
      6144*(singular (ratio u v x) * normSq (P x) +
        forcing (ratio u v x) (v x) U (Y x) (P x) p q) := by
  rw [h.weighted_divergence (h.weight_diff C) hy hp U _ _ hl hn,h.model_split]
  have h₁ := C.model_damping h.band (h.rescaled_radius hr) (Y x) (P x)
  have h₂ := hc.production h he C (Y x) (P x) p q
  have h₃ := C.controls h.band (Y x) (P x)
  have h₄ := C.row_bound h.band (v x) U (Y x) (P x) p q
  have h₅ := le_mul_of_one_le_left (normSq_nonneg (P x)) h.band.strong
  linarith only [h₁,h₂,h₃,h₄,h₅,normSq_nonneg (P x)]

/-- Direct application to actual curvature on a C³ vacuum patch.
All row values and correction factors are functions of the metric and
the chosen frame. No Bianchi or transport equation is an assumption. -/
theorem ChartAt.damped_vacuum (h : ChartAt M E u v x) (ho : OpticalAt M E x)
    (hv : M.IsVacuum) (h₃ : ContDiffAt ℝ 3 M.g x)
    (hr : (v x-u x)*U.ρ=1) (hc : Close M E u v x U ε) (he : ε ≤ 1/4096)
    (C : Cutoff) :
    M.divergence (fun y => physicalCurrent M E y (C.weights u v)) x +
        (C.μ/256)*density (ratio u v x) (W M E x) ≤
      6144*(singular (ratio u v x) * normSq (correction M E x) +
        forcing (ratio u v x) (v x) U (W M E x) (correction M E x)
          (physicalL M E x) (physicalN M E x)) :=
  h.damped_pairs hr hc he C (h.W_diff h₃) ho.correction_diff _ _
    (fun i => (ho.physical_pairs hv h₃ i).1) (fun i => (ho.physical_pairs hv h₃ i).2)

end Vacuum.Geometry.Spin.Shell
