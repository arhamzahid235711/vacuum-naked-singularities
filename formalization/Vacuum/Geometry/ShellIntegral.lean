module

public import Vacuum.Geometry.ShellConnection
public import Vacuum.Geometry.ShellFlux
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
Integrated annular inequality with a measured row residual. The measure
may be restricted to any subregion of a regular chart. This implication
does not itself estimate the commutation errors, or justify passing a
divergence theorem across a low-regularity junction.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Shell

open MeasureTheory Complex

/-- The three nonnegative densities used in the estimate. -/
def bulk (u v : Vec → ℝ) (Y : Vec → Pack) (x : Vec) :=
  density (ratio u v x) (Y x)

def correctionSquare (u v : Vec → ℝ) (P : Vec → ℂ) (x : Vec) :=
  singular (ratio u v x) * normSq (P x)

def equationSquare (u v : Vec → ℝ) (U : Vec → Polar)
    (Y : Vec → Pack) (P : Vec → ℂ) (p q : Vec → Slot → ℂ) (x : Vec) :=
  forcing (ratio u v x) (v x) (U x) (Y x) (P x) (p x) (q x)

variable {M : Lorentz} {E : Tetrad} {u v : Vec → ℝ} {U : Vec → Polar}
  {δ : ℝ} {Y : Vec → Pack} {P : Vec → ℂ} {ν : Measure Vec} {C : Cutoff}

/-- Assumptions on one regular chart, holding almost everywhere in
the integration region. No derivatives of the errors are presupposed. -/
structure Region (M : Lorentz) (E : Tetrad) (u v : Vec → ℝ) (U : Vec → Polar)
    (δ : ℝ) (ν : Measure Vec) : Prop where
  chart : ∀ᵐ x ∂ν, ChartAt M E u v x
  optical : ∀ᵐ x ∂ν, OpticalAt M E x
  radius : ∀ᵐ x ∂ν, (v x-u x)*(U x).ρ=1
  close : ∀ᵐ x ∂ν, SmallGeometry M E u v x (U x) δ
  small : δ ≤ 1/16384

/-- These conditions are ordinary integrability of displayed physical
quantities. The measure can in particular be a volume measure on D₀. -/
structure Finite (M : Lorentz) (E : Tetrad) (u v : Vec → ℝ) (U : Vec → Polar)
    (C : Cutoff) (Y : Vec → Pack) (P : Vec → ℂ) (p q : Vec → Slot → ℂ) (ν : Measure Vec) : Prop where
  divergence : Integrable (M.divergence (weighted E (C.weights u v) Y P)) ν
  curvature : Integrable (bulk u v Y) ν
  correction : Integrable (correctionSquare u v P) ν
  rows : Integrable (equationSquare u v U Y P p q) ν

theorem Region.integrated (r : Region M E u v U δ ν)
    {p q : Vec → Slot → ℂ} (hf : Finite M E u v U C Y P p q ν)
    (hy : ∀ᵐ x ∂ν, ∀ i, DifferentiableAt ℝ (fun y => Y y i) x)
    (hp : ∀ᵐ x ∂ν, DifferentiableAt ℝ P x)
    (hl : ∀ᵐ x ∂ν, ∀ i, principalL E (left Y i) (right Y P i) x = p x i)
    (hn : ∀ᵐ x ∂ν, ∀ i, principalN E (left Y i) (right Y P i) x = q x i) :
    (∫ x, M.divergence (weighted E (C.weights u v) Y P) x ∂ν) +
        (C.μ/256)*(∫ x, bulk u v Y x ∂ν) ≤
      6144*((∫ x, correctionSquare u v P x ∂ν) +
        ∫ x, equationSquare u v U Y P p q x ∂ν) := by
  rw [← integral_const_mul,← integral_add hf.divergence (hf.curvature.const_mul _),
    ← integral_add hf.correction hf.rows,← integral_const_mul]
  apply integral_mono_ae (hf.divergence.add (hf.curvature.const_mul _))
    ((hf.correction.add hf.rows).const_mul _)
  filter_upwards [r.chart,r.optical,r.radius,r.close,hy,hp,hl,hn]
    with x hx ho hr hc hy' hp' hl' hn'
  exact hx.damped_pairs hr (hc.close hx ho) (by linarith [r.small]) C hy' hp' _ _ hl' hn'

/-- Direct application to the actual vacuum fields of one patch. -/
theorem Region.vacuum (r : Region M E u v U δ ν) (hv : M.IsVacuum)
    (h₃ : ∀ᵐ x ∂ν, ContDiffAt ℝ 3 M.g x)
    (hf : Finite M E u v U C (W M E) (correction M E) (physicalL M E) (physicalN M E) ν) :
    (∫ x, M.divergence (fun y => physicalCurrent M E y (C.weights u v)) x ∂ν) +
        (C.μ/256)*(∫ x, bulk u v (W M E) x ∂ν) ≤
      6144*((∫ x, correctionSquare u v (correction M E) x ∂ν) +
        ∫ x, equationSquare u v U (W M E) (correction M E)
          (physicalL M E) (physicalN M E) x ∂ν) := by
  apply r.integrated hf
  · filter_upwards [r.chart,h₃] with _ h hc
    exact h.W_diff hc
  · filter_upwards [r.optical] with _ h
    exact h.correction_diff
  · filter_upwards [r.optical,h₃] with _ h hc
    exact fun i => (h.physical_pairs hv hc i).1
  · filter_upwards [r.optical,h₃] with _ h hc
    exact fun i => (h.physical_pairs hv hc i).2

end Vacuum.Geometry.Spin.Shell
