module

public import Vacuum.Geometry.ShellEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Both characteristic traces of the annular current, including their
values at the common front. The v density contains no correction term.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Shell

open Complex Real

def vDensity (s : ℝ) (Y : Pack) : ℝ :=
  power s * normSq (Y 0) + normSq (Y 1) + normSq (Y 2) + normSq (Y 3)

def uDensity (Y : Pack) (P : ℂ) : ℝ :=
  normSq (Y 2-P) + 2*normSq (Y 3) + normSq (Y 4)

theorem vDensity_nonneg (s : ℝ) (Y : Pack) : 0 ≤ vDensity s Y :=
  add_nonneg (add_nonneg (add_nonneg (mul_nonneg (Band.pow_nonneg s)
    (normSq_nonneg _)) (normSq_nonneg _)) (normSq_nonneg _)) (normSq_nonneg _)

theorem uDensity_nonneg (Y : Pack) (P : ℂ) : 0 ≤ uDensity Y P :=
  add_nonneg (add_nonneg (normSq_nonneg _) (mul_nonneg (by norm_num)
    (normSq_nonneg _))) (normSq_nonneg _)

variable {M : Lorentz} {E : Tetrad} {u v : Vec → ℝ} {x : Vec} {s : ℝ}

namespace Cutoff

variable (C : Cutoff)

theorem vFlux_bounds (h : Band s) (Y : Pack) :
    C.μ * vDensity s Y ≤ vFlux (C.k s) Y ∧ vFlux (C.k s) Y ≤ 3*vDensity s Y := by
  constructor
  · have h₀ := mul_le_mul_of_nonneg_right (C.gain h) (normSq_nonneg (Y 0))
    have h₁ := mul_le_of_le_one_left
      (add_nonneg (add_nonneg (normSq_nonneg (Y 1)) (normSq_nonneg (Y 2)))
        (normSq_nonneg (Y 3))) (by linarith [C.size.2] : C.μ ≤ 1)
    unfold vDensity
    linarith only [h₀,h₁,C.v_lower s Y]
  · rw [vFlux_eq,vDensity]
    have h₁ := mul_le_mul_of_nonneg_right (C.k_top h 1) (normSq_nonneg (Y 1))
    have h₂ := mul_le_mul_of_nonneg_right (C.k_top h 2) (normSq_nonneg (Y 2))
    have h₃ := mul_le_mul_of_nonneg_right (C.k_top h 3) (normSq_nonneg (Y 3))
    have h₀ := mul_le_mul_of_nonneg_right (C.k₀_le h) (normSq_nonneg (Y 0))
    linarith only [h₀,h₁,h₂,h₃,mul_nonneg (Band.pow_nonneg s) (normSq_nonneg (Y 0))]

theorem vFlux_scale (x : Vec) (u v : Vec → ℝ) (Y : Pack) :
    vFlux (C.weights u v x) Y =
      v x * (H (ratio u v x) * vFlux (C.k (ratio u v x)) Y) := by
  simp only [vFlux,weights,F,Finset.mul_sum,mul_assoc]

theorem vFlux_bound (h : ChartAt M E u v x) (Y : Vec → Pack) (P : Vec → ℂ) :
    v x * (C.μ/2*vDensity (ratio u v x) (Y x)) ≤ D (weighted E (C.weights u v) Y P x) v x ∧
    D (weighted E (C.weights u v) Y P x) v x ≤ v x * (4*vDensity (ratio u v x) (Y x)) := by
  rw [h.here.vFlux h.gradient,C.vFlux_scale]
  have he := C.vFlux_bounds h.band (Y x)
  have hn := vDensity_nonneg (ratio u v x) (Y x)
  constructor
  · have hc := mul_le_mul h.band.H_range.1 he.1 (mul_nonneg C.size.1.le hn)
      (by linarith [h.band.H_range.1])
    apply mul_le_mul_of_nonneg_left _ h.positive.le
    linarith only [hc,mul_nonneg C.size.1.le hn]
  · have hc := mul_le_mul h.band.H_range.2 he.2 (C.v_nonneg _ _) (by norm_num)
    apply mul_le_mul_of_nonneg_left _ h.positive.le
    linarith only [hc,hn]

theorem front_weights (hu : u x = 0) (v : Vec → ℝ) :
    C.weights u v x = ![0,v x,2*v x,v x] := by
  funext i
  fin_cases i <;> simp [weights,F,H,k,conformal,ratio,hu,increment,power,
    Real.zero_rpow (by norm_num : (4/3:ℝ) ≠ 0),mul_comm]

theorem uFlux_front (h : FrontAt M E x) (hu : u x = 0) (v : Vec → ℝ)
    (Y : Vec → Pack) (P : Vec → ℂ) :
    weighted E (C.weights u v) Y P x 0 = v x * uDensity (Y x) (P x) := by
  rw [h.uFlux,C.front_weights hu,uFlux_eq]
  simp [uDensity]
  ring

theorem vFlux_front (h : NullAt M E x) (hu : u x = 0)
    (hv : ∀ a, M.g x (E 0 x) a = -2 * D a v x)
    (Y : Vec → Pack) (P : Vec → ℂ) :
    D (weighted E (C.weights u v) Y P x) v x =
      v x * (normSq (Y x 1)+2*normSq (Y x 2)+normSq (Y x 3)) := by
  rw [h.vFlux hv,C.front_weights hu,vFlux_eq]
  simp
  ring

end Cutoff
end Vacuum.Geometry.Spin.Shell
