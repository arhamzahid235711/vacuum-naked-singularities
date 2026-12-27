module

public import Vacuum.Geometry.ShellBox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Order-zero, scale-uniform integral estimate on a physical regular
shell. The only derivative on the right is angular or conormal in P.
No row discrepancy hypothesis is used for actual vacuum curvature.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Shell

open Set MeasureTheory Filter Complex
open scoped Topology

/-- Geometric normalization in the actual coordinates u,v,y¹,y². -/
structure NormalizedAt (M : Lorentz) (E : Tetrad) (x : Vec) : Prop extends FrameTwo M E x where
  incoming : E 0 x = axis 0
  dual : ∀ᶠ y in 𝓝 x, ∀ a, M.g y (E 0 y) a = -2*a 1
  parallel : ∀ᶠ y in 𝓝 x, ParallelN M E y
  scale : 1 ≤ x 1
  width : x 0/x 1 ≤ 1/3
  magnitude : |x 0/x 1| ≤ 1

def shellCurrent (M : Lorentz) (E : Tetrad) (C : Cutoff) (x : Vec) :=
  physicalCurrent M E x (C.weights (coord 0) (coord 1))

def shellDensity (M : Lorentz) (E : Tetrad) (x : Vec) := density (x 0/x 1) (W M E x)

variable {M : Lorentz} {E : Tetrad} {x a b : Vec} {U : Polar} {δ K D : ℝ} {ν : Measure Vec}

theorem NormalizedAt.optical (h : NormalizedAt M E x) : OpticalAt M E x := by
  refine ⟨h.toFrameTwo,h.parallel,coord 1,(coord 1).contDiff.contDiffAt,?_⟩
  filter_upwards [h.dual] with y hy
  intro a
  simpa [D] using hy a

theorem NormalizedAt.chart (h : NormalizedAt M E x) (hx : x 0 ≠ 0) :
    ChartAt M E (coord 0) (coord 1) x := by
  have hp : 0 < x 1 := by linarith [h.scale]
  refine ⟨h.toFrameAt,(coord 0).differentiableAt,(coord 1).differentiableAt,hp,
    ⟨div_ne_zero hx hp.ne',h.width,h.magnitude⟩,?_,?_⟩
  · simp [D,h.incoming]
  · intro a; simpa [D] using h.dual.self_of_nhds a

theorem NormalizedAt.shell_estimate (h : NormalizedAt M E x) (hx : x 0 ≠ 0)
    (hv : M.IsVacuum) (h₃ : ContDiffAt ℝ 3 M.g x) (hr : (x 1-x 0)*U.ρ=1)
    (e : Small M E (coord 0) (coord 1) x U δ) (C : Cutoff) (hd : SmallEnough C δ)
    (hk : δ ≤ K) (ha : AngularBound E x K) :
    M.divergence (shellCurrent M E C) x + C.μ/512 * shellDensity M E x ≤
      131072 * (δ^4 * envelopeField x + 16*K^2*conormalSquare (correction M E) x) := by
  apply ((h.chart hx).conormal_estimate h.optical hv h₃ hr e C hd hk ha).trans
  exact mul_le_mul_of_nonneg_left
    (add_le_add (envelope_le δ (x 0) (x 1) h.scale) le_rfl) (by norm_num)

/-- The region can be any measured portion of a fixed chart. Its
volume is bounded by D times coordinate volume in the box [a,b].
Only the conormal derivative square of P requires a quantitative input. -/
theorem integral_shell {U : Vec → Polar} (C : Cutoff)
    (hv : M.IsVacuum) (box : InBox ν a b D) (hd : SmallEnough C δ) (hk : δ ≤ K)
    (h : ∀ᵐ x ∂ν, NormalizedAt M E x)
    (h₃ : ∀ᵐ x ∂ν, ContDiffAt ℝ 3 M.g x)
    (hr : ∀ᵐ x ∂ν, (x 1-x 0)*(U x).ρ=1)
    (he : ∀ᵐ x ∂ν, Small M E (coord 0) (coord 1) x (U x) δ)
    (ha : ∀ᵐ x ∂ν, AngularBound E x K)
    (hdiv : Integrable (M.divergence (shellCurrent M E C)) ν)
    (hcurv : Integrable (shellDensity M E) ν)
    (hcorr : Integrable (conormalSquare (correction M E)) ν) :
    (∫ x, M.divergence (shellCurrent M E C) x ∂ν) +
        C.μ/512 * (∫ x, shellDensity M E x ∂ν) ≤
      131072 * (δ^4 * (D * ∫ x in Icc a b, envelopeField x) +
        16*K^2 * ∫ x, conormalSquare (correction M E) x ∂ν) := by
  have hm : ∀ᵐ x ∂ν, M.divergence (shellCurrent M E C) x + C.μ/512 * shellDensity M E x ≤
      131072 * (δ^4 * envelopeField x + 16*K^2*conormalSquare (correction M E) x) := by
    filter_upwards [box.ae_not_front,h,h₃,hr,he,ha] with x hx hn hg hr' he' ha'
    exact hn.shell_estimate hx hv hg hr' he' C hd hk ha'
  have h₁ := hcurv.const_mul (C.μ/512)
  have h₂ := box.integrable_envelope.const_mul (δ^4)
  have h₃' := hcorr.const_mul (16*K^2)
  have ht := integral_mono_ae (hdiv.add h₁) ((h₂.add h₃').const_mul 131072) hm
  simp only [Pi.add_apply] at ht
  rw [integral_add hdiv h₁,integral_const_mul,integral_const_mul,integral_add h₂ h₃',
    integral_const_mul,integral_const_mul] at ht
  apply ht.trans
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left box.uniform_envelope (by positivity)) le_rfl) (by norm_num)

end Vacuum.Geometry.Spin.Shell
