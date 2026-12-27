module

public import Vacuum.Geometry.SpinBianchi
public import Vacuum.Analysis.Extreme
public import Vacuum.Analysis.UniformJet

/-!
# The actual weighted Bianchi row in conormal coordinates

The ambient chart uses (log v, log |u/v|, y). The angular variable y
lies in a neighborhood of the unit sphere. All geometric input is
local, allowing several spacetime charts along a long trajectory.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Real

namespace Vacuum.Extreme
open Geometry Geometry.Spin Axial Commutator

def measured (M : Lorentz) (E : Tetrad) (p : Vec) : Fields :=
  let L := coeff M E p (E 1 p)
  ⟨L.A,L.B,onM M E p Coefficients.A,onM M E p Coefficients.B,
    onM M E p Coefficients.C,W M E p 1,W M E p 2,mW M E p 1⟩

def expansion (M : Lorentz) (E : Tetrad) (p : Vec) : ℝ :=
  connection M E p (E 2 p) 1 2 + connection M E p (E 3 p) 1 3

theorem measured_sign (M : Lorentz) (E : Tetrad) (p : Vec) (v r σ : ℝ) :
    ((measured M E p).coeff v r σ).re =
      2 + (1-σ)*(r-1) + 2 * (v * (coeff M E p (E 1 p)).h) - v * expansion M E p / 2 := by
  have e := measured_coefficient M E p
  rw [real_coeff,expansion,← e.1,← e.2]
  simp only [measured]
  ring

def vScale (z : Chart) := exp z.1
def wScale (σ : ℝ) (z : Chart) := exp (z.2.1 * (1-σ))

def unknown (σ : ℝ) (W₀ : Chart → ℂ) (z : Chart) :=
  wScale σ z • (vScale z ^ 2 • W₀ z)

def lowerSource (σ : ℝ) (f : Chart → Fields) (z : Chart) :=
  wScale σ z • (f z).source (vScale z)

def mainCoeff (σ : ℝ) (f : Chart → Fields) (R : Chart → ℝ) (z : Chart) :=
  (f z).coeff (vScale z) (R z) σ

variable {W₀ : Chart → ℂ} {f : Chart → Fields} {R : Chart → ℝ} {X : Chart → Chart}
    {z : Chart} {Z : ℝ → Chart} {t σ : ℝ}

/-- Local realizability in a regular spacetime chart. Equality of the
extreme component is required on a germ, including the transverse and
angular directions. Only the value of the other fields is used here. -/
def MeasuredAt (W₀ : Chart → ℂ) (f : Chart → Fields) (X : Chart → Chart) (z : Chart) :=
  ∃ (M : Lorentz) (E : Tetrad) (proj : Chart → Vec),
    M.IsVacuum ∧ ContDiffAt ℝ 3 M.g (proj z) ∧ FrameAt M E (proj z) ∧
    DifferentiableAt ℝ proj z ∧ fderiv ℝ proj z (X z) = vScale z • E 1 (proj z) ∧
    W₀ =ᶠ[𝓝 z] (fun y => W M E (proj y) 0) ∧ f z = measured M E (proj z)

theorem MeasuredAt.along (h : MeasuredAt W₀ f X (Z t))
    (hz : HasDerivAt Z (X (Z t)) t) :
    HasDerivAt (W₀ ∘ Z) (vScale (Z t) • (f (Z t)).rhs (W₀ (Z t))) t := by
  obtain ⟨M,E,proj,hv,h₃,he,hproj,hX,hw,hf⟩ := h
  have hr := hproj.hasFDerivAt.comp_hasDerivAt t hz
  rw [hX] at hr
  rw [hw.self_of_nhds,hf]
  exact (extreme_along (r := proj ∘ Z) he hv h₃ hr).congr_of_eventuallyEq
    (hw.comp_tendsto hz.continuousAt.tendsto)

theorem MeasuredAt.weighted (h : MeasuredAt W₀ f X (Z t))
    (hz : HasDerivAt Z (X (Z t)) t)
    (h₁ : (X (Z t)).1 = 1) (h₂ : (X (Z t)).2.1 = R (Z t) - 1) :
    HasDerivAt (unknown σ W₀ ∘ Z)
      (mainCoeff σ f R (Z t) * unknown σ W₀ (Z t) + lowerSource σ f (Z t)) t := by
  have ht := (ContinuousLinearMap.fst ℝ ℝ Cylinder).hasFDerivAt.comp_hasDerivAt t hz
  have hr := (ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.snd ℝ ℝ Cylinder).hasFDerivAt.comp_hasDerivAt t hz)
  change HasDerivAt (fun s => (Z s).1) (X (Z t)).1 t at ht
  change HasDerivAt (fun s => (Z s).2.1) (X (Z t)).2.1 t at hr
  rw [h₁] at ht
  rw [h₂] at hr
  have hv := ht.exp
  have hs := hr.exp
  rw [mul_one] at hv
  rw [mul_comm] at hs
  have hh := transport (σ := σ) hv hs (exp_pos _).ne' (h.along hz)
  unfold Extreme.weighted weight at hh
  simpa only [Real.log_exp,mainCoeff,Function.comp_def,
    unknown,wScale,vScale,lowerSource] using hh


theorem MeasuredAt.derivative (h : MeasuredAt W₀ f X z)
    (h₁ : (X z).1 = 1) (h₂ : (X z).2.1 = R z - 1)
    (hd : DifferentiableAt ℝ (unknown σ W₀) z) :
    fderiv ℝ (unknown σ W₀) z (X z) =
      mainCoeff σ f R z * unknown σ W₀ z + lowerSource σ f z := by
  let ray : ℝ → Chart := fun t => z + t • X z
  have h₀ : ray 0 = z := by simp [ray]
  have hr : HasDerivAt ray (X (ray 0)) 0 := by
    rw [h₀]
    simpa [ray] using (((hasDerivAt_id' (0:ℝ)).smul_const (X z)).const_add z)
  rw [← h₀] at h h₁ h₂ hd ⊢
  exact (hd.hasFDerivAt.comp_hasDerivAt _ hr).unique (h.weighted hr h₁ h₂)

theorem bianchi_row {n : ℕ}
    (hv : ContDiffAt ℝ n X z) (hc : ContDiffAt ℝ n (mainCoeff σ f R) z)
    (hf : ContDiffAt ℝ n (lowerSource σ f) z)
    (hu : ContDiffAt ℝ (n+1 : ℕ) (unknown σ W₀) z)
    (h : ∀ᶠ y in 𝓝 z, MeasuredAt W₀ f X y ∧ (X y).1 = 1 ∧ (X y).2.1 = R y - 1) :
    Row n X (mainCoeff σ f R) (lowerSource σ f) (unknown σ W₀) z := by
  refine ⟨hv,hc,hf,hu,?_⟩
  filter_upwards [h,hu.eventually (by simp)] with y hy hdy
  exact hy.1.derivative hy.2.1 hy.2.2 (hdy.differentiableAt (by simp))

end Vacuum.Extreme
