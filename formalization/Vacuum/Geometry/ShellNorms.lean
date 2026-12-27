module

public import Vacuum.Geometry.LowCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The squared forms of (7)–(10). The measure is allowed to be the
physical volume restricted to any measured subregion of the shell.
The bounds on F and G are actual mixed integrals on coordinate
space. Their values need only dominate the fields on the subregion.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory Filter Set Shell

structure ShellNorms (n : ℕ) (M : Lorentz) (E : Tetrad) (ν : Measure Vec)
    (K : Set Vec) (D ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  small : ε ≤ 1/32768
  region : ∀ᵐ x ∂ν, x ∈ K
  volume_le : ν ≤ ENNReal.ofReal D • volume
  curvature : Integrable (curvatureSum n (W M E)) ν
  curvature_le : (∫ x, curvatureSum n (W M E) x ∂ν) ≤ ε^2
  correction : Integrable (derivativeInput n M E) ν
  correction_le : (∫ x, derivativeInput n M E x ∂ν) ≤ ε^4
  mixed : ∃ G F, MixedHigh G (ε^2) ∧ MixedLow F (ε^2) ∧ ∀ᵐ x ∂ν, LowAt n M E x G F ε

def majorantFactor (B D : ℝ) := (1+B^2) * (1+D*(1+4*kernelMass)) + B^2

theorem majorantFactor_nonneg (B : ℝ) {D : ℝ} (hD : 0 ≤ D) : 0 ≤ majorantFactor B D := by
  have h := kernelMass_nonneg
  unfold majorantFactor
  positivity

variable {x : Vec} {n : ℕ} {M : Lorentz} {E : Tetrad} {ν : Measure Vec} {K : Set Vec}
    {D ε : ℝ} {G : Vec → ℝ} {F : ℝ → ℝ → ℝ}

theorem ShellNorms.majorant_le (h : ShellNorms n M E ν K D ε) (hD : 0 ≤ D)
    (hg : MixedHigh G (ε^2)) (hf : MixedLow F (ε^2)) (B : ℝ) :
    Integrable (majorant n B ε M E G F) ν ∧
      (∫ x, majorant n B ε M E G F x ∂ν) ≤ majorantFactor B D * ε^4 := by
  obtain ⟨hm,hp⟩ := mixed_volume h.volume_le hD hg hf.enlarge
  have hc := h.curvature.const_mul (ε^2)
  have ht := (hc.add hm).const_mul (1+B^2)
  have hu := h.correction.const_mul (B^2)
  refine ⟨ht.add hu,?_⟩
  simp only [Pi.add_apply] at ht
  unfold majorant
  rw [integral_add ht hu,integral_const_mul,integral_const_mul,integral_add hc hm,integral_const_mul]
  have hh := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h.curvature_le (sq_nonneg ε)) hp)
    (show 0 ≤ 1+B^2 by positivity)
  exact (add_le_add hh (mul_le_mul_of_nonneg_left h.correction_le (sq_nonneg B))).trans_eq
    (by unfold majorantFactor; ring)

theorem cutoff_bound (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ B : ℝ, 2 ≤ B ∧ ∀ x ∈ K, |speed x| ≤ B/2-1 := by
  have hs : ContinuousOn speed K :=
    fun _ hx => (speed_regular (hk hx).1 0).continuousAt.continuousWithinAt
  obtain ⟨T,hT⟩ := hc.exists_bound_of_continuousOn hs
  refine ⟨2*(1+|T|),by linarith [abs_nonneg T],fun x hx => ?_⟩
  rw [show 2*(1+|T|)/2-1 = |T| by ring]
  exact (hT x hx).trans (le_abs_self T)

theorem LowAt.geometry (hs : LowAt n M E x G F ε)
    (hn : 0 ≤ ε) (he : ε ≤ 1/32768)
    {B : ℝ} (hb : 2 ≤ B) (hr : |speed x| ≤ B/2-1) :
    SmallGeometry M E (coord 0) (coord 1) x (polar x) (2*ε) ∧
      2*ε ≤ 1/16384 ∧ 2*ε ≤ B ∧ AngularBound E x B ∧
      geometrySum (low n) M E x ≤ 1 := by
  have hg : GeometrySmall (low n) M E x ε := ⟨hs.point.annulus,hn,hs.geom⟩
  have hu : ε ≤ 1 := by linarith
  have ha := hg.angular hu hr
  rw [show 2*(1+(B/2-1)) = B by ring] at ha
  have hl := hs.geom.trans (show ε^2 ≤ 1 by nlinarith)
  exact ⟨hg.close,by linarith,by linarith,ha,hl⟩

end Vacuum.Geometry.Spin.Spherical.Calc
