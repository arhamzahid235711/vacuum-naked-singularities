module

public import Vacuum.Geometry.RayControl
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Application on a compact piece of a normalized shell. The high
geometry bootstrap and its pointwise low companion have size B.
The curvature has the separate, improved size e. Only the stated
volume and angular mixed norms are needed.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory Set Filter Shell
open scoped Topology

variable {M : Lorentz} {E : Tetrad} {n : ℕ} {S : Set Vec} {e B A L p : ℝ} {F : Vec → ℝ}

theorem Attains.mono (h : Attains S F A) (hle : A ≤ L) : Attains S F L := by
  obtain ⟨G,hg,hf⟩ := h
  obtain ⟨H,hi,hm,hv⟩ := hg.slices
  exact ⟨G,⟨hg.measurable,hg.nonneg,H,hi,hm.trans hle,hv⟩,hf⟩

theorem kernel_low : MixedLow (fun _ => kernel) kernelMass :=
  ⟨kernel_measurable.comp measurable_snd,fun _ => kernel_nonneg,kernelMass_nonneg,
    Eventually.of_forall fun _ => ⟨kernel_finite,le_rfl⟩⟩

theorem MixedHigh.kernel {G : Vec → ℝ} (h : MixedHigh G A) (S : Set Vec) :
    IntegrableOn (fun x => G x * kernel (x 0)) S ∧
    (∫ x in S, G x * kernel (x 0)) ≤ A * kernelMass := by
  obtain ⟨hi,he⟩ := mixed_integral h kernel_low
  exact ⟨hi.integrableOn,(integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun x => mul_nonneg (h.nonneg x) (kernel_nonneg _)) hi).trans he⟩

structure RayBudget (n : ℕ) (M : Lorentz) (E : Tetrad) (S : Set Vec)
    (e B : ℝ) : Prop extends SmoothPiece M E n S where
  time : ∀ x ∈ S, x 1 ≤ 2
  vacuum : M.IsVacuum
  fixed : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, E 0 y = axis 0
  small : B^2 ≤ 1
  curvature : IntegrableOn (curvatureSum n (W M E)) S
  curvature_le : (∫ x in S, curvatureSum n (W M E) x) ≤ e^2
  low_geom : ∀ᵐ x ∂volume.restrict S, geometrySum (low n) M E x ≤ B^2
  geom : Attains S (geometrySum n M E) (B^2)

namespace RayBudget

variable (h : RayBudget n M E S e B)
include h

theorem domain (i : Entry) : RayDomain n S (connectionField M E i) :=
  h.entry_domain h.time i

theorem regular : ∀ᵐ x ∂volume.restrict S,
    x ∈ S ∧ ClassicalAt M E n x ∧ geometrySum (low n) M E x ≤ B^2 := by
  have he : ∀ᵐ x : Vec, x 0 ≠ 0 := by
    rw [volume_pi]
    exact Measure.ae_eval_ne _ _ _
  filter_upwards [ae_restrict_mem h.compact.measurableSet,ae_restrict_of_ae he,h.low_geom]
    with x hx hu hl
  exact ⟨hx,⟨h.chart _ hx,(h.domain .Bm).annulus x hx hu,h.vacuum,h.high _ hx,
    h.frame_high _ hx,h.fixed _ hx⟩,hl⟩

theorem weighted (hf : Attains S F A) (hn : ∀ x, 0 ≤ F x)
    (hi : IntegrableOn (fun x => mag p x * F x) S) (hp : -(5/6) ≤ p) :
    (∫ x in S, mag p x * F x) ≤ 2 * (A * kernelMass) := by
  obtain ⟨G,hg,ha⟩ := hf
  obtain ⟨hu,hv⟩ := hg.kernel S
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2))
  rw [← integral_const_mul]
  apply integral_mono_ae hi (hu.const_mul 2)
  filter_upwards [h.regular,ha] with x hx hh
  rw [mul_comm (G x),← mul_assoc]
  exact mul_le_mul ((mag_anti hx.2.1.annulus hp).trans hx.2.1.annulus.kernel_le) hh
    (hn x) (mul_nonneg (by norm_num) (kernel_nonneg _))

theorem weighted_entry (i : Entry) (hp : -(5/6) ≤ p)
    (hf : Attains S (sumSq n (connectionField M E i)) A) :
    (∫ x in S, weightedSum n p (connectionField M E i) x) ≤ 2 * (A * kernelMass) :=
  h.weighted hf (fun _ => sumSq_nonneg ..)
    ((compact_mag h.compact (h.domain i).patch_mem (by linarith : -1 < p)).mul_continuousOn
      (h.domain i).sum_cont h.compact) hp

end RayBudget

end Vacuum.Geometry.Spin.Spherical.Calc
