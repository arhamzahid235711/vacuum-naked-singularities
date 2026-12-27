module

public import Vacuum.Geometry.AnnularFaces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Restriction of the smooth signed bootstrap to a cut at or after
the front. The two high measurements not expressed as mixed norms are
integrals of nonnegative functions. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell

variable {M N : Lorentz} {E F : Tetrad} {a b c t B η : ℝ} {n : ℕ}
  {f : Vec → ℝ} {z : Slopes}

structure Moving (n : ℕ) (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes)
    (a b B : ℝ) : Prop extends StepBudget n M E f z (RatioBand.strip a b) B B where
  outgoing : Attains (RatioBand.strip a b) (angularSum n (Cbar M E)) (B^2)
  front : ∀ x ∈ RatioBand.strip a b, x 0 = 0 → FrontAt M E x

theorem first_moving (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M E f z c η B}, First n M E f z c η → C*η ≤ B → B ≤ 1 →
      Moving n M E f z (-c) (1/5) B := by
  obtain ⟨C,hC,hc⟩ := first_measurements n
  refine ⟨C,hC,?_⟩
  intro M E f z c η B h he hb
  obtain ⟨hg,hh⟩ := hc h he hb
  exact ⟨hh,hg.2.2.2,h.front⟩

theorem tighten {S T : Set Vec} {H : Vec → ℝ} {A : ℝ} (h : Attains S H A)
    (ht : T ⊆ S) : Attains T H A := by
  obtain ⟨G,hg,hu⟩ := h
  exact ⟨G,hg,ae_restrict_of_ae_restrict_of_subset ht hu⟩

theorem narrower (ha : a ≤ c) (hb : t ≤ b) : RatioBand.strip c t ⊆ RatioBand.strip a b :=
  fun _ hx => by
    obtain ⟨hv,hs,hz⟩ := RatioBand.strip_iff.mp hx
    exact RatioBand.strip_iff.mpr ⟨hv,Icc_subset_Icc ha hb hs,hz⟩

namespace Moving

variable (h : Moving n M E f z a b B)
include h

theorem positive : 0 ≤ᵐ[volume.restrict (RatioBand.strip a b)] curvatureSum n (W M E) :=
  h.toRayBudget.regular.mono fun _ hx => curvatureSum_nonneg _ _ hx.2.1.annulus

theorem mass_nonneg (ha : a ≤ c) (hb : t ≤ b) : 0 ≤ annularMass n c t M E :=
  integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset (narrower ha hb) h.positive)

theorem measured (ha : a ≤ c) (hb : t ≤ b) : highMeasurements n c t B M E := by
  have hs := narrower ha hb
  have hi : IntegrableOn (angularSum n (Bm M E)) (RatioBand.strip a b) :=
    ContinuousOn.integrableOn_compact h.compact
      (fun _ hx => (angular_cont ((h.reserve hx).entry_regular .Bm)).continuousWithinAt)
  have hm : ∀ᵐ x ∂volume, x ∈ RatioBand.strip c t → x ∈ RatioBand.strip a b :=
    Eventually.of_forall (fun _ hx => hs hx)
  refine ⟨(setIntegral_mono_set h.curvature h.positive hm).trans h.curvature_le,?_,
    tighten h.geom hs,tighten h.outgoing hs⟩
  apply (setIntegral_mono_set hi (Eventually.of_forall fun _ => angularSum_nonneg ..) hm).trans
  apply le_trans _ h.angular
  exact integral_mono_ae hi h.angular_finite
    (Eventually.of_forall fun _ => le_add_of_nonneg_left (angularSum_nonneg ..))

theorem reduced {e : ℝ} (hc : annularMass n a b M E ≤ e^2) :
    StepBudget n M E f z (RatioBand.strip a b) e B :=
  ⟨⟨h.toSmoothPiece,h.time,h.vacuum,h.fixed,h.small,h.curvature,hc,h.low_geom,h.geom⟩,
    h.higher,h.tilt_reserve,h.low_tilt,h.tilt,h.angular⟩

end Moving
end Vacuum.Geometry.Spin.Spherical.Launch
