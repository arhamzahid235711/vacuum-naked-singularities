module

public import Vacuum.Geometry.LaunchFaces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The initial incoming face and every signed constant-ratio cut on the
first annulus. The upper bound is quadratic in the ordinary launch size,
with constants uniform in the normalized intervals, both stereographic
partition pieces, the cutoff, and the actual repair radius. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Complex Round MeasureTheory Shell
open scoped Topology ContDiff

variable {M N : Lorentz} {E F : Tetrad} {f g : Vec → ℝ} {z w : Slopes}
  {n : ℕ} {e c A a b t : ℝ} {i : Slot} {x : Vec}

theorem first_window (n : ℕ) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ {M E N F f g z w c e},
      First n M E f z c e → First n N F g w c e → e ≤ δ →
      Window n M N E F (-c) (1/5) → ∀ x ∈ window (-c) (1/5), x 0 ≠ 0 →
      ∀ C : Cutoff, faceValue n C M E (coord 1) x ≤ K*e^2 ∧
        ∀ t ∈ Icc (-1:ℝ) (1/3), faceValue n C M E (sloped t) x ≤ K*e^2 := by
  obtain ⟨δ,K,hδ,hK,hk⟩ := first_boundary n
  obtain ⟨D,hD,hd⟩ := collar_jacobian
  refine ⟨δ,D*K,hδ,mul_nonneg (zero_le_one.trans hD) hK,?_⟩
  intro M E N F f g z w c e h l he hw x hx h₀ C
  have hm : ∀ {τ : Covec}, axialCovector τ →
      (x ∈ first c → M.volumeDensity x * τ (hierarchy n C M E x) ≤ K*e^2) →
      (changeChart x ∈ first c → N.volumeDensity (changeChart x) *
        τ (hierarchy n C N F (changeChart x)) ≤ K*e^2) →
      faceValue n C M E τ x ≤ D*K*e^2 := by
    intro τ ht hp hq
    rw [mul_assoc]
    exact cover_bound ht hD hd hw h.band.first h.band.last C (by positivity) hx
      (fun hs => hp ((window_square _ _).subset ⟨hs,hx⟩)) hq
  have hc : changeChart x 0 ≠ 0 := by rwa [change_u]
  refine ⟨hm axial_one (fun hs => (hk h he x hs h₀ C).1)
    (fun hs => (hk l he _ hs hc C).1),?_⟩
  intro t ht
  apply hm (axial_slope t)
  · intro hs
    exact (mul_le_mul_of_nonneg_left (le_abs_self _)
      (M.volume_pos (h.regular _ hs).here.inside).le).trans ((hk h he x hs h₀ C).2 t ht)
  intro hs
  exact (mul_le_mul_of_nonneg_left (le_abs_self _)
    (N.volume_pos (l.regular _ hs).here.inside).le).trans ((hk l he _ hs hc C).2 t ht)

theorem first_flux (n : ℕ) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ {M E N F f g z w c e},
      First n M E f z c e → First n N F g w c e → e ≤ δ →
      Window n M N E F (-c) (1/5) → ∀ C : Cutoff, ∀ {a b}, -c ≤ a → b ≤ 1/5 → a ≤ b →
      (∀ t ∈ doubled, Wedge.ratio.face M (localize (hierarchy n C M E))
        (Round.base a) (top b) 1 t ≤ K*e^2) ∧
      (∀ t ∈ Icc a b, t ≠ 0 → Wedge.ratio.face M (localize (hierarchy n C M E))
        (Round.base a) (top b) 0 t ≤ K*e^2) := by
  obtain ⟨δ,K,hδ,hK,hk⟩ := first_window n
  have hv := area_nonneg
  refine ⟨δ,2*surfaceArea*K,hδ,by positivity,?_⟩
  intro M E N F f g z w c e h l he hw C a b ha hb hab
  have h₁ := h.band.first.trans ha
  have h₂ := hb.trans h.band.last
  have hr := part hw ha hb hab
  have hp : 0 ≤ K*e^2 := by positivity
  have hh (x : Vec) (hx : x ∈ window a b) (hu : x 0 ≠ 0) :=
    hk h l he hw x (window_mono ha hb hx) hu C
  constructor
  · intro t ht
    rw [face_null,mul_assoc,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hv hp))
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans ht.1)
    apply face_bound hr.front ht h₁ h₂ C _ hp
    filter_upwards [ae_restrict_mem (face_compact _ _ _).measurableSet,
      ae_restrict_of_ae (null_away (zero_lt_one.trans_le ht.1))] with y hy hy'
    exact (hh _ (face_mem ht hy) hy').1
  intro t ht ht'
  rw [face_ratio,mul_assoc,mul_assoc]
  apply le_trans _ (le_mul_of_one_le_left (mul_nonneg hv hp) (by norm_num))
  apply face_bound hr.front ht h₁ h₂ C _ hp
  filter_upwards [ae_restrict_mem (face_compact _ _ _).measurableSet,
    face_off hr.range ht'] with y hy hy'
  exact (hh _ (face_mem ht hy) hy').2 t ⟨h₁.trans ht.1,ht.2.trans h₂⟩

end Vacuum.Geometry.Spin.Spherical.Launch
