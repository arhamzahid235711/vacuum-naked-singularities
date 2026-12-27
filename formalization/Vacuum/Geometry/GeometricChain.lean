module

public import Vacuum.Geometry.PhysicalSeam
public import Vacuum.Geometry.LaunchFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A finite chain of evolved geometric annuli. The initial clock
bounds are derived from the smooth core and the seams are metric and
frame equalities only. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell

structure GeometricChain (n N : ℕ) (c B η : ℝ) (H J : ℕ → Side) : Prop where
  core : First n (H 0).M (H 0).E (H 0).f (H 0).z c η
  other : First n (J 0).M (J 0).E (J 0).f (J 0).z c η
  step : ∀ i ≤ N, SignedStep n (-c) (1/5) B η (H i) (J i)
  seam : ∀ i < N, Seam (-c) (1/5) (H i) (H (i+1))
  second : ∀ i < N, Seam (-c) (1/5) (J i) (J (i+1))

namespace GeometricChain

variable {n N : ℕ} {c B η : ℝ} {H J : ℕ → Side} (g : GeometricChain n N c B η H J)
include g

theorem reverse : GeometricChain n N c B η J H :=
  ⟨g.other,g.core,fun i hi => (g.step i hi).reverse,g.second,g.seam⟩

theorem flux {i : ℕ} (hi : i < N) {s : ℝ} (hs : s ≤ 1/5) (C : Cutoff) :
    topFlux (H (i+1)) (J (i+1)) n C (-c) s 1 = topFlux (H i) (J i) n C (-c) s 2 := by
  have h := (g.step i hi.le).left.charts
  have l := (g.step (i+1) hi).left.charts
  exact congrArg₂ (· + ·) ((g.seam i hi).flux h.front l.front hs C)
    ((g.second i hi).flux h.back l.back hs C)

theorem scale_pos (i : ℕ) (hi : i ≤ N) (C : Cutoff) {s t : ℝ}
    (hl : -c ≤ s) (hs : s ≤ 1/5) (ht : t ∈ doubled) :
    0 ≤ topFlux (H i) (J i) n C (-c) s t :=
  (g.step i hi).top_pos ht hl hs C

end GeometricChain

theorem first_top (n : ℕ) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ {N c B η H J},
      GeometricChain n N c B η H J → η ≤ δ → ∀ C : Cutoff, ∀ {s}, -c ≤ s → s ≤ 1/5 →
      ∀ t ∈ doubled, topFlux (H 0) (J 0) n C (-c) s t ≤ K*η^2 := by
  obtain ⟨δ,K,hδ,hK,hk⟩ := first_flux n
  refine ⟨δ,K+K,hδ,by positivity,?_⟩
  intro N c B η H J g he C s hs ht t hv
  have h := g.step 0 (Nat.zero_le _)
  have ha := (hk g.core g.other he h.left.charts C le_rfl ht hs).1 t hv
  have hb := (hk g.other g.core he h.right.charts C le_rfl ht hs).1 t hv
  rw [clock_face] at ha hb
  rw [add_mul]
  exact add_le_add ha hb

end Vacuum.Geometry.Spin.Spherical.Launch
