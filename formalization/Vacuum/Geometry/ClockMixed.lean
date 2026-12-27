module

public import Vacuum.Geometry.FixedClock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Full annular control of the mixed quantity in (D), independently
of the number and spacing of the shells. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc MeasureTheory Filter Set Complex
open scoped Topology

variable {M : Lorentz} {E : Tetrad} {f : Vec → ℝ} {z : Slopes}
    {S K : Set Vec} {n : ℕ} {e B A c : ℝ} {x : Vec}

theorem clock_regular (h : StepBudget n M E f z S e B) (hx : x ∈ S) :
    ContDiffAt ℝ n (clockPlus E f z) x ∧ ContDiffAt ℝ n (deltaCoord E f z 0) x ∧
    ContDiffAt ℝ n (liftReal (kappa M E)) x := by
  refine ⟨(((h.shift_domain 0).smooth _ hx).of_le
    (Nat.cast_le.mpr (Nat.le_succ _))).add (h.tilted x hx).clock_reg,
    (h.drift_domain.smooth _ hx).of_le (Nat.cast_le.mpr (Nat.le_succ _)),?_⟩
  rw [tilt_kappa M E f z]
  exact (ofRealCLM.contDiff.contDiffAt.comp _
    (reCLM.contDiff.contDiffAt.comp _ (((h.long_domain.smooth _ hx).of_le
      (Nat.cast_le.mpr (Nat.le_succ _))).add (h.tilted x hx).boost_reg))).neg

theorem clock_continuous (h : StepBudget n M E f z S e B) (hx : x ∈ S) :
    ContinuousAt (clockSize n M E f z) x :=
  have ht := clock_regular h hx
  ((sumSq_cont ht.1).add (sumSq_cont ht.2.1)).add (sumSq_cont ht.2.2)

theorem clock_mixed (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) (hp : 0 < c) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ {M E f z S e B A}, S ⊆ K →
      Reached S c → StepBudget n M E f z S e B →
      FrameGain n M E f z S A → B^2 ≤ η →
      Attains S (clockSize n M E f z) (5*A+C*B^4) := by
  obtain ⟨η,D,hη,hD,hd⟩ := quadratic_terms n hc hk
  refine ⟨η,2*D*c⁻¹,hη,by positivity,?_⟩
  intro M E f z S e B A hs hr h hg hb
  have ha := ((hg.shift 0).add hg.long).scale (by norm_num : (0:ℝ) ≤ 2)
  have ht := (h.tilt_mixed hr hp).scale (sq_nonneg B)
  have hu := ((ht.scale hD).lower (hd hs h hb)).scale (by norm_num : (0:ℝ) ≤ 2)
  have hv := (ha.add (hg.coord 0)).add hu
  apply Attains.mono _ (show 2*(A+A)+A+2*(D*(B^2*(c⁻¹*B^2))) ≤ 5*A+(2*D*c⁻¹)*B^4
    by exact le_of_eq (by ring))
  apply hv.lower
  filter_upwards [ae_restrict_mem h.compact.measurableSet] with x hx
  exact clock_upper (h.tilted x hx)
    (((h.shift_domain 0).smooth _ hx).of_le (Nat.cast_le.mpr (Nat.le_succ _)))
    ((h.long_domain.smooth _ hx).of_le (Nat.cast_le.mpr (Nat.le_succ _)))

theorem nonaffinity_mixed (h : Attains S (clockSize n M E f z) A) :
    Attains S (sumSq n (liftReal (kappa M E))) A :=
  h.lower (Eventually.of_forall fun _ =>
    le_add_of_nonneg_left (add_nonneg (sumSq_nonneg ..) (sumSq_nonneg ..)))

end Vacuum.Geometry.Spin.Spherical.Round
