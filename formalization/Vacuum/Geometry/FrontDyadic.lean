module

public import Vacuum.Geometry.AngularRescale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform high bound on the moving origin, from the actual clock
of each joined dyadic shell. The initial size enters once, and pure
time words are estimated inside each individual shell. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open MeasureTheory Filter Set Calc Shell Complex
open scoped Topology

def ShiftSeam (f g : Vec → ℝ) : Prop :=
  ∀ z ∈ disk, ∀ᶠ y in 𝓝 z, g (place 0 1 y) = f (place 0 2 y) / 2

variable {n N : ℕ} {a b A B e D : ℝ}

theorem shift_seam {f g : Vec → ℝ} (h : ShiftSeam f g)
    (hf : FrontSmooth n (liftReal f)) (hg : FrontSmooth n (liftReal g)) :
    slice 0 1 (cutSq n (liftReal g)) = (1/4) * slice 0 2 (cutSq n (liftReal f)) := by
  have hh : ScaledCut (liftReal g) (liftReal f) (1/2) 1 2 := by
    intro z hz
    filter_upwards [h z hz] with y hy
    unfold liftReal
    rw [hy,ofReal_div,ofReal_ofNat]
    ring
  have hi : (1:ℝ) ∈ doubled := by constructor <;> norm_num
  have ho : (2:ℝ) ∈ doubled := by constructor <;> norm_num
  rw [hh.square (hg _ hi) (hf _ ho)]
  norm_num [normSq_apply]

theorem ShiftBound.mono {f : Vec → ℝ} (h : ShiftBound n f D) (hle : D ≤ A) :
    ShiftBound n f A :=
  ⟨fun _ hv => (h.angular _ hv).trans hle,h.full.trans hle⟩

theorem StepBudget.front_shift {M : Lorentz} {E : Tetrad} {f : Vec → ℝ} {z : Slopes}
    (h : StepBudget n M E f z (RatioBand.strip a b) e B) (hs : (0:ℝ) ∈ Icc a b) :
    FrontSmooth (n+1) (liftReal f) :=
  fun v hv y hy => (h.tilted _ (RatioBand.tile hv
    (show (0:ℝ)/v ∈ Icc a b by rwa [zero_div]) y hy)).lifted

theorem dyadic_shift {M : ℕ → Lorentz} {E : ℕ → Tetrad} {f : ℕ → Vec → ℝ} {z : ℕ → Slopes}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hs : (0:ℝ) ∈ Icc a b)
    (h : ∀ i ≤ N, StepBudget n (M i) (E i) (f i) (z i) (RatioBand.strip a b) e B)
    (he : ∀ i ≤ N, ClockGain n (M i) (E i) (f i) (z i) (RatioBand.strip a b) A)
    (hi : slice 0 1 (cutSq n (liftReal (f 0))) ≤ D)
    (hj : ∀ i < N, ShiftSeam (f i) (f (i+1))) :
    ∀ i ≤ N, ShiftBound n (f i) (2*D+2*incrementCost n*A) := by
  have hh := mul_nonneg (incrementCost_nonneg n) hA
  intro i
  induction i with
  | zero =>
    intro h0
    exact ((he _ h0).shift (h _ h0) hs).mono (by linarith only [hi,hh])
  | succ i ih =>
    intro hi'
    have ht := (ih (by omega)).angular 2 (by constructor <;> norm_num)
    have hf (j : ℕ) (hy : j ≤ N) := ((h j hy).front_shift hs).lower (Nat.le_succ n)
    have hu := shift_seam (hj i hi') (hf i (by omega)) (hf _ hi')
    apply ((he _ hi').shift (h _ hi') hs).mono
    linarith only [ht,hu,hD]

end Vacuum.Geometry.Spin.Spherical.Round
