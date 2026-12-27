module

public import Vacuum.Geometry.CollarLongitudinal
import Mathlib.Tactic.Ring

/-! The one extra differentiated trace on the outer principal cut.
The only slope paid in differentiating the raw trace is D_A f. Neither
D^{n+1} z nor a pure D₁^{n+1} f enters the estimate. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Round Complex
open scoped Topology

variable {f : Vec → ℝ} {z : Slopes} {x : Vec} {i : Slot} {n : ℕ}

theorem D_shift (hf : DifferentiableAt ℝ f x) (a : Vec) :
    D a (shiftMap f) x = a + D a f x • axis 0 := by
  unfold shiftMap
  erw [D_add a differentiableAt_id (hf.fun_smul (differentiableAt_const (axis 0))),
    D_smul _ hf (differentiableAt_const (axis 0)),D_id,D_const,smul_zero,zero_add]

theorem pull_du {F : Scalar} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ F (shiftMap f x)) (hi : Horizontal i) :
    du i (F ∘ shiftMap f) x =
      D (axis i) F (shiftMap f x) + ↑(D (axis i) f x) * D (axis 0) F (shiftMap f x) := by
  have he : conormal i x = axis i := by
    rcases hi with rfl|rfl <;> simp [conormal]
  have hh : DifferentiableAt ℝ (shiftMap f) x :=
    differentiableAt_id.add (hf.smul (differentiableAt_const (axis 0)))
  rw [du,he,D_comp _ hg hh,D_shift hf]
  simp [D,real_smul]

namespace CollarPoint

theorem first_angle (n : ℕ) (hi : Horizontal i) :
    RTame (ledger n) false (fun p => D (axis i) p.f) := by
  have hg : Tame (ledger n) n 0 false (fun p => du i (liftReal p.f)) := by
    apply input (fun p => (du_reg p.tilt.lifted i).of_le (Nat.cast_le.mpr (by omega)))
    intro p k
    exact ((angularSum_ge hi _ _ _).trans
      (le_add_of_nonneg_left (sumSq_nonneg ..))).trans (le_add_of_nonneg_right (sumSq_nonneg ..))
  apply Tame.congr hg
  intro p
  filter_upwards [p.tilt.steady] with y hy
  exact (du_real (hy.regular.differentiableAt (by simp)) hi).symm

theorem trace_pair (n : ℕ) :
    Close (Trial.base (n+3)) (n+1) (fun p => incomingTrace p.M p.E)
      (fun _ => incomingTrace spacetime field) := by
  have he := RClose.add (Trial.rotation (show n+1+1 ≤ n+3 by omega) 2 0 2)
    (Trial.rotation (show n+1+1 ≤ n+3 by omega) 3 0 3)
  unfold incomingTrace trN
  simp only [div_eq_mul_inv]
  exact Close.mul he (Close.const _ _ _)

theorem trace_identity (p : CollarPoint n) :
    deltaTrace p.M p.E p.f =ᶠ[𝓝 p.x]
      (incomingTrace p.N p.Y ∘ shiftMap p.f) -
      (incomingTrace spacetime field ∘ shiftMap p.f) := by
  filter_upwards [p.gauge,p.raw_near] with x hx hr
  rw [deltaTrace,Pi.sub_apply,Pi.sub_apply,hx.trace,← PolarModel.trace hr]
  rfl

theorem delta_trace (n : ℕ) :
    Tame (ledger n) n 0 true (fun p => deltaTrace p.M p.E p.f) :=
  Tame.congr (raw_error ((trace_pair n).of_le (Nat.le_succ _))) trace_identity

theorem delta_angle (n : ℕ) (hi : Horizontal i) :
    Tame (ledger n) n 0 true (fun p => du i (deltaTrace p.M p.E p.f)) := by
  have h (j : Slot) := raw_error ((trace_pair n).der j)
  apply Tame.congr <| (h i).add (Tame.mul (first_angle n hi) (h 0) le_rfl)
  intro p
  have h₀ := p.overlap.iso.smooth.continuousAt
  have h₁ := (trace_pair n).first p.rawTrial
  have h₂ := (trace_pair n).second p.rawTrial
  have h₃ : ∀ᶠ y in 𝓝 p.x, ContDiffAt ℝ (↑(n+1:ℕ))
      (incomingTrace p.N p.Y) (shiftMap p.f y) := h₀.eventually (h₁.eventually (by simp))
  have h₄ : ∀ᶠ y in 𝓝 p.x, ContDiffAt ℝ (↑(n+1:ℕ))
      (incomingTrace spacetime field) (shiftMap p.f y) := h₀.eventually (h₂.eventually (by simp))
  filter_upwards [eventually_eventually_nhds.mpr p.trace_identity,p.tilt.steady,h₃,h₄]
    with x hx hf hr hs
  have hd := hf.regular.differentiableAt (by simp)
  have ht : DifferentiableAt ℝ (shiftMap p.f) x := differentiableAt_id.add
    (hd.smul (differentiableAt_const (axis 0)))
  have hj := hr.differentiableAt (by simp)
  have hk := hs.differentiableAt (by simp)
  erw [du,D_congr hx,D_sub _ (hj.comp x ht) (hk.comp x ht)]
  change du i (incomingTrace p.N p.Y ∘ shiftMap p.f) x -
    du i (incomingTrace spacetime field ∘ shiftMap p.f) x = _
  rw [pull_du hd hj hi,pull_du hd hk hi]
  change _ = D (axis i) (incomingTrace p.N p.Y) (shiftMap p.f x) -
    D (axis i) (incomingTrace spacetime field) (shiftMap p.f x) +
    ↑(D (axis i) p.f x) * (D (axis 0) (incomingTrace p.N p.Y) (shiftMap p.f x) -
    D (axis 0) (incomingTrace spacetime field) (shiftMap p.f x))
  ring

end CollarPoint
end Vacuum.Geometry.Spin.Spherical.Launch
