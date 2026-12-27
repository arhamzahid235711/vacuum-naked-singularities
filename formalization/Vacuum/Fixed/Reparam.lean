module

public import Vacuum.Fixed.AngularSolutions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Estimates for a moving height coordinate

In the even scalar sector the quantity transported at top order is
the square of the inverse height. This representation needs only
the quadrupole as a high-order test of the inverse coordinate.
-/

@[expose] public section
noncomputable section
open Real Set
namespace Vacuum.Fixed.Zonal.Change

structure Axis (k : ℕ) where
  F : ℝ → ℝ
  d : ℝ
  small : d ≤ 1
  cont : ContinuousOn F heights
  maps : MapsTo F heights heights
  regular : ∀ t ∈ strip, DifferentiableAt ℝ F t
  odd : Reflects (-1) F
  motion : ∀ t ∈ heights, |F t-t| ≤ d
  square : Estimate k (fun t => F t^2-t^2) d

variable {k : ℕ}
theorem Axis.nonneg (a : Axis k) : 0 ≤ a.d := a.square.nonneg

def origin (k : ℕ) : Axis k where
  F t := t
  d := 0
  small := zero_le_one
  cont := continuousOn_id
  maps := mapsTo_id _
  regular := fun _ _ => differentiableAt_id
  odd := fun t _ => by ring
  motion := fun t _ => by simp
  square := by simpa using Estimate.zero k

abbrev Fields (k : ℕ) := Axis k → ℝ → ℝ

def along (k : ℕ) (f : ℝ → ℝ) : Fields k := fun a t => f (a.F t)
def fixed (k : ℕ) (f : ℝ → ℝ) : Fields k := fun _ => f
def diffBase (u : Fields k) : Fields k := fun a t => u a t-u (origin k) t
def even (u : Fields k) := ∀ a, Invariant (u a)
def Derivative (u v : Fields k) := ∀ a t, t ∈ strip → HasDerivAt (u a) (v a t) t

structure Uniform (u : Fields k) : Prop where
  cont : ∀ a, ContinuousOn (u a) heights
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ a t, t ∈ heights → |u a t| ≤ C
  small : ∃ C : ℝ, 0 ≤ C ∧ ∀ a t, t ∈ heights → |diffBase u a t| ≤ C * a.d

theorem bounded {f : ℝ → ℝ} (hc : ContinuousOn f heights) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ heights, |f t| ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro t ht
  rw [← Real.norm_eq_abs]
  exact (hC t ht).trans (le_abs_self _)

namespace Uniform
variable {u v : Fields k}

theorem const {f : ℝ → ℝ} (k : ℕ) (hc : ContinuousOn f heights) : Uniform (fixed k f) := by
  obtain ⟨C,hC,h⟩ := bounded hc
  refine ⟨fun _ => hc,⟨C,hC,fun _ => h⟩,0,le_rfl,?_⟩
  intro a t _
  simp [fixed,diffBase]

theorem add (h : Uniform u) (g : Uniform v) :
    Uniform (fun a t => u a t+v a t) := by
  refine ⟨fun a => (h.cont a).add (g.cont a),?_,?_⟩
  · obtain ⟨A,ha,h₁⟩ := h.bound
    obtain ⟨B,hb,h₂⟩ := g.bound
    exact ⟨A+B,add_nonneg ha hb,fun a t ht => (abs_add_le _ _).trans
      (add_le_add (h₁ a t ht) (h₂ a t ht))⟩
  obtain ⟨A,ha,h₁⟩ := h.small
  obtain ⟨B,hb,h₂⟩ := g.small
  refine ⟨A+B,add_nonneg ha hb,?_⟩
  intro a t ht
  dsimp only [diffBase]
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h₁ a t ht) (h₂ a t ht))

theorem mul (h : Uniform u) (g : Uniform v) :
    Uniform (fun a t => u a t*v a t) := by
  obtain ⟨A,ha,h₁⟩ := h.bound
  obtain ⟨B,hb,h₂⟩ := g.bound
  obtain ⟨C,hc,h₃⟩ := h.small
  obtain ⟨D,hd,h₄⟩ := g.small
  refine ⟨fun a => (h.cont a).mul (g.cont a),⟨A*B,mul_nonneg ha hb,?_⟩,C*B+A*D,by positivity,?_⟩
  · intro a t ht
    rw [abs_mul]
    exact mul_le_mul (h₁ a t ht) (h₂ a t ht) (abs_nonneg _) ha
  intro a t ht
  have he : diffBase (fun a t => u a t*v a t) a t =
      diffBase u a t*v a t+u (origin k) t*diffBase v a t := by unfold diffBase; ring
  rw [he,add_mul,mul_right_comm C,mul_assoc A]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul (h₃ a t ht) (h₂ a t ht) (abs_nonneg _)
    (mul_nonneg hc a.nonneg)) (mul_le_mul (h₁ _ t ht) (h₄ a t ht) (abs_nonneg _) ha)

end Uniform
end Vacuum.Fixed.Zonal.Change
