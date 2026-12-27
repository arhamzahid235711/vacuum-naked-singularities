module

public import Vacuum.Fixed.MovingSquare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sobolev bounds for moving data and their differences at the origin
-/

@[expose] public section
noncomputable section
open Set Real
namespace Vacuum.Fixed.Zonal

theorem Estimate.sub {m : ℕ} {a b : ℝ} {f g : ℝ → ℝ}
    (h : Estimate m f a) (u : Estimate m g b) :
    Estimate m (fun t => f t-g t) (a+b) := by
  simpa only [abs_neg,abs_one,one_mul,neg_one_mul,← sub_eq_add_neg] using h.add (u.scale (-1))

namespace Change
variable {k : ℕ} {u v : Fields k} {m n : ℕ} {f : ℝ → ℝ}

structure Stable (m : ℕ) (u : Fields k) : Prop where
  bound : ∃ A, 0 ≤ A ∧ ∀ a, Estimate m (u a) A
  delta : ∃ B, 0 ≤ B ∧ ∀ a, Estimate m (diffBase u a) (B*a.d)

namespace Stable

theorem congr (h : Stable m u) (he : ∀ a, EqOn (u a) (v a) heights) :
    Stable m v := by
  obtain ⟨⟨A,ha,h₁⟩,B,hb,h₂⟩ := h
  refine ⟨⟨A,ha,fun a => (h₁ a).congr (he a)⟩,B,hb,?_⟩
  intro a
  apply (h₂ a).congr
  intro t ht
  rw [diffBase,diffBase,he a ht,he (origin k) ht]

theorem lower (h : Stable m u) (hn : n ≤ m) : Stable n u := by
  obtain ⟨⟨A,ha,h₁⟩,B,hb,h₂⟩ := h
  exact ⟨⟨A,ha,fun a => (h₁ a).lower_order hn⟩,B,hb,fun a => (h₂ a).lower_order hn⟩

theorem add (h : Stable m u) (g : Stable m v) : Stable m (fun a t => u a t + v a t) := by
  obtain ⟨⟨A,ha,h₁⟩,B,hb,h₂⟩ := h
  obtain ⟨⟨C,hc,h₃⟩,D,hd,h₄⟩ := g
  refine ⟨⟨A+C,add_nonneg ha hc,fun a => (h₁ a).add (h₃ a)⟩,B+D,add_nonneg hb hd,?_⟩
  intro a
  rw [add_mul]
  apply ((h₂ a).add (h₄ a)).congr
  exact fun _ _ => (add_sub_add_comm _ _ _ _).symm

theorem scale (h : Stable m u) (r : ℝ) : Stable m (fun a t => r*u a t) := by
  obtain ⟨⟨A,ha,h₁⟩,B,hb,h₂⟩ := h
  refine ⟨⟨|r| * A,by positivity,fun a => (h₁ a).scale r⟩,|r| * B,by positivity,?_⟩
  intro a
  rw [mul_assoc]
  apply ((h₂ a).scale r).congr
  exact fun _ _ => mul_sub _ _ _

theorem sub (h : Stable m u) (g : Stable m v) : Stable m (fun a t => u a t - v a t) := by
  simpa only [neg_one_mul,← sub_eq_add_neg] using h.add (g.scale (-1))

theorem mul (h : Stable m u) (g : Stable m v) (hm : 4 ≤ m) :
    Stable m (fun a t => u a t*v a t) := by
  obtain ⟨⟨A,ha,h₁⟩,B,hb,h₂⟩ := h
  obtain ⟨⟨C,hc,h₃⟩,D,hd,h₄⟩ := g
  have hp := productBound_nonneg m zero_le_one
  refine ⟨⟨productBound m 1 * (A*C),by positivity,fun a => (h₁ a).mul (h₃ a) hm⟩,
    productBound m 1 * (B*C+A*D),by positivity,?_⟩
  intro a
  have ht := ((h₂ a).mul (h₃ a) hm).add ((h₁ (origin k)).mul (h₄ a) hm)
  apply (ht.mono (b := productBound m 1 * (B*C+A*D) * a.d) (le_of_eq (by ring))).congr
  intro t _
  dsimp only [diffBase]
  ring

end Stable

theorem Test.estimate (h : Test f) (m : ℕ) : ∃ A, 0 ≤ A ∧ Estimate m f A := by
  obtain ⟨x,hx⟩ := smooth_record m h.smooth
  exact ⟨‖x‖,norm_nonneg _,h.smooth.continuous.continuousOn,h.even,x,hx,le_rfl⟩

theorem stable_coordinate (k : ℕ) : Stable k (coordinate k) := by
  have ht : Test (fun t => t^2) := ⟨by fun_prop,fun _ _ => neg_sq _⟩
  obtain ⟨A,ha,h₀⟩ := ht.estimate k
  refine ⟨⟨1+A,by positivity,?_⟩,1,zero_le_one,fun a => by rw [one_mul]; exact a.square⟩
  intro a
  exact ((a.square.mono a.small).add h₀).congr (fun _ _ => sub_add_cancel _ _)

end Change
end Vacuum.Fixed.Zonal
