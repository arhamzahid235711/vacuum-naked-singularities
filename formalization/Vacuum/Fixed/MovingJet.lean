module

public import Vacuum.Fixed.EvenTest
import Mathlib.Tactic.Ring

/-!
# A finite number of classical derivatives of moving profiles

Derivatives are taken on the open meridian. Their values and
the comparison bounds extend continuously to both endpoints.
This suffices for the low levels of the Sobolev induction.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Vacuum.Fixed.Zonal.Change

variable {k : ℕ} {u v : Fields k} {m n : ℕ}

def Jets (u : Fields k) : ℕ → Prop
  | 0 => Uniform u
  | n+1 => Uniform u ∧ ∃ v, Derivative u v ∧ Jets v n

namespace Jets
theorem uniform (h : Jets u n) : Uniform u := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem next (h : Jets u (n+1)) : ∃ v, Derivative u v ∧ Jets v n := h.2

theorem down (h : Jets u (n+1)) : Jets u n := by
  induction n generalizing u with
  | zero => exact h.uniform
  | succ n ih =>
    obtain ⟨v,hv,hv'⟩ := h.next
    exact ⟨h.uniform,v,hv,ih hv'⟩

theorem lower (h : Jets u n) (hm : m ≤ n) : Jets u m := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih h.down

theorem congr (h : Jets u n) (he : ∀ a, EqOn (u a) (v a) heights) : Jets v n := by
  have hu : Uniform v := by
    obtain ⟨hc,⟨A,ha,h₁⟩,B,hb,h₂⟩ := h.uniform
    refine ⟨fun a => (hc a).congr (he a).symm,⟨A,ha,?_⟩,B,hb,?_⟩
    · intro a t ht
      rw [← he a ht]
      exact h₁ _ _ ht
    intro a t ht
    rw [diffBase,← he a ht,← he (origin k) ht]
    exact h₂ _ _ ht
  cases n with
  | zero => exact hu
  | succ n =>
    obtain ⟨w,hw,hh⟩ := h.next
    refine ⟨hu,w,?_,hh⟩
    intro a t ht
    exact (hw a t ht).congr_of_eventuallyEq (eventually_of_mem
      (Icc_mem_nhds ht.1 ht.2) fun _ hy => (he a hy).symm)

theorem fixed_profile (k m : ℕ) {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) : Jets (fixed k f) m := by
  induction m generalizing f with
  | zero => exact Uniform.const _ h.continuous.continuousOn
  | succ m ih =>
    exact ⟨Uniform.const _ h.continuous.continuousOn,fixed k (deriv f),
      fun _ _ _ => smooth_d h _,ih (smooth_deriv h)⟩

theorem add (h : Jets u n) (g : Jets v n) : Jets (fun a t => u a t + v a t) n := by
  induction n generalizing u v with
  | zero => exact h.uniform.add g.uniform
  | succ n ih =>
    obtain ⟨p,hp,hp'⟩ := h.next
    obtain ⟨q,hq,hq'⟩ := g.next
    exact ⟨h.uniform.add g.uniform,_,fun a t ht =>
      (hp a t ht).fun_add (hq a t ht),ih hp' hq'⟩

theorem mul (h : Jets u n) (g : Jets v n) : Jets (fun a t => u a t * v a t) n := by
  induction n generalizing u v with
  | zero => exact h.uniform.mul g.uniform
  | succ n ih =>
    obtain ⟨p,hp,hp'⟩ := h.next
    obtain ⟨q,hq,hq'⟩ := g.next
    exact ⟨h.uniform.mul g.uniform,_,fun a t ht =>
      (hp a t ht).fun_mul (hq a t ht),(ih hp' g.down).add (ih h.down hq')⟩

theorem sub (h : Jets u n) (g : Jets v n) : Jets (fun a t => u a t - v a t) n := by
  have he := h.add ((fixed_profile k n (f := fun _ => -1) contDiff_const).mul g)
  exact he.congr fun a t _ => by dsimp only [fixed]; ring

end Jets
end Vacuum.Fixed.Zonal.Change
