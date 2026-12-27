module

public import Vacuum.Fixed.LaplacianEstimate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The moving Laplacian and the lower Sobolev levels
-/

@[expose] public section
noncomputable section
open Set Real
open scoped ContDiff
namespace Vacuum.Fixed.Zonal.Change
open Meridian

variable {k m : ℕ} {u p w : Fields k}

def Flux (u p w : Fields k) := ∀ a, Laplace (u a) (p a) (w a)

theorem Uniform.l2 (h : Uniform u) (hi : even u) : Stable 0 u := by
  obtain ⟨A,ha,h₁⟩ := h.bound
  obtain ⟨B,hb,h₂⟩ := h.small
  refine ⟨⟨√(4*π)*A,by positivity,fun a => Estimate.l2 (h.cont a) (hi a) ha (h₁ a)⟩,
    √(4*π)*B,by positivity,?_⟩
  intro a
  rw [mul_assoc]
  apply Estimate.l2 ((h.cont a).fun_sub (h.cont (origin k))) _ (mul_nonneg hb a.nonneg) (h₂ a)
  intro t ht
  simp only [hi a t ht,hi (origin k) t ht]

namespace Flux

theorem down (h : Flux u p w) (he : Stable (m+2) u) : Stable m w := by
  obtain ⟨⟨A,ha,h₁⟩,B,hb,h₂⟩ := he
  exact ⟨⟨A,ha,fun a => (h a).lower (h₁ a)⟩,B,hb,fun a =>
    ((h a).sub (h (origin k))).lower (h₂ a)⟩

theorem up (h : Flux u p w) (hi : even u) (he : Stable m (fun a t => u a t-w a t)) :
    Stable (m+2) u := by
  obtain ⟨⟨A,ha,h₁⟩,B,hb,h₂⟩ := he
  refine ⟨⟨A,ha,fun a => (h a).lift (hi a) (h₁ a)⟩,B,hb,?_⟩
  intro a
  apply ((h a).sub (h (origin k))).lift
  · intro t ht
    dsimp only
    rw [hi a t ht,hi _ t ht]
  apply (h₂ a).congr
  intro t _
  dsimp only [diffBase]
  ring

theorem lift (h : Flux u p w) (hu : Stable m u) (hw : Stable m w) :
    Stable (m+2) u := by
  obtain ⟨_,_,hh⟩ := hu.bound
  exact h.up (fun a => (hh a).invariant) (hu.sub hw)

end Flux

theorem Jets.flux (h : Jets u (m+2)) :
    ∃ p w, Flux u p w ∧ Jets p (m+1) ∧ Jets w m := by
  obtain ⟨p,hp,hp'⟩ := h.next
  obtain ⟨q,hq,hq'⟩ := hp'.next
  have hr := Jets.fixed_profile k m (f := R) (by unfold R; fun_prop)
  have hs := Jets.fixed_profile k m (f := fun t => -2*t) (by fun_prop)
  have hw := (hs.mul hp'.down).add (hr.mul hq')
  refine ⟨p,fun a t => -2*t*p a t + R t*q a t,?_,hp',hw⟩
  intro a
  exact ⟨h.uniform.cont a,hp'.uniform.cont a,hw.uniform.cont a,hp a,fun t ht =>
    (radius_deriv t).fun_mul (hq a t ht)⟩

theorem Jets.stable (h : Jets u (2*m)) (hi : even u) : Stable (2*m) u := by
  induction m generalizing u with
  | zero => exact h.uniform.l2 hi
  | succ m ih =>
    rw [Nat.mul_succ] at h ⊢
    obtain ⟨p,w,hd,_,hw⟩ := h.flux
    exact hd.lift (ih h.down.down hi) (ih hw (fun a => (hd a).invariant (hi a)))

end Vacuum.Fixed.Zonal.Change
