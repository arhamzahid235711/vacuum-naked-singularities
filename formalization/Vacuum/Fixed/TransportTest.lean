module

public import Vacuum.Fixed.SmoothChange
import Mathlib.Tactic.Ring

/-!
# Identifying the inverse transport on prescribed smooth functions

Only a left-inverse identity on the closed meridian is needed.
It also transfers the height displacement to the forward map.
-/

@[expose] public section
noncomputable section
open Set
open scoped ContDiff
namespace Vacuum.Fixed.Zonal.Change

variable {k : ℕ} {a : Axis k} {r : Relabel} {e : Coeff ≃ₗ[ℝ] Coeff}
    {f g : ℝ → ℝ} {x : Coeff}

structure InverseAt (k : ℕ) (a : Axis k) (r : Relabel) (e : Coeff ≃ₗ[ℝ] Coeff) : Prop where
  regular : r.Regular
  left : LeftInvOn a.F r.F heights
  transport : Transport k r e

theorem InverseAt.motion (h : InverseAt k a r e) (t) (ht : t ∈ heights) :
    |r.F t-t| ≤ a.d := by
  have hu := a.motion _ (h.regular.maps ht)
  rwa [h.left ht,abs_sub_comm] at hu

theorem Test.scale (h : Test f) (c : ℝ) : Test (fun t => c*f t) :=
  ⟨contDiff_const.mul h.smooth,fun _ ht => congrArg (c * ·) (h.even _ ht)⟩

theorem Test.sub (h : Test f) (j : Test g) : Test (fun t => f t-g t) := by
  refine ⟨h.smooth.sub j.smooth,?_⟩
  intro t ht
  dsimp only
  rw [h.even t ht,j.even t ht]

theorem Test.add (h : Test f) (j : Test g) : Test (fun t => f t+g t) := by
  refine ⟨h.smooth.add j.smooth,?_⟩
  intro t ht
  dsimp only
  rw [h.even t ht,j.even t ht]

theorem Test.sum {ι : Type*} {G : ι → ℝ → ℝ} (s : Finset ι)
    (h : ∀ i, Test (G i)) : Test (fun t => ∑ i ∈ s, G i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨contDiff_const,fun _ _ => rfl⟩
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem InverseAt.estimate (h : InverseAt k a r e) (hk : 3 ≤ k) (hf : Test f)
    (hx : Represents k x f) {B : ℝ} (hb : Estimate k (fun t => f (a.F t)-f t) B) :
    ‖e x-x‖ ≤ B := by
  obtain ⟨y,hy,hy'⟩ := hb.coeff
  have hg : Represents k (y+x) (along k f a) :=
    (hy.add hx hb.cont hf.smooth.continuous.continuousOn).congr
      fun _ _ => sub_add_cancel _ _
  have hu := h.transport.record hk h.regular ((hf.along_uniform _).cont a)
    (hf.along_even _ a) hg
  have he : e.symm (y+x) = x :=
    (hu.congr (g := f) (fun t ht => congrArg f (h.left ht))).unique hx
  rw [← he,LinearEquiv.apply_symm_apply,he,add_sub_cancel_right]
  exact hy'

theorem Test.transport (h : Test f) (hk : 15 ≤ k) (hx : Represents k x f) :
    ∃ C, 0 ≤ C ∧ ∀ a : Axis k, ∀ r e, InverseAt k a r e → ‖e x-x‖ ≤ C*a.d := by
  obtain ⟨C,hc,h₁⟩ := h.change hk
  exact ⟨C,hc,fun a _ _ he => he.estimate (by omega) h hx (h₁ a)⟩

end Vacuum.Fixed.Zonal.Change
