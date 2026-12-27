module

public import Vacuum.Fixed.Algebra
public import Vacuum.Fixed.JointJets
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applying the bilinear multipliers to an actual conformal profile

The field has a potential at order k+4. Only k+3 of those derivatives
are needed for the correction to the second curl.
-/

@[expose] public section
noncomputable section
open Set Filter Real
namespace Vacuum.Fixed.Zonal
open Meridian

def crossA (g : Profile) (z : Twist) (t : ℝ) := R t * g.φ₁ t * z.b t
def crossB (g : Profile) (z : Twist) (t : ℝ) :=
  g.φ₂ t * R t ^ 2 * z.b₁ t + g.φ₁ t * z.D t

variable {k m n : ℕ} {g : Profile} {z : Twist} {u v x : Coeff}

theorem cross_even (h : g.Regular) (hg : g.Even) (j : z.Regular) (hz : z.Odd) :
    Invariant (crossA g z) ∧ Invariant (crossB g z) := by
  have h₀ : Reflects 1 g.φ := fun t ht => by rw [one_mul,hg t ht]
  have h₁ := h₀.derivative h.one h.d₀
  have h₂ := h₁.derivative h.two h.d₁
  have k₀ : Reflects (-1) z.b := hz
  have k₁ := k₀.derivative j.one j.d₀
  have k₂ := k₁.derivative j.two j.d₁
  constructor
  · intro t ht
    rw [crossA,crossA,h₁ t ht,k₀ t ht]
    unfold R
    ring
  intro t ht
  rw [crossB,crossB,Twist.D,Twist.D,h₁ t ht,h₂ t ht,k₁ t ht,k₂ t ht]
  unfold R
  ring

theorem approx_crossA (h : Approx (partialSeries m 1 u) g.φ₁)
    (j : Approx (partialSeries n 1 v) z.b) :
    Approx (expansion grad m n u v) (crossA g z) := by
  apply (((Approx.const radius_cont).mul h).mul j).congr
  intro s t _
  dsimp only [partialSeries,expansion,term,grad,diff]
  rw [Finset.mul_sum (a := R t),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem approx_crossB (h₁ : Approx (partialSeries m 1 u) g.φ₁)
    (h₂ : Approx (partialSeries m 2 u) g.φ₂)
    (j₁ : Approx (partialSeries n 2 v) z.b₁)
    (j₂ : Approx (partialSeries n 3 v) z.b₂) :
    Approx (expansion couplingTerm m n u v) (crossB g z) := by
  have hr := Approx.const (show ContinuousOn (fun t => R t^2) heights from radius_cont.pow 2)
  have ht := Approx.const (show ContinuousOn (fun t => 4*t*R t) heights from
    ((continuousOn_id : ContinuousOn (fun t : ℝ => t) heights).const_mul 4).mul radius_cont)
  apply (((h₂.mul hr).mul j₁).add (h₁.mul ((hr.mul j₂).sub (ht.mul j₁)))).congr
  intro s t _
  dsimp only [partialSeries,expansion,term]
  simp_rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [couplingTerm,harmonicTwist,Twist.D,diff,diff₂,diff₃]
  ring

end Vacuum.Fixed.Zonal
