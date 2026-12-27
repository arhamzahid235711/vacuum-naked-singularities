module

public import Vacuum.Geometry.JetWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Quotient estimates for all coordinate velocities. Both signs of u
use the vanishing implied by the adapted frame itself. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch.OffFront

open Calc Filter Set Complex Round
open scoped Topology ContDiff

variable {n m : ℕ} {x : Vec}

def signedDrift (c : ℝ) (i : Slot) (_ : Lorentz) (E : Tetrad) (x : Vec) :=
  (↑c : ℂ) * Front.reciprocal x * ↑(frameError E i 0 x)

def divided (c : ℝ) (i : Slot) (M : Lorentz) (E : Tetrad) (x : Vec) :=
  Calc.radial (-1) x * signedDrift c i M E x

theorem signed_price (hm : m+1 ≤ n) (c : ℝ) (i : Slot) :
    Priced (base n) (fun p => sumSq m (divided c i p.M p.E) p.x) := by
  have ht : Close (Trial.base n) (m+1) (fun p => signedDrift c i p.M p.E)
      (fun _ _ => 0) := by
    have hh := ((Close.const (Trial.base n) (m+1) (↑c:ℂ)).mul
      (Trial.model _ _ Front.reciprocal_coeff)).mul ((Trial.drift n i 0).of_le hm)
    simp only [mul_zero] at hh
    exact hh
  apply weight_jump (F:=signedDrift c i) ht _ le_rfl
  intro M E y hy
  simp [signedDrift,frameError,hy.adapted_here,Trial.field_dim]

theorem divided_pos (M : Lorentz) (E : Tetrad) (i : Slot) (hv : 0 < x 1) (hu : 0 < x 0) :
    (↑(velocity E i 0 x) : ℂ) = divided 1 i M E x := by
  simp only [velocity,ite_true,Pi.sub_apply,divided,signedDrift,Front.reciprocal,
    frameError,Calc.radial,mag,abs_of_pos (div_pos hu hv),Real.rpow_neg_one]
  norm_cast
  field_simp

theorem divided_neg (M : Lorentz) (E : Tetrad) (i : Slot) (hv : 0 < x 1) (hu : x 0 < 0) :
    (↑(velocity E i 0 x) : ℂ) = divided (-1) i M E x := by
  simp only [velocity,ite_true,Pi.sub_apply,divided,signedDrift,Front.reciprocal,
    frameError,Calc.radial,mag,abs_of_neg (div_neg_of_neg_of_pos hu hv),Real.rpow_neg_one]
  push_cast
  field_simp

theorem divided_price (hm : m+1 ≤ n) (i : Slot) :
    Priced (base n) (fun p => sumSq m (fun y => ↑(velocity p.E i 0 y)) p.x) := by
  apply ((signed_price hm 1 i).add (signed_price hm (-1) i)).mono
  intro p
  have hv : ∀ᶠ y in 𝓝 p.x, 0 < y 1 :=
    (coord 1).continuous.continuousAt.eventually (lt_mem_nhds p.annular.inside.2)
  rcases lt_or_gt_of_ne p.ne with h|h
  · apply le_add_of_nonneg_of_le (sumSq_nonneg ..)
    apply le_of_eq
    apply sumSq_congr
    filter_upwards [hv,(coord 0).continuous.continuousAt.eventually (gt_mem_nhds h)]
      with _ hv' hu
    exact divided_neg _ _ _ hv' hu
  apply le_add_of_le_of_nonneg _ (sumSq_nonneg ..)
  apply le_of_eq
  apply sumSq_congr
  filter_upwards [hv,(coord 0).continuous.continuousAt.eventually (lt_mem_nhds h)]
    with _ hv' hu
  exact divided_pos _ _ _ hv' hu

theorem velocity_price (hm : m+1 ≤ n) (i j : Slot) :
    Priced (base n) (fun p => sumSq m (fun x => ↑(velocity p.E i j x)) p.x) := by
  by_cases hj : j = 0
  · subst j
    exact divided_price hm i
  have hh := transfer (G:=fun _ E x => sumSq m (fun y => ↑(frameError E i j y)) x)
    (((Trial.drift n i j).of_le (show m ≤ n by omega)).price Trial.compact_mem)
  simpa only [velocity,hj,ite_false,Pi.sub_apply,frameError] using hh

theorem geometry (hm : m+2 ≤ n) :
    Priced (base n) (fun p => geometrySum m p.M p.E p.x) := by
  unfold geometrySum Defect.velocitySum
  apply Priced.add
  · apply Priced.sum
    exact fun i _ => velocity_price (by omega) i.1 i.2
  apply Priced.sum
  exact fun i _ => scaled hm i

end Vacuum.Geometry.Spin.Spherical.Launch.OffFront
