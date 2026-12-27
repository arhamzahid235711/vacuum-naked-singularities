module

public import Vacuum.Cap.MaxwellScreen

/-!
# Electric curvature columns and the spin current

Let T=(N+L)/2. Contract the last two curvature slots against T
and each of the three spatial orthonormal directions, with the
radial direction (L−N)/2 first. In the conventions of the five
complex Weyl entries, four times the sum of the resulting Maxwell
currents is precisely the conformally weighted pair current.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Observer

open Geometry Spin Complex
open scoped ComplexConjugate

def column (P : Pack) (j : Fin 3) (i : Blade) : ℝ :=
  ![table P i 0 / 2,
    (table P i 1 + table P i 3) / 2,
    (table P i 2 + table P i 4) / 2] j

def pair (a b : ℂ) : Slot → ℝ :=
  ![-2*normSq a,-2*normSq b,side₁ a b,side₂ a b]

theorem factors (u v : ℝ) (P : Pack) (i : Slot) :
    (∑ j : Slot, Spin.conformal u v 0 j * pair (P j.castSucc) (P j.succ) i) =
      -4 * ∑ j : Fin 3, stress (u^2) (v^2) (column P j) i := by
  fin_cases i <;>
    simp [Fin.sum_univ_four,Fin.sum_univ_three,Spin.conformal,pair,side₁,side₂,
      normSq_apply,stress,column,table] <;> ring

def nullSum (E : Tetrad) (x : Vec) (k : Weights) (P : Pack) :=
  weighted E (fun _ => k) (fun _ => P) (fun _ => 0) x

def total (A : Fin 3 → Operator) (T : Vec) :=
  ∑ j, Lorentz.stressCurrent (A j) T

variable {M : Lorentz} {E : Tetrad} {x : Vec} (h : NullAt M E x)

include h

theorem null_projection (k : Weights) (P : Pack) (i : Slot) :
    M.g x (nullSum E x k P) (E i x) =
      ∑ j : Slot, k j * pair (P j.castSucc) (P j.succ) i := by
  simp only [nullSum,weighted,map_sum,sum_apply,map_smul,
    smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => congrArg (k j * ·) ?_
  let f := left (fun _ => P) j
  let g := right (fun _ => P) (fun _ => 0) j
  obtain ⟨hn,hl,h₁,h₂⟩ := h.current_pairings f g
  have hg : g x = P j.succ := by simp [g,right]
  have hf : f x = P j.castSucc := rfl
  rw [hf] at hn h₁ h₂
  rw [hg] at hl h₁ h₂
  fin_cases i
  · exact hn
  · exact hl
  · exact h₁
  exact h₂

theorem total_projection {P : Pack} {A : Fin 3 → Operator}
    (ha : ∀ j, M.Skew x (A j)) (he : ∀ j, slots M E x (A j) = column P j)
    (u v : ℝ) (i : Slot) :
    M.g x ((4:ℝ) • total A (radial E x (u^2) (v^2))) (E i x) =
      -4 * ∑ j : Fin 3, stress (u^2) (v^2) (column P j) i := by
  simp only [total,map_smul,smul_apply,smul_eq_mul,map_sum,sum_apply,
    future_frame h (ha _),he,Finset.sum_neg_distrib,mul_neg,neg_mul]

theorem as_maxwell {P : Pack} {A : Fin 3 → Operator}
    (ha : ∀ j, M.Skew x (A j)) (he : ∀ j, slots M E x (A j) = column P j)
    (u v : ℝ) :
    nullSum E x (Spin.conformal u v 0) P =
      (4:ℝ) • total A (radial E x (u^2) (v^2)) := by
  have hh (i : Slot) := (null_projection h (Spin.conformal u v 0) P i).trans
    ((factors u v P i).trans (total_projection h ha he u v i).symm)
  rw [h.expand (nullSum _ _ _ _),hh 0,hh 1,hh 2,hh 3]
  exact (h.expand _).symm

end Vacuum.Cap.Observer
