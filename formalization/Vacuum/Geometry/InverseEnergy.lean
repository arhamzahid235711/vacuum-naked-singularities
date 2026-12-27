module

public import Vacuum.Geometry.InverseBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Uniform equivalence between the lifted hierarchy and the conormal
norms. The lower inequality allows the bulk damping itself to be
expressed in terms of conormal derivatives of the physical curvature.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Shell Complex

theorem Level.increase {Q : Type*} {B : Scale Q} {k n h : ℕ} {f : Family Q}
    (hf : Level B k h f) (hk : k ≤ n) : Level B n h f := by
  induction n, hk using Nat.le_induction with
  | base => exact hf
  | succ n hn ih => exact Level.persist ih

variable {K : Set Vec} {M : Lorentz} {E : Tetrad} {n : ℕ} {x : Vec}

namespace Inverse

theorem forward_component (n : ℕ) (J : Index) (r : Fin 5)
    (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y x, x ∈ K → ContDiffAt ℝ n Y x → Annular x →
      ∀ w, Allowed (x 0/x 1) w → J ∈ through n →
      w r.val * normSq (slot J r Y x) ≤ C * packInputs.total w n Y x := by
  by_cases hj : J ∈ through n
  · have hh : Level packInputs.scale (modes J).length r.val (slot J r) :=
      Calc.filtration (modes J) r
    obtain ⟨C,hC,he⟩ := packInputs.weighted (Level.increase hh (modes_le hj)) hc hk
    exact ⟨C,hC,fun Y x hx hr ha w hw _ =>
      he Y x hx (contDiffAt_pi.mp hr) ha.scale ha.band w hw⟩
  · exact ⟨0,le_rfl,fun _ _ _ _ _ _ _ hi => (hj hi).elim⟩

theorem forward (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y x, x ∈ K → ContDiffAt ℝ n Y x → Annular x →
      ∀ w, Allowed (x 0/x 1) w →
      total w n Y x ≤ C * packInputs.total w n Y x := by
  choose C hC he using fun J r => forward_component n J r hc hk
  refine ⟨∑ J ∈ through n, ∑ r, C J r,
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hC _ _)),?_⟩
  intro Y x hx hr ha w hw
  rw [total,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro J hj
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun r _ => he J r Y x hx hr ha w hw hj

theorem physical_total (n : ℕ) (M : Lorentz) (E : Tetrad) (x : Vec) :
    total (curvatureWeight (x 0/x 1)) n (W M E) x = hierarchyDensity n M E x := by
  apply Finset.sum_congr rfl
  intro J _
  rw [wordDensity,curvature_sum]
  rfl

end Inverse

theorem hierarchy_equivalent (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad} {x : Vec},
      x ∈ K → ClassicalAt M E n x →
      curvatureSum n (W M E) x ≤ A * hierarchyDensity n M E x ∧
      hierarchyDensity n M E x ≤ A * curvatureSum n (W M E) x := by
  obtain ⟨B,hB,hb⟩ := Inverse.backward n hc hk
  obtain ⟨C,hC,hd⟩ := Inverse.forward n hc hk
  refine ⟨1+B+C,by linarith,?_⟩
  intro M E x hx h
  have hr := h.W_reg.of_le (Nat.cast_le.mpr (Nat.le_succ n))
  have hw := curvature_allowed h.annulus.band
  have hl := hb _ _ hx hr h.annulus _ hw
  have hu := hd _ _ hx hr h.annulus _ hw
  rw [Inverse.physical_total,curvature_total] at hl hu
  have hn : 0 ≤ hierarchyDensity n M E x :=
    Finset.sum_nonneg fun _ _ => wordDensity_nonneg ..
  exact ⟨hl.trans (mul_le_mul_of_nonneg_right (by linarith) hn),
    hu.trans (mul_le_mul_of_nonneg_right (by linarith) (curvatureSum_nonneg _ _ h.annulus))⟩

end Vacuum.Geometry.Spin.Spherical.Calc
