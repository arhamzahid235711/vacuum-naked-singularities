module

public import Vacuum.Exterior.Intertwine
public import Vacuum.Exterior.PoleAvoidance

/-!
Uniform tensor estimates across the common latitude
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Change
open Vacuum.Exterior.Angular Front Forward

open Travel

variable {n : ℕ} {U K K' : Set Label}

theorem bounded {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Label → E}
    (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ n f x) :
    ∃ C : ℝ, 1 ≤ C ∧ size n f K C := by
  have h : ∀ᶠ C : ℝ in atTop, ∀ j ∈ Iic n, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
    apply (eventually_all_finite (finite_Iic n)).mpr
    intro j hj
    have hc : ContinuousOn (iteratedFDeriv ℝ j f) K := fun x hx =>
      ((hf x hx).continuousAt_iteratedFDeriv (by exact_mod_cast (show j ≤ n from hj))).continuousWithinAt
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc
    filter_upwards [eventually_ge_atTop B] with C hC
    exact fun x hx => (hB x hx).trans hC
  exact ((eventually_ge_atTop 1).and h).exists

/-- The derivative of the conversion is always computed on the open
overlap. The bound on the old tensor is needed only at the image point,
so the image may lie on the edge of its invariant disk. -/
theorem local_estimate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C D m : ℝ} {φ : One} {P : Label → End E} {f : Label → E}
    (hc : 0 ≤ C) (hd : 1 ≤ D) (hu : IsOpen U)
    (hφ : ContDiffOn ℝ n φ U) (hP : ContDiffOn ℝ n P U) (hf : ContDiff ℝ n f)
    (h₁ : size n P K C) (h₂ : size n φ K D) (h₃ : size n f K' m)
    (h : MapsTo φ K K') (hs : K ⊆ U) {j : ℕ} (hj : j ≤ n) {x : Label} (hx : x ∈ K) :
    ‖iteratedFDeriv ℝ j (fun y => P y (f (φ y))) x‖ ≤ cost j C D * m := by
  have hh := norm_iteratedFDerivWithin_clm_apply hP
    (hf.comp_contDiffOn hφ) hu.uniqueDiffOn (hs hx) (by exact_mod_cast hj : ↑j ≤ (n:WithTop ℕ∞))
  simp only [iteratedFDerivWithin_of_isOpen _ hu (hs hx)] at hh
  refine hh.trans ?_
  rw [cost,Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i hi
  have he : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hk := (Nat.sub_le j i).trans hj
  have hn : ((j-i:ℕ) : WithTop ℕ∞) ≤ n := by exact_mod_cast hk
  have hv := norm_iteratedFDerivWithin_comp_le (hf.contDiffOn (s := univ)) hφ hn
    uniqueDiffOn_univ hu.uniqueDiffOn (mapsTo_univ φ _) (hs hx) (C := m) (D := D)
    (fun k ha => by rw [iteratedFDerivWithin_univ]; exact h₃ _ (ha.trans hk) _ (h hx))
    (fun k ha ha' => by
      rw [iteratedFDerivWithin_of_isOpen k hu (hs hx)]
      exact (h₂ _ (ha'.trans hk) _ hx).trans (le_self_pow₀ hd (by omega)))
  rw [iteratedFDerivWithin_of_isOpen _ hu (hs hx)] at hv
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (h₁ i (he.trans hj) x hx) (by positivity :
    (0:ℝ) ≤ ↑(j.choose i))) hv (norm_nonneg _) (by positivity)).trans_eq ?_
  ring


open Rotation

def matrix (x : Label) := congruence (jac inversion x)

theorem matrix_smooth {x : Label} (hx : x ≠ 0) (n : ℕ) :
    ContDiffAt ℝ n matrix x := by
  let L := ContinuousLinearMap.mul ℝ Screen
  have hh := jac_smooth (n := n) (inversion_smooth hx _)
  exact (L.flip.contDiff.contDiffAt.comp x (Sheet.transpose.contDiff.contDiffAt.comp x hh)).clm_comp
    (L.contDiff.contDiffAt.comp x hh)

/-- Full angular jet transfer. No derivatives of the field on a larger disk
are needed, and the constant is independent of the field. -/
theorem transfer_with {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (P : Label → End E) (hP' : ∀ x, x ≠ 0 → ContDiffAt ℝ n P x)
    (hK : IsCompact K) (h₀ : ∀ x ∈ K, x ≠ 0)
    (hi : MapsTo inversion K K') :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (f g : Label → E), ContDiff ℝ n g →
      (∀ y, y ≠ 0 → f y = P y (g (inversion y))) →
      ∀ m : ℝ, 0 ≤ m → size n g K' m → size n f K (B*m) := by
  let U : Set Label := {y | y ≠ 0}
  have hu : IsOpen U := isClosed_singleton.isOpen_compl
  have huK : K ⊆ U := fun y hy => h₀ y hy
  have hφ : ContDiffOn ℝ n inversion U := fun _ hy => (inversion_smooth hy _).contDiffWithinAt
  have hP : ContDiffOn ℝ n P U := fun _ hy => (hP' _ hy).contDiffWithinAt
  obtain ⟨C,hC,hc⟩ := bounded hK (fun _ hy => hP' _ (h₀ _ hy))
  obtain ⟨D,hD,hd⟩ := bounded hK (fun _ hy => inversion_smooth (h₀ _ hy) n)
  have h : ∀ᶠ B : ℝ in atTop, ∀ j ∈ Iic n, cost j C D ≤ B :=
    (eventually_all_finite (finite_Iic n)).mpr fun _ _ => eventually_ge_atTop _
  obtain ⟨B,hB,hb⟩ := ((eventually_ge_atTop 1).and h).exists
  refine ⟨B,hB,fun f g hg he m hm h' j hj x hx => ?_⟩
  have he' : f =ᶠ[𝓝 x] fun y => P y (g (inversion y)) :=
    (eventually_ne_nhds (h₀ x hx)).mono he
  rw [(he'.iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds]
  exact (local_estimate (zero_le_one.trans hC) hD hu hφ hP hg hc hd h' hi huK hj hx).trans
    (mul_le_mul_of_nonneg_right (hb j hj) hm)

theorem transfer (n : ℕ) (hK : IsCompact K) (h₀ : ∀ x ∈ K, x ≠ 0)
    (hi : MapsTo inversion K K') :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (f g : Two), ContDiff ℝ n g →
      (∀ y, y ≠ 0 → f y = matrix y (g (inversion y))) →
      ∀ m : ℝ, 0 ≤ m → size n g K' m → size n f K (B*m) :=
  transfer_with n matrix (fun _ hx => matrix_smooth hx _) hK h₀ hi

end Change
end Vacuum.Exterior
