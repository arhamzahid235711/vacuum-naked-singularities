module

public import Vacuum.Geometry.TransportSize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local Fréchet product and composition estimates with explicit
finite-order constants. These apply to the state derivative of the
geodesic field on a compact tube, independent of a continuation. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Transport

open Set Filter Metric
open scoped Topology ContDiff
universe u

variable {X E F G : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {n m : ℕ} {x : X} {f g : X → E} {h : X → F}
  {A B C : ℝ}

namespace Size

theorem neighborhood (hf : Size n f x A) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ n f U := by
  obtain ⟨V,hV,hv⟩ := hf.smooth.contDiffOn (show ↑n ≤ ∞ by simp) (by simp)
  exact ⟨interior V,isOpen_interior,mem_interior_iff_mem_nhds.mpr hV,hv.mono interior_subset⟩

theorem apply {L : X → E →L[ℝ] F} (hl : Size n L x A) (hf : Size n f x B) :
    Size n (fun y => L y (f y)) x (2^n*A*B) := by
  have hA := hl.nonneg
  have hB := hf.nonneg
  obtain ⟨U,hu,hx,hL⟩ := hl.neighborhood
  obtain ⟨V,hv,hy,hF⟩ := hf.neighborhood
  have hs := hu.inter hv
  have he : x ∈ U ∩ V := ⟨hx,hy⟩
  refine ⟨hl.smooth.clm_apply hf.smooth,?_⟩
  intro i hi
  rw [← iteratedFDerivWithin_of_isOpen i hs he]
  apply (norm_iteratedFDerivWithin_clm_apply (hL.mono inter_subset_left)
    (hF.mono inter_subset_right) hs.uniqueDiffOn he (Nat.cast_le.mpr hi)).trans
  calc
    _ ≤ ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*A*B := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [iteratedFDerivWithin_of_isOpen j hs he,iteratedFDerivWithin_of_isOpen (i-j) hs he]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hl.jet _ (hj'.trans hi)) (by positivity))
        (hf.jet _ ((Nat.sub_le _ _).trans hi)) (norm_nonneg _) (by positivity)
    _ = (2:ℝ)^i*A*B := by rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,
      Nat.sum_range_choose]; norm_cast
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) hA) hB

def scale (n : ℕ) (B : ℝ) := (n.factorial:ℝ) * (1+B)^n

theorem comp {H : E → F} (hh : Size n H (f x) A) (hf : Size n f x B) :
    Size n (H ∘ f) x (scale n B*A) := by
  obtain ⟨U,hu,hx,hH⟩ := hh.neighborhood
  obtain ⟨V,hv,hy,hF⟩ := hf.neighborhood
  obtain ⟨W,hw,ho,hx'⟩ := _root_.mem_nhds_iff.mp (hf.smooth.continuousAt (hu.mem_nhds hx))
  let S := V ∩ W
  have hs : IsOpen S := hv.inter ho
  have hS : x ∈ S := ⟨hy,hx'⟩
  have hm : MapsTo f S U := fun _ hy => hw hy.2
  have hA := hh.nonneg
  have hB := hf.nonneg
  have h1 := le_add_of_nonneg_right (a:=1) hB
  refine ⟨hh.smooth.comp x hf.smooth,?_⟩
  intro i hi
  have h₁ (j) (hj : j ≤ i) : ‖iteratedFDerivWithin ℝ j H U (f x)‖ ≤ A := by
    rw [iteratedFDerivWithin_of_isOpen j hu hx]
    exact hh.jet _ (hj.trans hi)
  have h₂ (j : ℕ) (hj : 1 ≤ j) (hl : j ≤ i) :
      ‖iteratedFDerivWithin ℝ j f S x‖ ≤ (1+B)^j := by
    rw [iteratedFDerivWithin_of_isOpen j hs hS]
    have hh' := pow_le_pow_right₀ h1 hj
    rw [pow_one] at hh'
    exact (hf.jet _ (hl.trans hi)).trans ((le_add_of_nonneg_left zero_le_one).trans hh')
  rw [← iteratedFDerivWithin_of_isOpen i hs hS]
  apply (norm_iteratedFDerivWithin_comp_le hH (hF.mono inter_subset_left)
    (Nat.cast_le.mpr hi) hu.uniqueDiffOn hs.uniqueDiffOn hm hS h₁ h₂).trans
  rw [mul_right_comm,scale]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast Nat.factorial_le hi)
    (pow_le_pow_right₀ h1 hi) (by positivity) (by positivity)) hA

end Size

end Vacuum.Geometry.Transport
