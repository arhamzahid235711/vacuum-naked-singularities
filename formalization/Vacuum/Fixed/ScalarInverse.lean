module

public import Vacuum.Fixed.WeakHardy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence in the scalar space and a local reciprocal

Only the existence of an order-k pullback is needed on arbitrary
profiles. Inverting a small perturbation of one uses the actual
scalar algebra and a convergent geometric series.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Fixed.Zonal.Change

def InOrder (m : ℕ) (f : ℝ → ℝ) := ∃ a, Estimate m f a

structure Tiny (m : ℕ) (d : ℝ) : Prop where
  algebra : productBound m 1*(4*d) < 1
  point : chartBound 0*(4*d) ≤ 1/2

variable {m k : ℕ} {f g : ℝ → ℝ} {a d : ℝ}

theorem tiny_radius (m : ℕ) : ∃ r, 0 < r ∧ ∀ d, d ≤ r → Tiny m d := by
  let C := productBound m 1 + chartBound 0 + 1
  have hp := productBound_nonneg m zero_le_one
  have hc := chartBound_nonneg 0
  have hC : 0 < 8*C := by unfold C; positivity
  refine ⟨1/(8*C),by positivity,?_⟩
  intro d hd
  have hs := (le_div_iff₀ hC).mp hd
  constructor
  · by_cases hn : d < 0
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hp (by linarith)) zero_lt_one
    unfold C at hs
    nlinarith
  by_cases hn : d < 0
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hc (by linarith)) (by norm_num)
  unfold C at hs
  nlinarith

theorem Test.mem (h : Test f) (m : ℕ) : InOrder m f := by
  obtain ⟨x,hx⟩ := smooth_record m h.smooth
  exact ⟨‖x‖,h.smooth.continuous.continuousOn,h.even,x,hx,le_rfl⟩

theorem Test.along_mem (h : Test f) (hk : 15 ≤ k) (b : Axis k) :
    InOrder k (fun t => f (b.F t)) := by
  obtain ⟨B,_,hB⟩ := (h.stable hk le_rfl).bound
  exact ⟨B,hB b⟩

namespace InOrder

theorem lower (h : InOrder k f) (hm : m ≤ k) : InOrder m f := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,ha.lower_order hm⟩

theorem const (m : ℕ) (c : ℝ) : InOrder m (fun _ => c) :=
  (show Test (fun _ => c) from ⟨contDiff_const,fun _ _ => rfl⟩).mem _

theorem add (h : InOrder m f) (j : InOrder m g) : InOrder m (fun t => f t+g t) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,j⟩ := j
  exact ⟨_,h.add j⟩

theorem sub (h : InOrder m f) (j : InOrder m g) : InOrder m (fun t => f t-g t) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,j⟩ := j
  exact ⟨_,h.sub j⟩

theorem mul (h : InOrder m f) (j : InOrder m g) (hm : 4 ≤ m) :
    InOrder m (fun t => f t*g t) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,j⟩ := j
  exact ⟨_,h.mul j hm⟩

theorem inv (hm : 4 ≤ m) (ht : Tiny m d) (h : Estimate m f (4*d)) :
    InOrder m (fun t => (1+f t)⁻¹) := by
  have ha := h.nonneg
  have hp := productBound_nonneg m zero_le_one
  have hb : Estimate m (fun t => -f t) (4*d) := by simpa using h.scale (-1)
  have hu : Estimate m (fun t => (1+f t)⁻¹-1)
      (4*d*(1-productBound m 1*(4*d))⁻¹) := by
    refine Estimate.of_sum (by omega) (hb.pow_succ hm)
      ((hasSum_geometric_of_lt_one (mul_nonneg hp ha) ht.algebra).mul_left _) ?_
    intro t hw
    have hn : ‖-f t‖ < 1 := by
      rw [norm_neg,Real.norm_eq_abs]
      exact ((h.uniform (by omega) _ hw).trans ht.point).trans_lt (by norm_num)
    have hs : HasSum (fun i : ℕ => (-f t)^i) (1- -f t)⁻¹ := hasSum_geometric_of_norm_lt_one hn
    simpa only [Finset.sum_range_one,pow_zero,sub_neg_eq_add] using
      (hasSum_nat_add_iff' (f := fun i : ℕ => (-f t)^i) 1).mpr hs
  have hh := add (f := fun t => (1+f t)⁻¹-1) ⟨_,hu⟩ (const m 1)
  simpa using hh

end InOrder
end Vacuum.Fixed.Zonal.Change
