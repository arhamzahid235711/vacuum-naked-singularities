module

public import Vacuum.Geometry.AnnularTile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Regular-patch transfer of all Weyl slots, including the
extreme slot. The raw squared conormal powers for slots 0 and 1–4
are 7/3 and 1/3. No pointwise improvement of the most singular
curvature is needed. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory RatioBand Round Filter Set Shell Complex
open scoped Topology

def pointPower (i : Fin 5) : ℝ := if i=0 then 7/3 else 1/3

namespace AnnularTail

variable {M : ℕ → Lorentz} {E : ℕ → Tetrad} {a b B : ℝ} {n k : ℕ}
  {K : Set Vec} (s : AnnularTail M E a b B n k)

include s

theorem point : ∀ᶠ j in atTop, ∀ x ∈ RatioBand.strip a b, x 0 ≠ 0 →
    ClassicalAt (M j) (E j) n x ∧
    geometrySum (k+3) (M j) (E j) x ≤ geometryCost (k+3)*B^2 := by
  filter_upwards [s.high] with j hj x hx hn
  obtain ⟨hm,hv,hf,_,hg⟩ := hj
  have hh := hm.annular_chart hv hf
  exact ⟨hh _ hx hn,geometry_sobolev hh hg (by linarith only [s.lower,s.upper])
    s.order hx hn⟩

omit s in
theorem weyl_weight (k : ℕ) (i : Fin 5) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : ℕ → Lorentz} {E : ℕ → Tetrad} {a b B : ℝ} {n : ℕ},
      AnnularTail M E a b B n k →
      ∀ᶠ j in atTop, ∀ x ∈ RatioBand.strip a b, x 0 ≠ 0 →
        weightedSum (k+2) (pointPower i) (fun y => W (M j) (E j) y i) x ≤ C*B^2 := by
  cases i using Fin.cases with
  | zero =>
    refine ⟨|fullCost (k+2) (4/3)|,abs_nonneg _,?_⟩
    intro M E a b B n h
    filter_upwards [h.high] with j hj x hx hn
    exact (hj.1.extreme_point (by linarith only [h.lower]) h.upper h.order
      hj.2.2.2.1 hx hn).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  | succ i =>
    obtain ⟨C,hC,he⟩ := point_claim (k+2) i
    refine ⟨C*2,by positivity,?_⟩
    intro M E a b B n h
    filter_upwards [h.high] with j hj x hx hn
    obtain ⟨hm,hv,hf,hw,hg⟩ := hj
    have hh := he hm (hm.annular_chart hv hf) h.left h.lower h.upper h.right h.order
      (sq_nonneg _) (sq_nonneg _) hw hg (U1.threshold_le _ h.nonneg h.size) _ hx hn
    simpa only [pointPower,Fin.succ_ne_zero,↓reduceIte,mul_assoc,two_mul] using hh

variable (hc : IsCompact K) (hs : K ⊆ RatioBand.strip a b) (hx : ∀ x ∈ K, x 0 ≠ 0)

include hc hs hx

theorem weyl (i : Fin 5) (L : ℂ →L[ℝ] ℝ) :
    Ordinary (k+2) (fun j => L ∘ (fun y => W (M j) (E j) y i)) K := by
  apply ordinary_of_sumSq L hc hx
  · filter_upwards [s.high] with j hj x h
    have := s.order
    exact (hj.1.slot_smooth i _ (hs h)).of_le (Nat.cast_le.mpr (by omega))
  obtain ⟨C,hC,he⟩ := weyl_weight k i
  have hr (x : Vec) (h : x ∈ K) := RatioBand.annulus (RatioBand.subset s.left s.right
    (hs h)) (hx x h)
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn (f:=mag (-pointPower i))
    (fun x h => (mag_reg _ (hr x h).inside (hx _ h) (n:=1)).continuousAt.continuousWithinAt)
  refine ⟨D*(C*B^2),?_⟩
  filter_upwards [he s] with j hj x h
  have hm := (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hD _ h :
    |mag (-pointPower i) x| ≤ D)
  have hh := mul_le_mul hm (hj _ (hs h) (hx x h)) (weightedSum_nonneg ..)
    ((mag_nonneg ..).trans hm)
  rw [weightedSum,← mul_assoc,mag_cancel (hr x h),one_mul] at hh
  exact hh

end AnnularTail

end Vacuum.Geometry.Spin.Spherical.Calc
