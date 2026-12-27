module

public import Vacuum.Geometry.PolarExample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Simultaneous shell norms with zero amplitude on every actual polar
tile. The metric volume is nonzero on each nondegenerate box.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.Reference

open Shell Set Filter MeasureTheory

def fullBox : Set Vec := {x | |x 0| ≤ 1/4 ∧ x 1 ∈ Icc (1:ℝ) 2}

structure Tile (a b : Vec) : Prop where
  strict : ∀ i, a i < b i
  width : Icc a b ⊆ fullBox

variable {x a b : Vec} {D : ℝ} {K : Set Vec}

theorem width_ratio (h : x ∈ fullBox) : |x 0/x 1| ≤ 1/3 := by
  have hp := zero_lt_one.trans_le h.2.1
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith [h.1,h.2.1]

theorem full_inside : fullBox ⊆ patch := by
  intro x h
  have hp := zero_lt_one.trans_le h.2.1
  have ht := (div_le_iff₀ hp).mp ((le_abs_self _).trans (width_ratio h))
  exact ⟨show 0 < x 1-x 0 from by linarith,hp⟩

theorem zero_high : MixedHigh (fun _ => 0) 0 := by
  refine ⟨measurable_const,fun _ => le_rfl,fun _ => 0,integrable_zero _ _ _,by simp,?_⟩
  exact Eventually.of_forall fun _ => ⟨le_rfl,Eventually.of_forall fun _ =>
    ⟨integrable_zero _ _ _,by simp⟩⟩

theorem zero_low : MixedLow (fun _ _ => 0) 0 :=
  ⟨measurable_const,fun _ _ => le_rfl,le_rfl,Eventually.of_forall fun _ =>
    ⟨integrable_zero _ _ _,by simp⟩⟩

namespace Tile

variable (h : Tile a b)
include h

theorem ordered : a ≤ b := fun i => (h.strict i).le

theorem domain : Icc a b ⊆ spacetime.domain := fun _ hx => (full_inside (h.width hx)).1

theorem smooth (n : ℕ) : SmoothBox spacetime field n a b :=
  ⟨⟨h.ordered,fun _ hx => normalized (h.width hx).2.1 (width_ratio (h.width hx)),
    fun _ _ => form_regular _ _⟩,fun _ _ => form_regular _ _,
    fun _ hx => field_regular (h.domain hx) _⟩

theorem positive_volume : 0 < spacetime.volumeOn (Icc a b) (Icc a b) := by
  have ha : volume.restrict (Icc a b) ≪ spacetime.volumeOn (Icc a b) := by
    apply withDensity_absolutelyContinuous' (spacetime.volumeMeasurable measurableSet_Icc h.domain)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact (ENNReal.ofReal_pos.mpr (spacetime.volume_pos (h.domain hx))).ne'
  have hv : 0 < volume (Icc a b) := by
    rw [Real.volume_Icc_pi]
    exact pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr (h.strict i))).ne')
  apply pos_of_ne_zero
  intro he
  have ht := ha he
  rw [Measure.restrict_apply measurableSet_Icc,inter_self] at ht
  exact hv.ne' ht

theorem norms (n : ℕ) (hk : Icc a b ⊆ K) (hD : 0 ≤ D)
    (hd : ∀ x ∈ K, spacetime.volumeDensity x ≤ D) :
    ShellNorms n spacetime field (spacetime.volumeOn (Icc a b)) K D 0 := by
  let ν := spacetime.volumeOn (Icc a b)
  have ht : ∀ᵐ x ∂ν, x ∈ Icc a b := spacetime.volume_mem measurableSet_Icc
  have hh : InBox ν a b D := ⟨h.ordered,hD,
    spacetime.volume_bound measurableSet_Icc (fun x hx => hd x (hk hx))⟩
  have hv : ν ≤ ENNReal.ofReal D • volume := by
    apply hh.bound.trans
    rw [Measure.le_iff]
    intro S _
    simp only [smul_apply,smul_eq_mul]
    exact mul_le_mul_right (Measure.restrict_le_self S) _
  have hc : curvatureSum n (W spacetime field) =ᵐ[ν] fun _ => 0 :=
    ht.mono fun _ hx => curvatureSum_zero n (h.domain hx)
  have hp : derivativeInput n spacetime field =ᵐ[ν] fun _ => 0 :=
    ht.mono fun _ hx => derivative_zero n (h.domain hx)
  refine ⟨le_rfl,by norm_num,ht.mono (fun _ hx => hk hx),hv,
    (integrable_zero _ _ _).congr hc.symm,?_,(integrable_zero _ _ _).congr hp.symm,?_,
    fun _ => 0,fun _ _ => 0,?_,?_,?_⟩
  · rw [integral_congr_ae hc]; simp
  · rw [integral_congr_ae hp]; simp
  · simpa using zero_high
  · simpa using zero_low
  · filter_upwards [ht,hh.ae_not_front] with x hx hu
    have hm := h.width hx
    exact low_at n ⟨hm.2,div_ne_zero hu (zero_lt_one.trans_le hm.2.1).ne',
      (le_abs_self _).trans (width_ratio hm),(width_ratio hm).trans (by norm_num)⟩

end Tile
end Vacuum.Geometry.Spin.Spherical.Calc.Reference
