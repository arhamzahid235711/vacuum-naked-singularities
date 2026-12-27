module

public import Vacuum.Geometry.CollarMass
public import Vacuum.Geometry.FrontCoercive
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Physical lower bound on the shifted front. The determinant
bound is extended from signed conormal estimates by one-sided
continuity of the actual metric. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell
open scoped Topology

variable {M N : Lorentz} {E F : Tetrad} {a b e B : ℝ} {n : ℕ}
  {x : Vec} {w : RayLabels}

theorem density_on_front (hn : 6 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {M E a b e B}, RayBudget n M E (RatioBand.strip a b) e B →
      SignedBand a b → 0 ≤ B → B ≤ δ →
      ∀ w ∈ chartLabels, 1/64 ≤ M.volumeDensity (atRatio 0 w) := by
  obtain ⟨δ,hδ,hd⟩ := small_geometry hn
  refine ⟨δ,hδ,?_⟩
  intro M E a b e B h hs hB hb w hw
  have hv : 0 < w.1 := zero_lt_one.trans_le hw.1.1
  have hm := h.toSmoothPiece.domain (atRatio_mem hs.zero hw)
  have ht : Continuous (fun s => atRatio s w) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [atRatio,place] <;> fun_prop
  have hh := (M.volume_regular hm).continuousAt.comp (f:=fun s => atRatio s w) ht.continuousAt
  apply ge_of_tendsto (hh.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
  filter_upwards [Ioc_mem_nhdsGT (show 0 < b by linarith only [hs.join])] with s hs'
  have hx := atRatio_mem (show s ∈ Icc a b from ⟨hs.zero.1.trans hs'.1.le,hs'.2⟩) hw
  exact (hd h hs hB hb _ hx (mul_ne_zero hs'.1.ne' hv.ne')).density_lower
    (h.chart _ hx) (hs.full hx)

theorem front_zero (w : RayLabels) : atRatio 0 w 0 = 0 := zero_mul _

theorem raw_positive (h : FrontAt M E x) (hv : 0 ≤ x 1) (n : ℕ) (C : Cutoff) :
    0 ≤ M.volumeDensity x * sloped 0 (hierarchy n C M E x) := by
  have hm := (M.volume_pos h.here.inside).le
  have he (y : Vec) : sloped 0 y = y 0 := by simp [sloped]
  rw [he,hierarchical_u h]
  exact mul_nonneg hm (mul_nonneg hv (Finset.sum_nonneg fun _ _ => uDensity_nonneg ..))

theorem positive_front (hw : Window n M N E F a b) (hs : SignedBand a b)
    (hm : ∀ x ∈ RatioBand.strip a b, x 0 = 0 → FrontAt M E x)
    (ho : ∀ x ∈ RatioBand.strip a b, x 0 = 0 → FrontAt N F x)
    (C : Cutoff) (w : RayLabels) (hy : w ∈ wide) :
    0 ≤ faceValue n C M E (sloped 0) (atRatio 0 w) := by
  obtain ⟨D,hD,hd⟩ := collar_jacobian
  have ht : axialCovector (-sloped 0) :=
    fun x hx y => congrArg Neg.neg (axial_slope 0 x hx y)
  have hi := wide_at hs.zero hy
  have hv := zero_le_one.trans hy.1.1
  have he := cover_bound ht hD hd hw hs.first hs.last C (A:=0) le_rfl hi
  have hn (y : Vec) : (-sloped 0) y = -(sloped 0 y) := rfl
  simp only [hn,mul_neg,neg_nonpos,mul_zero] at he
  apply he
  · intro hu
    exact raw_positive (hm _ ((window_square _ _).subset ⟨hu,hi⟩) (front_zero w)) hv n C
  intro hu
  exact raw_positive (ho _ hu (by rw [change_u,front_zero])) (by rw [change_v]; exact hv) n C

end Vacuum.Geometry.Spin.Spherical.Launch
