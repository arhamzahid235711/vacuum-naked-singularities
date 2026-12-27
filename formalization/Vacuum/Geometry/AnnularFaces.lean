module

public import Vacuum.Geometry.NullLabels
import Mathlib.Tactic.Linarith

/-! Exact decomposition into incoming clock cuts and exterior
ratio input. The zero-length half at the first signed estimate has
no unaccounted boundary. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell

variable {M N : Lorentz} {E F : Tetrad} {a b c t : ℝ} {n : ℕ}

theorem clock_add (h : SmoothPiece M E n (window a b)) (ht : t ∈ doubled)
    (hc : c ∈ Icc a b) (C : Cutoff) :
    clockFlux n C M E a c t + clockFlux n C M E c b t = clockFlux n C M E a b t := by
  have hs : clockDomain a c ∪ clockDomain c b = clockDomain a b := by
    rw [clockDomain,clockDomain,clockDomain,← union_prod,Icc_union_Icc_eq_Icc hc.1 hc.2]
  have hi : IntegrableOn (clockValue n C M E t) (clockDomain a b) :=
    (clock_cont h ht C).integrableOn_compact (clock_compact ..)
  rw [← hs] at hi
  have hd : AEDisjoint volume (clockDomain a c) (clockDomain c b) := by
    have hh : volume (clockDomain c c) = 0 := by
      rw [clockDomain,Measure.volume_eq_prod ℝ Point,Measure.prod_prod,Icc_self,
        measure_singleton,zero_mul]
    apply measure_mono_null _ hh
    intro p hy
    exact ⟨⟨hy.2.1.1,hy.1.1.2⟩,hy.1.2⟩
  exact ((setIntegral_union₀ hd (clock_compact ..).measurableSet.nullMeasurableSet
    (hi.mono_set subset_union_left) (hi.mono_set subset_union_right)).symm.trans
      (by rw [hs]; rfl))

theorem signed_face (n : ℕ) (C : Cutoff) (M : Lorentz) (E : Tetrad) (a b t : ℝ) :
    Wedge.ratio.face M (localize (hierarchy n C M E)) (Round.base a) (top b) 0 t =
      signedFlux n C M E t := ratio_face ..

theorem negative_faces (n : ℕ) (C : Cutoff) (M : Lorentz) (E : Tetrad) (a : ℝ) :
    annularFaces a 0 M (hierarchy n C M E) =
      normalFlux n C M E - signedFlux n C M E a +
      (clockFlux n C M E a 0 2 - clockFlux n C M E a 0 1) := by
  unfold annularFaces outerFlux Wedge.change
  rw [signed_face,signed_face,clock_face,clock_face,clock_face,clock_face,clock_zero,
    clock_zero,sub_self,add_zero]
  rfl

theorem annular_faces (h : SmoothPiece M E n (window a b)) (hs : SignedBand a b)
    (C : Cutoff) :
    annularFaces a b M (hierarchy n C M E) =
      signedFlux n C M E b - signedFlux n C M E a +
      (clockFlux n C M E a b 2 - clockFlux n C M E a b 1) := by
  have hl : (1:ℝ) ∈ doubled := left_mem_Icc.mpr (by norm_num)
  have hr : (2:ℝ) ∈ doubled := right_mem_Icc.mpr (by norm_num)
  unfold annularFaces outerFlux Wedge.change
  rw [signed_face,signed_face,clock_face,clock_face,clock_face,clock_face,
    ← clock_add h hr hs.zero,← clock_add h hl hs.zero]
  change signedFlux n C M E b - signedFlux n C M E a + (clockFlux n C M E a 0 2 - clockFlux n C M E a 0 1) +
    (clockFlux n C M E 0 b 2 - clockFlux n C M E 0 b 1) = _
  abel

end Vacuum.Geometry.Spin.Spherical.Launch
