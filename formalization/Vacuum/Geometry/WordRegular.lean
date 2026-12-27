module

public import Vacuum.Geometry.ShellReserve
import Mathlib.Tactic.Ring

/-!
Continuity up to a signed face and absolute integrability of the
physical divergence after a finite word. The weighted current need
only be differentiable away from u=0.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter Set MeasureTheory Shell

def wordPart (J : List Mode) (M : Lorentz) (E : Tetrad) (i : Slot) :=
  pairCurrent E (left (curvatureWord J M E) i)
    (right (curvatureWord J M E) (correctionWord J M E) i)

def wordPartDiv (J : List Mode) (M : Lorentz) (E : Tetrad) (C : Cutoff) (i : Slot) (x : Vec) :=
  let X := wordPart J M E i
  C.weights (coord 0) (coord 1) x i * M.divergence X x +
    X x 1 * C.F (uv x) i + C.dF (uv x) i * (X x 0 - X x 1 * uv x)

variable {M : Lorentz} {E : Tetrad} {x a b : Vec} {J : List Mode}

theorem Reserve.part (h : Reserve M E J.length x) (i : Slot) :
    ContDiffAt ℝ 1 (wordPart J M E i) x :=
  pair_regular (contDiffAt_pi.mp h.curvature i.castSucc) (h.right_reg i)
    (fun j => (h.regular j).of_le (by norm_num))

namespace SmoothBox

variable (h : SmoothBox M E J.length a b)
include h

theorem part_cont (i : Slot) : ContinuousOn (wordPart J M E i) (Icc a b) :=
  fun _ hx => ((h.reserve hx).part i).continuousAt.continuousWithinAt

theorem part_entry_cont (i j : Slot) :
    ContinuousOn (fun y => wordPart J M E i y j) (Icc a b) :=
  (continuous_apply j).comp_continuousOn (h.part_cont i)

theorem part_div_cont (i : Slot) :
    ContinuousOn (M.divergence (wordPart J M E i)) (Icc a b) :=
  fun _ hx => (Lorentz.div_cont (h.domain hx) ((h.reserve hx).part i)).continuousWithinAt

theorem word_cont (C : Cutoff) : ContinuousOn (wordCurrent J C M E) (Icc a b) := by
  have ht (i : Slot) := (h.weight_cont C i).smul (h.part_cont i)
  unfold wordCurrent weighted
  simp only [Fin.sum_univ_four]
  exact (((ht 0).add (ht 1)).add (ht 2)).add (ht 3)

theorem word_diff (C : Cutoff) (hx : x ∈ Icc a b) (hn : x 0 ≠ 0) :
    DifferentiableAt ℝ (wordCurrent J C M E) x := by
  have he := h.chart x hx
  exact he.weighted_diff ((he.chart hn).weight_diff C)
    (differentiableAt_pi.mp ((h.reserve hx).curvature.differentiableAt one_ne_zero))
    ((h.reserve hx).repair.differentiableAt one_ne_zero)

theorem wordPart_integrable (C : Cutoff) (i : Slot) :
    IntegrableOn (wordPartDiv J M E C i) (Icc a b) volume := by
  have h₁ := (h.weight_cont C i).mul (h.part_div_cont i)
  have h₂ := (h.part_entry_cont i 1).mul ((C.F_continuous i).comp_continuousOn h.ratio_cont)
  have h₃ := (h.part_entry_cont i 0).sub ((h.part_entry_cont i 1).mul h.ratio_cont)
  exact ((h₁.add h₂).integrableOn_compact isCompact_Icc).add
    ((h.derivative_integrable C i).mul_continuousOn h₃ isCompact_Icc)

theorem word_split (C : Cutoff) (hx : x ∈ Icc a b) (hn : x 0 ≠ 0) :
    M.divergence (wordCurrent J C M E) x = ∑ i, wordPartDiv J M E C i x := by
  have hh := (h.chart x hx).chart hn
  let k := C.weights (coord 0) (coord 1)
  let X := fun i => wordPart J M E i
  have hk (i : Slot) := hh.weight_diff C i
  have hd (i : Slot) := ((h.reserve hx).part i).differentiableAt one_ne_zero
  change M.divergence (fun y => ∑ i, k y i • X i y) x = _
  rw [M.div_sum (X:=fun i y => k y i • X i y) (fun i _ => (hk i).fun_smul (hd i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [M.div_weight (hk i) (hd i),hh.weight_deriv]
  simp only [wordPartDiv,uv,D,ContinuousLinearMap.fderiv,coord_apply]
  ring

theorem word_integrable (C : Cutoff) :
    IntegrableOn (M.divergence (wordCurrent J C M E)) (Icc a b) volume := by
  have hi := integrable_finsetSum (μ:=volume.restrict (Icc a b)) Finset.univ
    (f:=wordPartDiv J M E C) (fun i _ => h.wordPart_integrable C i)
  have hn : ∀ᵐ x ∂volume.restrict (Icc a b), x 0 ≠ 0 := by
    apply ae_restrict_of_ae
    rw [volume_pi]
    exact Measure.ae_eval_ne _ _ _
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc,hn] with x hx hu
  exact (h.word_split C hx hu).symm

end SmoothBox
end Vacuum.Geometry.Spin.Spherical.Calc
