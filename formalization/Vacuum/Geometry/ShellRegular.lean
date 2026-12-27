module

public import Vacuum.Geometry.ShellIntegrated
public import Vacuum.Geometry.SpinRegular
public import Vacuum.Geometry.BoxGauss

/-!
Continuity and first derivatives of the actual unweighted currents and
the conormal correction. The full shell current is continuous on a
regular patch including u=0.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Set MeasureTheory

theorem Lorentz.div_cont {M : Lorentz} {x : Vec} {X : Vec → Vec}
    (hx : x ∈ M.domain) (h : ContDiffAt ℝ 1 X x) :
    ContinuousAt (M.divergence X) x := by
  have hc (i : Fin 4) : ContinuousAt (fun y => M.cov id (axis i) X y i) x := by
    have hd := h.continuousAt_fderiv (by simp)
    have hg := (M.Γ_c1 hx).continuousAt
    have ha : ContinuousAt (fun y => M.cov id (axis i) X y) x := by
      simp only [Lorentz.cov,D_id,id_eq]
      exact (hd.clm_apply continuousAt_const).add
        ((hg.clm_apply continuousAt_const).clm_apply h.continuousAt)
    exact (continuous_apply i).continuousAt.comp ha
  unfold divergence
  simp only [Fin.sum_univ_four]
  exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)

namespace Spin.Shell

def currentPart (M : Lorentz) (E : Tetrad) (i : Slot) :=
  pairCurrent E (left (W M E) i) (right (W M E) (correction M E) i)

def uv := ratio (coord 0) (coord 1)

structure RegularPatch (M : Lorentz) (E : Tetrad) (a b : Vec) : Prop where
  ordered : a ≤ b
  chart : ∀ x ∈ Icc a b, NormalizedAt M E x
  metric : ∀ x ∈ Icc a b, ContDiffAt ℝ 3 M.g x

variable {M : Lorentz} {E : Tetrad} {x a b : Vec}
variable (h : RegularPatch M E a b)

namespace RegularPatch

include h

theorem domain : Icc a b ⊆ M.domain := fun x hx => (h.chart x hx).here.inside

theorem correction_reg (hx : x ∈ Icc a b) :
    ContDiffAt ℝ 1 (correction M E) x := by
  apply correction_regular (h.domain hx)
  · exact (h.metric x hx).of_le (by norm_num)
  · convert (h.chart x hx).regular using 1
    norm_num

theorem curv_reg (hx : x ∈ Icc a b) (i : Fin 5) :
    ContDiffAt ℝ 1 (fun y => W M E y i) x := by
  apply W_regular (h.domain hx)
  · exact (h.metric x hx).of_le (by norm_num)
  · exact fun i => ((h.chart x hx).regular i).of_le (by norm_num)

theorem right_reg (hx : x ∈ Icc a b) (i : Slot) :
    ContDiffAt ℝ 1 (right (W M E) (correction M E) i) x := by
  unfold right
  by_cases hi : i=1
  · simp only [hi,ite_true]; exact (h.curv_reg hx _).sub (h.correction_reg hx)
  · simp only [ite_eq_right hi,sub_zero]; exact h.curv_reg hx _

theorem part_reg (hx : x ∈ Icc a b) (i : Slot) :
    ContDiffAt ℝ 1 (currentPart M E i) x :=
  pair_regular (h.curv_reg hx _) (h.right_reg hx i)
    (fun j => ((h.chart x hx).regular j).of_le (by norm_num))

theorem part_cont (i : Slot) :
    ContinuousOn (currentPart M E i) (Icc a b) :=
  fun _ hx => (h.part_reg hx i).continuousAt.continuousWithinAt

theorem part_div_cont (i : Slot) :
    ContinuousOn (M.divergence (currentPart M E i)) (Icc a b) :=
  fun _ hx => (Lorentz.div_cont (h.domain hx) (h.part_reg hx i)).continuousWithinAt

theorem part_entry_cont (i j : Slot) :
    ContinuousOn (fun y => currentPart M E i y j) (Icc a b) :=
  (continuous_apply j).comp_continuousOn (h.part_cont i)

theorem ratio_cont : ContinuousOn uv (Icc a b) :=
  (continuous_apply 0).continuousOn.div (continuous_apply 1).continuousOn
    (fun y hy => (lt_of_lt_of_le zero_lt_one (h.chart y hy).scale).ne')

theorem weight_cont (C : Cutoff) (i : Slot) :
    ContinuousOn (fun y => C.weights (coord 0) (coord 1) y i) (Icc a b) :=
  (continuous_apply 1).continuousOn.mul ((C.F_continuous i).comp_continuousOn h.ratio_cont)

theorem current_cont (C : Cutoff) : ContinuousOn (shellCurrent M E C) (Icc a b) := by
  have hh (i : Slot) := (h.weight_cont C i).smul (h.part_cont i)
  unfold shellCurrent physicalCurrent weighted
  simp only [Fin.sum_univ_four]
  exact (((hh 0).add (hh 1)).add (hh 2)).add (hh 3)

theorem current_diff (C : Cutoff) (hx : x ∈ Icc a b) (hn : x 0 ≠ 0) :
    DifferentiableAt ℝ (shellCurrent M E C) x := by
  have he := h.chart x hx
  exact he.weighted_diff ((he.chart hn).weight_diff C) (he.W_diff (h.metric x hx))
    he.correction_diff

theorem conormal_cont : ContinuousOn (conormalSquare (correction M E)) (Icc a b) := by
  intro x hx
  have hd (i : Fin 4) : ContinuousAt
      (fun y => Complex.normSq (D (axis i) (correction M E) y)) x :=
    (square_regular (D_regular (axis i) (h.correction_reg hx)
      (m:=0) (by simp))).continuousAt
  exact ((((continuous_apply 0).continuousAt.pow 2).mul (hd 0)).add
    (hd 2) |>.add (hd 3)).continuousWithinAt

theorem conormal_integrable :
    Integrable (conormalSquare (correction M E)) (M.volumeOn (Icc a b)) := by
  rw [M.physical_integrable measurableSet_Icc h.domain]
  exact ((M.volumeContinuous h.domain).mul h.conormal_cont).integrableOn_compact isCompact_Icc

end RegularPatch
end Spin.Shell
end Vacuum.Geometry
