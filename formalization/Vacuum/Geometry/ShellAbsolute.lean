module

public import Vacuum.Geometry.ShellRegular
import Mathlib.Tactic.Ring

/-!
Automatic integrability of the curvature density and divergence up to
the signed characteristic front on a regular compact coordinate patch.
No uniform bound on C³ norms is used for the final numerical estimate.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Shell

open Complex Filter Set MeasureTheory

theorem abs_power_box {a b : Vec} (hab : a ≤ b) {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun x : Vec => |x 0| ^ p) (Icc a b) volume := by
  let f : Fin 4 → ℝ → ℝ := fun i => if i=0 then (fun s => |s| ^ p) else fun _ => 1
  let μ : Fin 4 → Measure ℝ := fun i => volume.restrict (Icc (a i) (b i))
  have hf (i : Fin 4) : Integrable (f i) (μ i) := by
    by_cases hi : i=0
    · simp only [f,hi,ite_true]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (hab 0)).mp
        (abs_rpow_integrable hp _ _)
    · simp only [f,ite_eq_right hi]
      exact (continuous_const (y:=(1:ℝ))).integrableOn_Icc
  have he : (fun x : Vec => |x 0| ^ p) = (fun x : Vec => ∏ i, f i (x i)) := by
    funext x
    simp [Fin.prod_univ_four,f]
  unfold IntegrableOn
  rw [he,volume_pi,← pi_univ_Icc,Measure.restrict_pi_pi]
  exact Integrable.fintype_prod hf

theorem singular_box {a b : Vec} (hab : a ≤ b) :
    IntegrableOn (fun x => singular (uv x)) (Icc a b) volume := by
  have hi := abs_power_box hab (p:= -(1/2)) (by norm_num)
  have hc : Continuous (fun x : Vec => |x 1| ^ (1/2:ℝ)) :=
    (continuous_apply 1).abs.rpow_const fun _ => Or.inr (by norm_num)
  have he : (fun x => singular (uv x)) =
      (fun x : Vec => |x 0| ^ (-(1/2):ℝ) * |x 1| ^ (1/2:ℝ)) := by
    funext x
    change |x 0/x 1| ^ (-(1/2):ℝ) = _
    rw [abs_div,Real.div_rpow (abs_nonneg _) (abs_nonneg _),Real.rpow_neg
      (abs_nonneg (x 1)),div_inv_eq_mul]
  rw [he]
  exact hi.mul_continuousOn hc.continuousOn isCompact_Icc

variable {M : Lorentz} {E : Tetrad} {x a b : Vec}
variable (h : RegularPatch M E a b)

namespace RegularPatch

include h

theorem to_physical {f : Vec → ℝ} (hf : IntegrableOn f (Icc a b) volume) :
    Integrable f (M.volumeOn (Icc a b)) := by
  rw [M.physical_integrable measurableSet_Icc h.domain]
  exact hf.continuousOn_mul (M.volumeContinuous h.domain) isCompact_Icc

theorem density_integrable : Integrable (shellDensity M E) (M.volumeOn (Icc a b)) := by
  have hw (i : Fin 5) : ContinuousOn (fun x => normSq (W M E x i)) (Icc a b) :=
    fun _ hx => (square_regular (h.curv_reg hx i)).continuousAt.continuousWithinAt
  have h₁ := (((continuous_power.comp_continuousOn h.ratio_cont).mul
    (hw 0)).add (hw 1)).integrableOn_compact (μ:=volume) isCompact_Icc
  have h₂ := (singular_box h.ordered).mul_continuousOn
    (((hw 2).add (hw 3)).add (hw 4)) isCompact_Icc
  exact h.to_physical (h₁.add h₂)

theorem derivative_integrable (C : Cutoff) (i : Slot) :
    IntegrableOn (fun x => C.dF (uv x) i) (Icc a b) volume := by
  have hh : IntegrableOn (fun x => dH (uv x)) (Icc a b) volume :=
    (show Integrable (fun x => singular (uv x)) (volume.restrict (Icc a b)) from
      singular_box h.ordered).neg.div_const 64
  have h₁ := hh.mul_continuousOn ((C.k_continuous i).comp_continuousOn h.ratio_cont)
    isCompact_Icc
  have h₂ := ((continuous_H.mul (C.dk_continuous i)).comp_continuousOn
    h.ratio_cont).integrableOn_compact (μ:=volume) isCompact_Icc
  exact h₁.add h₂

/-- The expression integrated on the signed box, evaluated arbitrarily
by the explicit formula on its null face. -/
def partDiv (M : Lorentz) (E : Tetrad) (C : Cutoff) (i : Slot) (x : Vec) :=
  let X := currentPart M E i
  C.weights (coord 0) (coord 1) x i * M.divergence X x +
    X x 1 * C.F (uv x) i + C.dF (uv x) i * (X x 0 - X x 1 * uv x)

theorem partDiv_integrable (C : Cutoff) (i : Slot) :
    IntegrableOn (partDiv M E C i) (Icc a b) volume := by
  have h₁ := (h.weight_cont C i).mul (h.part_div_cont i)
  have h₂ := (h.part_entry_cont i 1).mul ((C.F_continuous i).comp_continuousOn h.ratio_cont)
  have h₃ := (h.part_entry_cont i 0).sub ((h.part_entry_cont i 1).mul h.ratio_cont)
  exact ((h₁.add h₂).integrableOn_compact isCompact_Icc).add
    ((h.derivative_integrable C i).mul_continuousOn h₃ isCompact_Icc)

theorem split_divergence (C : Cutoff) (hx : x ∈ Icc a b) (hn : x 0 ≠ 0) :
    M.divergence (shellCurrent M E C) x = ∑ i, partDiv M E C i x := by
  have hh := (h.chart x hx).chart hn
  let k := C.weights (coord 0) (coord 1)
  let X := fun i => currentPart M E i
  have hk (i : Slot) := hh.weight_diff C i
  have hd (i : Slot) := (h.part_reg hx i).differentiableAt (by simp)
  change M.divergence (fun y => ∑ i, k y i • X i y) x = _
  rw [M.div_sum (X:=fun i y => k y i • X i y) (fun i _ => (hk i).fun_smul (hd i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [M.div_weight (hk i) (hd i),hh.weight_deriv]
  simp only [partDiv,uv,D,ContinuousLinearMap.fderiv,coord_apply]
  ring

theorem divergence_integrable (C : Cutoff) :
    Integrable (M.divergence (shellCurrent M E C)) (M.volumeOn (Icc a b)) := by
  apply h.to_physical
  have hi := integrable_finsetSum (μ:=volume.restrict (Icc a b)) Finset.univ
    (f:=partDiv M E C) (fun i _ => h.partDiv_integrable C i)
  have hn : ∀ᵐ x ∂volume.restrict (Icc a b), x 0 ≠ 0 := by
    apply ae_restrict_of_ae
    rw [volume_pi]
    exact Measure.ae_eval_ne _ _ _
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc,hn] with x hx hu
  exact (h.split_divergence C hx hu).symm

theorem regular_current (C : Cutoff) (hs : b 0 ≤ 0 ∨ 0 ≤ a 0) :
    M.RegularCurrent (shellCurrent M E C) a b :=
  ⟨h.ordered,h.domain,hs,h.current_cont C,fun _ => h.current_diff C,h.divergence_integrable C⟩

end RegularPatch
end Vacuum.Geometry.Spin.Shell
