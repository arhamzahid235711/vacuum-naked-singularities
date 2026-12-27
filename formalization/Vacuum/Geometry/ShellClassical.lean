module

public import Vacuum.Geometry.CorrectedEquation
public import Vacuum.Geometry.OpticalFront
public import Vacuum.Geometry.ShellIntegrated
import Mathlib.Tactic.NormNum

/-!
Qualitative hypotheses for finite-order commutation in the signed
optical gauge away from the front. No auxiliary drift or residual
fields are prescribed. Both are computed from the physical fields.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter Shell
open scoped Topology ContDiff

def velocity (E : Tetrad) : Defect.Drift := fun i j x =>
  if j=0 then (E-field) i x 0 / x 0 else (E-field) i x j

structure ClassicalAt (M : Lorentz) (E : Tetrad) (n : ℕ) (x : Vec) : Prop
    extends NormalizedAt M E x where
  annulus : Annular x
  vacuum : M.IsVacuum
  metric : ContDiffAt ℝ (↑(n+3 : ℕ)) M.g x
  tetrad : ∀ i, ContDiffAt ℝ (↑(n+2 : ℕ)) (E i) x
  fixed : ∀ᶠ y in 𝓝 x, E 0 y = axis 0

variable {M : Lorentz} {E : Tetrad} {x : Vec} {n : ℕ}

theorem Annular.off (h : Annular x) : x 0 ≠ 0 := fun e => h.band.ne (by rw [e,zero_div])

theorem velocity_eq (E : Tetrad) (hu : x 0 ≠ 0) (i : Slot) :
    Defect.drift (velocity E) i x = (E-field) i x := by
  unfold Defect.drift
  conv_rhs => rw [← vec_expand ((E-field) i x)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j=0
  · simp [velocity,conormal,hj,smul_smul,hu]
  · simp [velocity,conormal,hj]

theorem principal_velocity (E : Tetrad) (hu : x 0 ≠ 0) (Y : Vec → Pack) :
    Lie.principalPart (Defect.drift (velocity E)) Y x =
      Lie.principalPart (E-field) Y x := by
  apply congrArg Lie.symbol
  funext i
  simp only [Lie.rawJet,velocity_eq E hu]

namespace ClassicalAt

variable (h : ClassicalAt M E n x)
include h

theorem inside : x ∈ patch := h.annulus.inside

theorem off : x 0 ≠ 0 := h.annulus.off

theorem W_reg : ContDiffAt ℝ (↑(n+1:ℕ)) (W M E) x := by
  refine contDiffAt_pi.mpr (W_regular h.here.inside ?_
    (fun i => (h.tetrad i).of_le (Nat.cast_le.mpr (by omega))))
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,add_assoc,show (1:WithTop ℕ∞)+1+1 = 3 by norm_num]
    using h.metric

theorem P_reg : Repair.test n (correction M E) x := by
  refine correction_regular h.here.inside ?_ ?_
  · rw [← Nat.cast_succ]
    exact h.metric.of_le (Nat.cast_le.mpr (by omega))
  · rw [← Nat.cast_succ]
    exact h.tetrad

theorem defect_reg (i : Slot) : ContDiffAt ℝ n ((E-field) i) x :=
  ((h.tetrad i).of_le (Nat.cast_le.mpr (by omega))).sub (field_regular h.inside.1 _ i)

theorem velocity_reg (i j : Slot) : ContDiffAt ℝ n (velocity E i j) x := by
  unfold velocity
  by_cases hj : j=0
  · have hc := (contDiffAt_pi.mp (h.defect_reg i) 0).div
      ((coord 0).contDiff.contDiffAt (n:=n)) h.off
    simp only [hj,↓reduceIte]
    exact hc
  · simp only [hj,↓reduceIte]
    exact contDiffAt_pi.mp (h.defect_reg i) j

theorem data : Defect.test n (velocity E,W M E) x := ⟨h.velocity_reg,h.W_reg⟩

theorem principal_reg :
    ContDiffAt ℝ n (Lie.principalPart (E-field) (W M E)) x := by
  exact Lie.principal_regular (by simpa using h.W_reg) h.defect_reg

theorem exceptional_reg :
    ContDiffAt ℝ n (Repair.exceptional (correction M E)) x :=
  Repair.insertion.contDiff.contDiffAt.comp x
    (D_regular _ (show ContDiffAt ℝ (↑(n+1:ℕ)) _ x from h.P_reg) (by simp))

theorem source_near : ∀ᶠ y in 𝓝 x,
    source M E y =
      Lie.algebraic M E y (W M E y) - Lie.algebraic spacetime field y (W M E y) -
      Repair.exceptional (correction M E) y := by
  filter_upwards [patch_open.eventually_mem h.inside,h.optical.optical_near,h.fixed,
    h.metric.eventually (Inputs.finite _)] with y hy ho he hg
  exact source_eq hy ho he h.vacuum (hg.of_le (by simp))

theorem source_reg : ContDiffAt ℝ n (source M E) x := by
  have hw : ContDiffAt ℝ n (W M E) x := h.W_reg.of_le (Nat.cast_le.mpr (by omega))
  have ha := Lie.algebraic_regular h.toFrameTwo
    (h.metric.of_le (by rw [← Nat.cast_succ]; exact Nat.cast_le.mpr (by omega)))
    (fun i => (h.tetrad i).of_le (by rw [← Nat.cast_succ]; exact Nat.cast_le.mpr (by omega))) hw
  have hb := Lie.algebraic_regular (frame h.inside.1) (form_regular x _) (field_regular h.inside.1 _) hw
  exact ((ha.sub hb).sub h.exceptional_reg).congr_of_eventuallyEq h.source_near

end ClassicalAt
end Vacuum.Geometry.Spin.Spherical.Calc
