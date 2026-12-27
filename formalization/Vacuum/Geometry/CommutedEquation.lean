module

public import Vacuum.Geometry.ShellClassical
import Mathlib.Tactic.Abel

/-!
Reassembly after arbitrary Lie words. The signed physical equation
has just four contributions: the lifted algebraic products, the
exceptional correction commutator, the principal defect commutator,
and the physical derivatives of the scalar word inserted in pair one.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter Shell
open scoped Topology

def curvatureWord (J : List Mode) (M : Lorentz) (E : Tetrad) :=
  Lie.lifted (words J) (W M E)

def correctionWord (J : List Mode) (M : Lorentz) (E : Tetrad) :=
  scalarWord J (correction M E)

namespace ClassicalAt

variable {M : Lorentz} {E : Tetrad} {x : Vec} {J : List Mode}
variable (h : ClassicalAt M E J.length x)
include h

theorem curvature_diff : DifferentiableAt ℝ (curvatureWord J M E) x := by
  have hs : ∀ g ∈ words J, Lie.Smooth g (1+(words J).length-1) x :=
    fun g hg => ((ready J h.inside.1).smooth g hg).weaken (by omega)
  have hn : ContDiffAt ℝ (↑(1+(words J).length:ℕ)) (W M E) x :=
    h.W_reg.of_le (Nat.cast_le.mpr (by simp [words]; omega))
  exact (Lie.lifted_reg (words J) 1 hs hn).differentiableAt (by simp)

theorem correction_diff : DifferentiableAt ℝ (correctionWord J M E) x :=
  (scalar_reg J (n:=1) h.inside h.P_reg (by omega)).differentiableAt (by simp)

theorem residual_transport :
    Lie.transported (words J) (Lie.residual M spacetime E field (W M E)) x =
      Lie.transported (words J) (source M E) x +
        Lie.transported (words J) (Repair.exceptional (correction M E)) x -
        Lie.transported (words J) (Lie.principalPart (E-field) (W M E)) x := by
  rw [← transport_add J h.inside h.source_reg h.exceptional_reg,
    ← transport_sub J h.inside (h.source_reg.add h.exceptional_reg) h.principal_reg]
  apply Lie.transported_congr
  filter_upwards [h.source_near] with y hy
  simp only [hy,Lie.residual,sub_add_cancel]

theorem drift_transport :
    Defect.error J (velocity E,W M E) x =
      Lie.transported (words J) (Lie.principalPart (E-field) (W M E)) x -
        Lie.principalPart (E-field) (curvatureWord J M E) x := by
  have hu : ∀ᶠ y in 𝓝 x, y 0 ≠ 0 := (continuous_apply 0).continuousAt.eventually_ne h.off
  have he : Lie.principalPart (Defect.drift (velocity E)) (W M E) =ᶠ[𝓝 x]
      Lie.principalPart (E-field) (W M E) := hu.mono fun _ hy => principal_velocity E hy _
  dsimp only [Defect.error]
  rw [Lie.transported_congr (words J) he,principal_velocity E h.off]
  rfl

theorem corrected_commuted :
    rowDifference E (curvatureWord J M E) (correctionWord J M E) x =
      Lie.transported (words J) (source M E) x +
        Repair.error J (correction M E) x - Defect.error J (velocity E,W M E) x +
        inserted E (correctionWord J M E) x := by
  have hc := commuted J h.inside.1 h.toFrameTwo h.vacuum h.metric
    (fun i => (h.tetrad i).of_le (Nat.cast_le.mpr (by omega)))
  rw [corrected_split h.incoming h.curvature_diff h.correction_diff,h.drift_transport]
  unfold curvatureWord correctionWord
  rw [hc,h.residual_transport,Repair.identity]
  abel

end ClassicalAt
end Vacuum.Geometry.Spin.Spherical.Calc
