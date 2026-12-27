module

public import Vacuum.Geometry.MarkedCurvature
public import Vacuum.Geometry.TwoForm
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-!
The actual curvature difference evaluated on two fixed ambient last slots
has zero stress flux through the marked initial cone. The proof does not
assume that its incoming extreme component vanishes.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Launch.MarkedAgreement

variable {M M' : Lorentz} {C : Launch M} {C' : Launch M'} {a : Fin 2 → Label}
    {U : Set Pars} {p : Pars} (e : MarkedAgreement C C' a U)
include e

/-- Curvature of the first launch minus the curvature pulled back by
the marked frame identification, as a skew endomorphism in the first
ambient tangent space. -/
def curvatureGap (hp : p ∈ U) (X Y : Vec) : Operator :=
  let E := (e.identify hp).toContinuousLinearEquiv
  M.curvatureEnd (C.σ p) X Y -
    E.symm.toContinuousLinearMap.comp
      ((M'.curvatureEnd (C'.σ p) (E X) (E Y)).comp E.toContinuousLinearMap)

theorem gap_form (hp : p ∈ U) (X Y u v : Vec) :
    M.form (C.σ p) (e.curvatureGap hp X Y) u v =
      M.rm (C.σ p) u v X Y -
      M'.rm (C'.σ p) (e.identify hp u) (e.identify hp v) (e.identify hp X) (e.identify hp Y) := by
  let E := e.identify hp
  let A := M'.curvatureEnd (C'.σ p) (E X) (E Y)
  change M.g (C.σ p) (M.curvatureEnd (C.σ p) X Y u - E.symm (A (E u))) v = _
  have h := e.identify_metric hp (E.symm (A (E u))) v
  change M'.g _ (E (E.symm (A (E u)))) (E v) = _ at h
  rw [LinearEquiv.apply_symm_apply] at h
  rw [map_sub, sub_apply, ← h, ← M.curvatureEnd_form (e.left _ hp).cut.inside,
    ← M'.curvatureEnd_form (e.right _ hp).cut.inside]
  rfl

theorem gap_skew (hp : p ∈ U) (X Y : Vec) :
    M.Skew (C.σ p) (e.curvatureGap hp X Y) := by
  intro u v
  rw [M.g_symm (e.left _ hp).cut.inside u]
  change M.form _ _ u v + M.form _ _ v u = 0
  rw [e.gap_form, e.gap_form, M.rm_skew _ v u, M'.rm_skew _ (e.identify hp v) (e.identify hp u)]
  ring

theorem gap_tangent (hp : p ∈ U) (X Y : Vec) (d i : TDir) :
    M.form (C.σ p) (e.curvatureGap hp X Y) (D (param a d) C.σ p)
      (D (param a i) C.σ p) = 0 := by
  have h := e.gap_form hp X Y (C.slot a (.tan d) p) (C.slot a (.tan i) p)
  rw [e.identify_slot, e.identify_slot, slot, slot, slot, slot, Lorentz.rm, Lorentz.rm,
    ← e.identify_tangent_curvature, e.identify_metric, sub_self] at h
  exact h

theorem gap_mixed (hp : p ∈ U) (X Y : Vec) :
    M.form (C.σ p) (e.curvatureGap hp X Y) (C.K p) (C.otherNormal a p) = 0 := by
  have h := e.gap_form hp X Y (C.slot a (.tan .along) p) (C.slot a .inward p)
  have hK : e.identify hp (C.K p) = C'.K p := e.identify_slot hp (.tan .along)
  have hN : e.identify hp (C.otherNormal a p) = C'.otherNormal a p := e.identify_slot hp .inward
  change M.form _ _ (C.K p) (C.otherNormal a p) = M.rm _ (C.K p) (C.otherNormal a p) X Y -
    M'.rm _ (e.identify hp (C.K p)) (e.identify hp (C.otherNormal a p)) _ _ at h
  rw [hK, hN, Lorentz.rm, Lorentz.rm, ← e.identify_mixed_curvature, e.identify_metric,
    sub_self] at h
  exact h

/-- For all ambient curvature slots X,Y and every multiplier T the
boundary stress paired with the generator vanishes identically. -/
theorem zero_initial_flux (hp : p ∈ U) (X Y T : Vec) :
    M.stress (C.σ p) (e.curvatureGap hp X Y) (C.K p) T = 0 :=
  (e.left _ hp).cut.screen.zero_stress (e.left _ hp).cut.partner (e.gap_skew hp X Y)
    (e.gap_mixed hp X Y) (fun i => e.gap_tangent hp X Y .along (.cross i))
    (fun i j => e.gap_tangent hp X Y (.cross i) (.cross j)) T

end Vacuum.Geometry.Launch.MarkedAgreement
