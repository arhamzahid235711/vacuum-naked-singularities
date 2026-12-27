module

public import Vacuum.Geometry.MarkedFrame
import Mathlib.Tactic.LinearCombination

/-!
All connection components in tangential directions are recovered on the
marked open cone. This is an identity of the actual pullback connections
in the null frame, with no arbitrary extension away from the sheet.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Launch

variable {M : Lorentz} (C : Launch M) (a : Fin 2 → Label)

/-- The degenerate first fundamental form of the null hypersurface. -/
def tangentialMetric (i j : TDir) : Pars → ℝ :=
  M.pair C.σ (C.slot a (.tan i)) (C.slot a (.tan j))

/-- Lowered tangential connection coefficients in the four-slot frame. -/
def tangentialConnection (d : TDir) (i j : FSlot) : Pars → ℝ :=
  M.pair C.σ (M.cov C.σ (param a d) (C.slot a i)) (C.slot a j)

variable {C a} {p : Pars}

namespace RegularCut

theorem D_tangentialMetric (h : C.RegularCut a p) (d i j : TDir) :
    D (param a d) (C.tangentialMetric a i j) p =
      C.tangentialConnection a d (.tan i) (.tan j) p +
      C.tangentialConnection a d (.tan j) (.tan i) p := by
  have e := M.D_pair h.cut.inside h.cut.diff (h.cut.D_diff (param a i))
    (h.cut.D_diff (param a j)) (param a d)
  unfold Lorentz.pair at e
  rw [M.g_symm h.cut.inside (D (param a i) C.σ p)] at e
  exact e

theorem connection_symm (h : C.RegularCut a p) (d i : TDir) (j : FSlot) :
    C.tangentialConnection a d (.tan i) j p = C.tangentialConnection a i (.tan d) j p := by
  simp only [tangentialConnection, slot, Lorentz.pair]
  rw [M.cov_torsion h.cut.inside h.cut.c2]

theorem connection_tan (h : C.RegularCut a p) (d i j : TDir) :
    C.tangentialConnection a d (.tan i) (.tan j) p =
      (D (param a d) (C.tangentialMetric a i j) p +
       D (param a i) (C.tangentialMetric a d j) p -
       D (param a j) (C.tangentialMetric a d i) p) / 2 := by
  rw [h.D_tangentialMetric, h.D_tangentialMetric, h.D_tangentialMetric, h.connection_symm i d,
    h.connection_symm j d, h.connection_symm j i]
  ring

theorem connection_inward (h : C.RegularCut a p) (d i : TDir) :
    C.tangentialConnection a d (.tan i) .inward p = match d,i with
      | .along,.along => 0
      | .along,.cross j | .cross j,.along => 2 * C.zeta a j p
      | .cross j,.cross l => -C.conjugateForm a p j l := by
  rcases d with _ | j <;> rcases i with _ | l
  · change M.g _ (M.cov C.σ radial (D radial C.σ) p) (C.otherNormal a p) = 0
    rw [h.cut.zero,map_zero,zero_apply]
  · exact h.cut.torsion_pair l
  · rw [h.connection_symm]
    exact h.cut.torsion_pair j
  · exact h.cut.hess_N j l

theorem connection_from_inward (h : C.RegularCut a p) (d i : TDir) :
    C.tangentialConnection a d .inward (.tan i) p =
      -C.tangentialConnection a d (.tan i) .inward p := by
  rcases i with _ | j
  · exact h.sheet.normal_K (param a d)
  · exact h.sheet.normal_J (param a d) j

theorem connection_inward_inward (h : C.RegularCut a p) (d : TDir) :
    C.tangentialConnection a d .inward .inward p = 0 :=
  h.sheet.normal_N (param a d)

theorem slot_diff (h : C.RegularCut a p) (i : FSlot) :
    DifferentiableAt ℝ (C.slot a i) p := by
  rcases i with d | _
  · exact h.cut.D_diff (param a d)
  · exact h.cut.normal_diff

end RegularCut

namespace MarkedAgreement

variable {M' : Lorentz} {C' : Launch M'} {U : Set Pars} (e : MarkedAgreement C C' a U)
include e

theorem tangentialMetric_eq (hp : p ∈ U) (i j : TDir) :
    C.tangentialMetric a i j p = C'.tangentialMetric a i j p :=
  e.slot_pair_eq hp (.tan i) (.tan j)

theorem tangentialConnection_eq (hp : p ∈ U) (d : TDir) (i j : FSlot) :
    C.tangentialConnection a d i j p = C'.tangentialConnection a d i j p := by
  have hl := e.left _ hp
  have hr := e.right _ hp
  have hi (k : TDir) :
      C.tangentialConnection a d (.tan k) .inward p =
      C'.tangentialConnection a d (.tan k) .inward p := by
    rw [hl.connection_inward, hr.connection_inward]
    cases d <;> cases k <;> simp only [e.zeta_eq hp, e.conjugateForm_eq hp]
  rcases i with i | _ <;> rcases j with j | _
  · have hd (u v w : TDir) :
        D (param a u) (C.tangentialMetric a v w) p =
        D (param a u) (C'.tangentialMetric a v w) p :=
      e.local_D_eq hp (fun _ hq => e.tangentialMetric_eq hq v w) _
    rw [hl.connection_tan, hr.connection_tan, hd, hd, hd]
  · exact hi i
  · rw [hl.connection_from_inward,hr.connection_from_inward, hi]
  · rw [hl.connection_inward_inward,hr.connection_inward_inward]

/-- The two pullback connections agree in the generator and both angular
directions under the pointwise identification of the full null frames. -/
theorem identify_connection (hp : p ∈ U) (d : TDir) (i : FSlot) :
    e.identify hp (M.cov C.σ (param a d) (C.slot a i) p) =
      M'.cov C'.σ (param a d) (C'.slot a i) p :=
  e.identify_eq hp fun j => e.tangentialConnection_eq hp d i j

end MarkedAgreement
end Vacuum.Geometry.Launch
