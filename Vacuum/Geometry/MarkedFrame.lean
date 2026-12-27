module

public import Vacuum.Geometry.MarkedIncoming
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Identification of tangent spaces along a pair of marked launches.
The comparison map sends the affine generator, its normalized conjugate
and both angular coordinate vectors to their counterparts. It is a
pointwise Lorentz isometry. No spacetime isometry is assumed.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

theorem Lorentz.IsScreen.frame_metric {M : Lorentz} {x K N : Vec} {J : Fin 2 → Vec}
    (s : M.IsScreen x K J) (n : M.IsPartner x K N J) (v w : Vec) :
    M.g x (Lorentz.frame K N J v) (Lorentz.frame K N J w) =
      -2 * (v 0 * w 1 + v 1 * w 0) +
      v 2 * (w 2 * M.gram x J 0 0 + w 3 * M.gram x J 0 1) +
      v 3 * (w 2 * M.gram x J 1 0 + w 3 * M.gram x J 1 1) := by
  have hnk := (M.g_symm s.at_point N K).trans n.paired
  have hnj (i : Fin 2) := (M.g_symm s.at_point N (J i)).trans (n.orth i)
  have hkj (i : Fin 2) := (M.g_symm s.at_point K (J i)).trans (s.orth i)
  simp only [Lorentz.frame_apply, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    s.null, n.null, n.paired, s.orth, n.orth, hnk, hnj, hkj, Lorentz.gram]
  ring

/-- The generator and the two angular directions of the parameter cone. -/
inductive TDir
  | along
  | cross (i : Fin 2)

/-- The tangential frame extended by the normalized second null normal. -/
inductive FSlot
  | tan (i : TDir)
  | inward

def param (a : Fin 2 → Label) : TDir → Pars
  | .along => radial
  | .cross i => angular (a i)

namespace Launch

variable {M : Lorentz} (C : Launch M) (a : Fin 2 → Label)

def slot : FSlot → Pars → Vec
  | .tan i => D (param a i) C.σ
  | .inward => C.otherNormal a

def basisMap (p : Pars) : Vec →ₗ[ℝ] Vec :=
  Lorentz.frame (C.K p) (C.otherNormal a p) (Lorentz.variations C.σ (angular ∘ a) p)

variable {C a} {p : Pars}

theorem RegularCut.basis_bijective (h : C.RegularCut a p) :
    Function.Bijective (C.basisMap a p) := by
  have he : Function.Surjective (C.basisMap a p) := h.cut.screen.frame_surjective h.cut.partner
  exact ⟨LinearMap.injective_iff_surjective.mpr he, he⟩

def RegularCut.basisEquiv (h : C.RegularCut a p) : Vec ≃ₗ[ℝ] Vec :=
  LinearEquiv.ofBijective _ h.basis_bijective

theorem RegularCut.frame_metric (h : C.RegularCut a p) (v w : Vec) :
    M.g (C.σ p) (C.basisMap a p v) (C.basisMap a p w) =
      -2 * (v 0 * w 1 + v 1 * w 0) +
      v 2 * (w 2 * C.gamma a p 0 0 + w 3 * C.gamma a p 0 1) +
      v 3 * (w 2 * C.gamma a p 1 0 + w 3 * C.gamma a p 1 1) :=
  h.cut.screen.frame_metric h.cut.partner v w

theorem RegularCut.ext (h : C.RegularCut a p) {X Y : Vec}
    (he : ∀ i, M.g (C.σ p) X (C.slot a i p) = M.g (C.σ p) Y (C.slot a i p)) : X = Y := by
  apply M.g_ext h.cut.inside
  intro Z
  obtain ⟨v,rfl⟩ := h.basis_bijective.2 Z
  have e (i : FSlot) := he i
  change M.g _ X (v 0 • C.slot a (.tan .along) p + v 1 • C.slot a .inward p +
      v 2 • C.slot a (.tan (.cross 0)) p + v 3 • C.slot a (.tan (.cross 1)) p) =
    M.g _ Y (v 0 • C.slot a (.tan .along) p + v 1 • C.slot a .inward p +
      v 2 • C.slot a (.tan (.cross 0)) p + v 3 • C.slot a (.tan (.cross 1)) p)
  simp only [map_add, map_smul, e]

namespace MarkedAgreement

variable {M' : Lorentz} {C' : Launch M'} {U : Set Pars}
    (e : MarkedAgreement C C' a U)
include e

/-- Pointwise identification of the two ambient tangent spaces. -/
def identify (hp : p ∈ U) : Vec ≃ₗ[ℝ] Vec :=
  (e.left _ hp).basisEquiv.symm.trans (e.right _ hp).basisEquiv

theorem identify_frame (hp : p ∈ U) (v : Vec) :
    e.identify hp (C.basisMap a p v) = C'.basisMap a p v := by
  change (e.right _ hp).basisEquiv ((e.left _ hp).basisEquiv.symm ((e.left _ hp).basisEquiv v)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem identify_slot (hp : p ∈ U) (i : FSlot) :
    e.identify hp (C.slot a i p) = C'.slot a i p := by
  have h := e.identify_frame hp
  rcases i with (_|i)|_
  · simpa [basisMap, Lorentz.frame_apply, slot, param, K] using h (axis 0)
  · fin_cases i
    · simpa [basisMap, Lorentz.frame_apply, Lorentz.variations, slot, param] using h (axis 2)
    · simpa [basisMap, Lorentz.frame_apply, Lorentz.variations, slot, param] using h (axis 3)
  · simpa [basisMap, Lorentz.frame_apply, slot] using h (axis 1)

theorem identify_metric (hp : p ∈ U) (X Y : Vec) :
    M'.g (C'.σ p) (e.identify hp X) (e.identify hp Y) = M.g (C.σ p) X Y := by
  obtain ⟨v,rfl⟩ := (e.left _ hp).basis_bijective.2 X
  obtain ⟨w,rfl⟩ := (e.left _ hp).basis_bijective.2 Y
  rw [e.identify_frame, e.identify_frame, (e.left _ hp).frame_metric,
    (e.right _ hp).frame_metric, e.gamma_eq hp]

theorem identify_eq (hp : p ∈ U) {X X' : Vec}
    (h : ∀ j, M.g (C.σ p) X (C.slot a j p) = M'.g (C'.σ p) X' (C'.slot a j p)) :
    e.identify hp X = X' := by
  apply (e.right _ hp).ext
  intro j
  conv_lhs => rw [← e.identify_slot hp j, e.identify_metric hp]
  exact h j

theorem slot_pair_eq (hp : p ∈ U) (i j : FSlot) :
    M.g (C.σ p) (C.slot a i p) (C.slot a j p) =
    M'.g (C'.σ p) (C'.slot a i p) (C'.slot a j p) := by
  rw [← e.identify_slot hp i, ← e.identify_slot hp j, e.identify_metric hp]

end MarkedAgreement
end Launch
end Vacuum.Geometry
