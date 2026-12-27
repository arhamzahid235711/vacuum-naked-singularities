module

public import Vacuum.Geometry.MarkedConnection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Curvature data visible to the null flux in the MG uniqueness argument.
The commutator on the three tangential basis vectors determines the
tangential two-form slots. Ricci contraction then determines the missing
generator–normal slots. There is no assertion about the purely incoming
radiation.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Launch

variable {M : Lorentz} (C : Launch M) (a : Fin 2 → Label)

def frameRm (i j l m : FSlot) (p : Pars) : ℝ :=
  M.rm (C.σ p) (C.slot a i p) (C.slot a j p) (C.slot a l p) (C.slot a m p)

def pairedConnection (d i : TDir) (l m : FSlot) (p : Pars) : ℝ :=
  M.g (C.σ p) (M.cov C.σ (param a d) (C.slot a l) p)
    (M.cov C.σ (param a i) (C.slot a m) p)

variable {C a} {p : Pars}

namespace RegularCut

theorem D_connection (h : C.RegularCut a p) (d i m : TDir) (l : FSlot) :
    D (param a d) (C.tangentialConnection a i (.tan m) l) p =
      M.g (C.σ p) (M.cov C.σ (param a d) (M.cov C.σ (param a i)
        (C.slot a (.tan m))) p) (C.slot a l p) +
      C.pairedConnection a i d (.tan m) l p :=
  M.D_pair h.cut.inside h.cut.diff (h.cut.hess_diff (param a i) (param a m))
    (h.slot_diff l) (param a d)

/-- Curvature from differentiating the lowered connection and subtracting
the two derivatives of the paired frame vector. -/
theorem curvature_tangent (h : C.RegularCut a p) (d i m : TDir) (l : FSlot) :
    C.frameRm a (.tan d) (.tan i) l (.tan m) p =
      D (param a d) (C.tangentialConnection a i (.tan m) l) p -
      D (param a i) (C.tangentialConnection a d (.tan m) l) p -
      C.pairedConnection a i d (.tan m) l p + C.pairedConnection a d i (.tan m) l p := by
  rw [h.D_connection, h.D_connection, frameRm, Lorentz.rm]
  simp only [slot]
  rw [← M.cov_comm h.cut.inside h.cut.c2 (h.cut.D_c2 (param a m)),
    map_sub,sub_apply]
  ring

theorem frameRm_skew (h : C.RegularCut a p) (i j l m : FSlot) :
    C.frameRm a i j l m p = -C.frameRm a i j m l p :=
  M.rm_skew_last h.cut.inside _ _ _ _

theorem frameRm_refl (h : C.RegularCut a p) (i j l : FSlot) :
    C.frameRm a i j l l p = 0 :=
  M.R_radial_zero h.cut.inside _ _ _

theorem frameRm_exchange (h : C.RegularCut a p) (i j l m : FSlot) :
    C.frameRm a i j l m p = C.frameRm a l m i j p :=
  M.rm_exchange h.cut.inside _ _ _ _

/-- The contraction Ric(N,Y) for every remaining tangent slot Y. -/
theorem mixed_normal_ricci (h : C.RegularCut a p) (hv : M.IsVacuum) (d : TDir) :
    C.frameRm a (.tan .along) .inward .inward (.tan d) p =
      2 * ∑ i, ∑ j, (C.gamma a p)⁻¹ i j *
        C.frameRm a (.tan (.cross j)) (.tan d) (.tan (.cross i)) .inward p := by
  let X := C.slot a (.tan d) p
  let N := C.otherNormal a p
  have e := h.cut.screen.trace h.cut.partner (M.REnd (C.σ p) N X)
  change M.ric (C.σ p) N X =
    -M.g _ N (M.R _ (C.K p) N X) / 2 - M.g _ (C.K p) (M.R _ N N X) / 2 +
    ∑ i, M.screenDual (C.σ p) (Lorentz.variations C.σ (angular ∘ a) p) i
      (M.R (C.σ p) (C.J (a i) p) N X) at e
  rw [hv _ h.cut.inside, M.R_refl, map_zero, zero_div, sub_zero, M.g_symm h.cut.inside N] at e
  have he (i : Fin 2) :
      M.screenDual (C.σ p) (Lorentz.variations C.σ (angular ∘ a) p) i
      (M.R (C.σ p) (C.J (a i) p) N X) =
      ∑ j, (C.gamma a p)⁻¹ i j *
        C.frameRm a (.tan (.cross j)) (.tan d) (.tan (.cross i)) .inward p := by
    rw [Lorentz.screenDual_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [M.g_symm h.cut.inside, h.frameRm_exchange]
    rfl
  simp_rw [he] at e
  change M.g _ (M.R _ (C.K p) N X) N = _
  linear_combination 2 * e

end RegularCut

namespace MarkedAgreement

variable {M' : Lorentz} {C' : Launch M'} {U : Set Pars} (e : MarkedAgreement C C' a U)
include e

theorem pairedConnection_eq (hp : p ∈ U) (d i : TDir) (l m : FSlot) :
    C.pairedConnection a d i l m p = C'.pairedConnection a d i l m p := by
  rw [pairedConnection, pairedConnection, ← e.identify_connection hp d l,
    ← e.identify_connection hp i m, e.identify_metric hp]

theorem tangent_last_eq (hp : p ∈ U) (d i m : TDir) (l : FSlot) :
    C.frameRm a (.tan d) (.tan i) l (.tan m) p =
      C'.frameRm a (.tan d) (.tan i) l (.tan m) p := by
  have hd (u v : TDir) :
      D (param a u) (C.tangentialConnection a v (.tan m) l) p =
      D (param a u) (C'.tangentialConnection a v (.tan m) l) p :=
    e.local_D_eq hp (fun _ hq => e.tangentialConnection_eq hq v (.tan m) l) _
  rw [(e.left _ hp).curvature_tangent, (e.right _ hp).curvature_tangent, hd, hd,
    e.pairedConnection_eq hp, e.pairedConnection_eq hp]

theorem tangent_curvature_eq (hp : p ∈ U) (d i : TDir) (l m : FSlot) :
    C.frameRm a (.tan d) (.tan i) l m p =
      C'.frameRm a (.tan d) (.tan i) l m p := by
  rcases m with m|_
  · exact e.tangent_last_eq hp d i m l
  rcases l with l|_
  · rw [(e.left _ hp).frameRm_skew, (e.right _ hp).frameRm_skew, e.tangent_last_eq hp]
  · rw [(e.left _ hp).frameRm_refl, (e.right _ hp).frameRm_refl]

theorem mixed_last_eq (hp : p ∈ U) (d : TDir) :
    C.frameRm a (.tan .along) .inward .inward (.tan d) p =
      C'.frameRm a (.tan .along) .inward .inward (.tan d) p := by
  rw [(e.left _ hp).mixed_normal_ricci e.vac, (e.right _ hp).mixed_normal_ricci e.vac']
  simp only [e.gamma_eq hp, e.tangent_curvature_eq hp]

theorem mixed_curvature_eq (hp : p ∈ U) (l m : FSlot) :
    C.frameRm a (.tan .along) .inward l m p =
      C'.frameRm a (.tan .along) .inward l m p := by
  rcases l with l|_ <;> rcases m with m|_
  · rw [(e.left _ hp).frameRm_exchange, (e.right _ hp).frameRm_exchange,
      e.tangent_curvature_eq hp]
  · rw [(e.left _ hp).frameRm_skew, (e.right _ hp).frameRm_skew, e.mixed_last_eq hp]
  · exact e.mixed_last_eq hp m
  · rw [(e.left _ hp).frameRm_refl, (e.right _ hp).frameRm_refl]


/-- If all the last-pair components agree, then the corresponding
curvature endomorphisms are intertwined on every ambient vector. -/
theorem identify_curvature_of_pair (hp : p ∈ U) (i j : FSlot)
    (h : ∀ l m, C.frameRm a i j l m p = C'.frameRm a i j l m p) (X : Vec) :
    e.identify hp (M.R (C.σ p) (C.slot a i p) (C.slot a j p) X) =
      M'.R (C'.σ p) (C'.slot a i p) (C'.slot a j p) (e.identify hp X) := by
  have hs (m : FSlot) :
      e.identify hp (M.R (C.σ p) (C.slot a i p) (C.slot a j p) (C.slot a m p)) =
      M'.R (C'.σ p) (C'.slot a i p) (C'.slot a j p) (e.identify hp (C.slot a m p)) := by
    rw [e.identify_slot]
    exact e.identify_eq hp fun l => h l m
  obtain ⟨v,hv⟩ := (e.left _ hp).basis_bijective.2 X
  change v 0 • C.slot a (.tan .along) p + v 1 • C.slot a .inward p +
    v 2 • C.slot a (.tan (.cross 0)) p + v 3 • C.slot a (.tan (.cross 1)) p = X at hv
  rw [← hv]
  simp only [map_add, map_smul, M.R_add_right, M.R_smul_right, M'.R_add_right,
    M'.R_smul_right, hs]

theorem identify_tangent_curvature (hp : p ∈ U) (d i : TDir) (X : Vec) :
    e.identify hp (M.R (C.σ p) (D (param a d) C.σ p) (D (param a i) C.σ p) X) =
      M'.R (C'.σ p) (D (param a d) C'.σ p) (D (param a i) C'.σ p) (e.identify hp X) :=
  e.identify_curvature_of_pair hp (.tan d) (.tan i) (e.tangent_curvature_eq hp d i) X

theorem identify_mixed_curvature (hp : p ∈ U) (X : Vec) :
    e.identify hp (M.R (C.σ p) (C.K p) (C.otherNormal a p) X) =
      M'.R (C'.σ p) (C'.K p) (C'.otherNormal a p) (e.identify hp X) :=
  e.identify_curvature_of_pair hp (.tan .along) .inward (e.mixed_curvature_eq hp) X

end MarkedAgreement
end Vacuum.Geometry.Launch
