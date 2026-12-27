module

public import Vacuum.Geometry.Incoming
public import Vacuum.Geometry.Launch

/-!
The angular constraints and both cross transports on the same genuine
chart of outgoing rays as the optical equations. No conjugate transverse
foliation, affine extension of the conjugate normal or spacetime gauge is
required. The label vectors are fixed independently of the point.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Launch

open Set Filter
open scoped Topology

variable {M : Lorentz} (C : Launch M) (a : Fin 2 → Label)

def gamma : Pars → Screen := M.cut C.σ (angular ∘ a)
def direct : Pars → Screen := M.shape C.σ radial (angular ∘ a)
def conjugateForm : Pars → Screen := M.incoming C.σ radial (angular ∘ a)
def zeta : Fin 2 → Pars → ℝ := M.torsion C.σ radial (angular ∘ a)
def otherNormal : Pars → Vec := M.normalField C.σ radial (angular ∘ a)

def expansion (p : Pars) : ℝ := (mixed (C.gamma a p) (C.direct a p)).trace
def otherExpansion (p : Pars) : ℝ := (mixed (C.gamma a p) (C.conjugateForm a p)).trace

/-- Nondegenerate part of a positive-radius launch. -/
def RegularCut (p : Pars) : Prop :=
  p.1 ∈ Ioo 0 C.T ∧ p.2 ∈ C.U ∧ 0 < (C.gamma a p).det

variable {a} {p : Pars} {t : ℝ} {y : Label} {C}

theorem RegularCut.cut (h : C.RegularCut a p) :
    M.CutAt C.σ radial (angular ∘ a) p :=
  C.cut_at h.1 h.2.1 h.2.2

theorem RegularCut.near (h : C.RegularCut a p) :
    ∀ᶠ q in 𝓝 p, C.RegularCut a q := by
  have hd := (det_diff h.cut.cut_diff).continuousAt
  filter_upwards [(isOpen_Ioo.prod C.open_labels).eventually_mem
    (show p ∈ Ioo 0 C.T ×ˢ C.U from ⟨h.1,h.2.1⟩),
    continuousAt_const.eventually_lt hd h.2.2] with q hq hq'
  exact ⟨hq.1,hq.2,hq'⟩

theorem RegularCut.sheet (h : C.RegularCut a p) :
    M.SheetAt C.σ radial (angular ∘ a) p :=
  h.near.mono fun _ hq => hq.cut

/-- All quantities entering the torsion and conjugate equations are
geometrically defined on the sheet. -/
theorem RegularCut.constraints (h : C.RegularCut a (t,y)) (hv : M.IsVacuum) :
    let b := angular ∘ a
    let G := C.gamma a
    let H := C.direct a
    let B := C.conjugateForm a
    let Z := C.zeta a
    let θ := C.expansion a
    let T := C.otherExpansion a
    HasScreenDerivAt (G ∘ ray y) ((2:ℝ) • H (t,y)) t ∧
    (∀ i, HasDerivAt (Z i ∘ ray y)
      (torsionSource b G H i (t,y) - θ (t,y) * Z i (t,y)) t) ∧
    HasScreenDerivAt (B ∘ ray y) (incomingSource b G H B Z (t,y)) t ∧
    HasDerivAt (T ∘ ray y) (-2 * gauss b G (t,y) - 2 * cutDivergence b G Z (t,y) +
      2 * covectorNormSq G Z (t,y) - θ (t,y) * T (t,y)) t := by
  have hs := h.sheet
  change M.SheetAt C.σ radial (angular ∘ a) (ray y t) at hs
  exact ⟨hs.cut.metric_deriv (ray_deriv y t), hs.torsion_deriv hv (ray_deriv y t),
    hs.incoming_deriv hv (ray_deriv y t), hs.cross_expansion hv (ray_deriv y t)⟩

/-- The direct second form is recovered from the tangential first jet. -/
theorem RegularCut.direct_eq (h : C.RegularCut a p) (i j : Fin 2) :
    C.direct a p i j = D radial (fun q => C.gamma a q i j) p / 2 := by
  rw [gamma, h.cut.D_cut, mul_div_cancel_left₀ _ (by norm_num)]
  rfl

theorem RegularCut.area_deriv (h : C.RegularCut a (t,y)) :
    HasDerivAt (fun s => area (C.gamma a (s,y))^2)
      (C.expansion a (t,y) * area (C.gamma a (t,y))^2) t := by
  have hd := (area_rate (h.cut.metric_deriv (ray_deriv y t)) h.2.2).fun_pow 2
  convert hd using 1 <;> try rfl
  simp only [Function.comp_apply, ray, expansion, direct, gamma, rate]
  norm_num
  ring

end Vacuum.Geometry.Launch
