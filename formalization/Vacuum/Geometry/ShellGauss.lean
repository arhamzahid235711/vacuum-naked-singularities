module

public import Vacuum.Geometry.ShellAbsolute
public import Vacuum.Geometry.FrontTrace
public import Vacuum.Geometry.ShellFlux
import Mathlib.Tactic.LinearCombination

/-!
The order-zero divergence estimate as an oriented boundary inequality
on a signed optical box. Even two different C³ extensions through the
front are allowed. Matching is only imposed on the first metric jet and
the frame values there. The proof eliminates all integrability and flux
matching assumptions for such regularizations.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Shell

open Set Filter MeasureTheory

/-- Geometric hypotheses on a single regularized, rescaled box. -/
structure VacuumPatch (M : Lorentz) (E : Tetrad) (a b : Vec) (U : Vec → Polar)
    (δ K D : ℝ) : Prop extends RegularPatch M E a b where
  vacuum : M.IsVacuum
  positive : 0 ≤ D
  volume : ∀ x ∈ Icc a b, M.volumeDensity x ≤ D
  side : b 0 ≤ 0 ∨ 0 ≤ a 0
  radius : ∀ x ∈ Icc a b, x 0 ≠ 0 → (x 1 - x 0)*(U x).ρ = 1
  size : ∀ x ∈ Icc a b, x 0 ≠ 0 → Small M E (coord 0) (coord 1) x (U x) δ
  angular : ∀ x ∈ Icc a b, x 0 ≠ 0 → AngularBound E x K

def energy (M : Lorentz) (E : Tetrad) (a b : Vec) :=
  ∫ x, shellDensity M E x ∂M.volumeOn (Icc a b)

def cost (M : Lorentz) (E : Tetrad) (a b : Vec) (δ K D : ℝ) :=
  δ^4 * (D * ∫ x in Icc a b, envelopeField x) +
    16*K^2 * ∫ x, conormalSquare (correction M E) x ∂M.volumeOn (Icc a b)

variable {M N : Lorentz} {E F : Tetrad} {x a b c d : Vec}
    {U V : Vec → Polar} {δ K D : ℝ} {C : Cutoff}

theorem VacuumPatch.estimate (h : VacuumPatch M E a b U δ K D) (hd : SmallEnough C δ)
    (hk : δ ≤ K) :
    M.netFlux (shellCurrent M E C) a b + C.μ/512 * energy M E a b ≤
      131072 * cost M E a b δ K D := by
  have hb : InBox (M.volumeOn (Icc a b)) a b D :=
    ⟨h.ordered,h.positive,M.volume_bound measurableSet_Icc h.volume⟩
  have hm := M.volume_mem (S:=Icc a b) measurableSet_Icc
  have hh := hm.and hb.ae_not_front
  rw [← (h.regular_current C h.side).gauss]
  exact integral_shell (U:=U) C h.vacuum hb hd hk (hm.mono h.chart) (hm.mono h.metric)
    (hh.mono fun x hx => h.radius x hx.1 hx.2)
    (hh.mono fun x hx => h.size x hx.1 hx.2)
    (hh.mono fun x hx => h.angular x hx.1 hx.2)
    (h.divergence_integrable C) h.density_integrable h.conormal_integrable

theorem matched_normal (h : JetMatch M N E F x) (hm : M.IsVacuum) (hn : N.IsVacuum)
    (C : Cutoff) :
    M.volumeDensity x * shellCurrent M E C x 0 =
      N.volumeDensity x * shellCurrent N F C x 0 := by
  have he (i : Fin 5) (hi : i ≠ 0) := h.W_eq hm hn hi
  unfold shellCurrent physicalCurrent Lorentz.volumeDensity Lorentz.detG
  rw [h.metric,C.uFlux_front h.left (show coord 0 x = 0 from h.left.front),
    C.uFlux_front h.right (show coord 0 x = 0 from h.right.front)]
  simp only [uDensity,h.correction_eq,he 2 (by decide),he 3 (by decide),he 4 (by decide)]

/-- Two signed optical patches joined at u=0. The side flux includes
all v and angular faces with their orientations, without dropping
angular terms in a single coordinate box. -/
theorem signed_estimate (hm : VacuumPatch M E a b U δ K D)
    (hp : VacuumPatch N F c d V δ K D) (hd : SmallEnough C δ) (hk : δ ≤ K)
    (hl : b 0 = 0) (hr : c 0 = 0)
    (h₀ : a ∘ (0 : Fin 4).succAbove = c ∘ (0 : Fin 4).succAbove)
    (h₁ : b ∘ (0 : Fin 4).succAbove = d ∘ (0 : Fin 4).succAbove)
    (ht : ∀ y : Fin 3 → ℝ, y ∈ Icc (a ∘ (0 : Fin 4).succAbove) (b ∘ (0 : Fin 4).succAbove) →
      JetMatch M N E F ((0 : Fin 4).insertNth (α:=fun _ => ℝ) 0 y)) :
    N.faceFlux (shellCurrent N F C) c d 0 (d 0) -
      M.faceFlux (shellCurrent M E C) a b 0 (a 0) +
      M.sideFlux (shellCurrent M E C) a b + N.sideFlux (shellCurrent N F C) c d +
      C.μ/512 * (energy M E a b + energy N F c d) ≤
    131072 * (cost M E a b δ K D + cost N F c d δ K D) := by
  have h : Lorentz.FrontMatch M N (shellCurrent M E C) (shellCurrent N F C) a b c d :=
    ⟨hl,hr,h₀,h₁,fun y hy => matched_normal (ht y hy) hm.vacuum hp.vacuum C⟩
  rw [← h.outer]
  linear_combination hm.estimate hd hk + hp.estimate hd hk

end Vacuum.Geometry.Spin.Shell
