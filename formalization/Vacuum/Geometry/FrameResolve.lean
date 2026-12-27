module

public import Vacuum.Geometry.OrdinaryConvert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic inversion of an affine-null tetrad in the actual
angular coordinates. This formula is germ-local, including on the
boundary of the angular square. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.Resolve

open Filter Set Shell
open scoped Topology

variable {M : Lorentz} {E : Tetrad} {x : Vec}

def residual (E : Tetrad) (a : Vec) (i : Slot) (x : Vec) :=
  a i - a 1 * E 1 x i

def first (E : Tetrad) (a : Vec) (x : Vec) :=
  (residual E a 2 x * E 3 x 3 - residual E a 3 x * E 3 x 2) * (Spin.cross E x)⁻¹

def second (E : Tetrad) (a : Vec) (x : Vec) :=
  (E 2 x 2 * residual E a 3 x - E 2 x 3 * residual E a 2 x) * (Spin.cross E x)⁻¹

def incoming (E : Tetrad) (a : Vec) (x : Vec) :=
  residual E a 0 x - first E a x * E 2 x 0 - second E a x * E 3 x 0

def metric (E : Tetrad) (a b : Vec) (x : Vec) :=
  first E a x * first E b x + second E a x * second E b x -
  2 * (incoming E a x * b 1 + a 1 * incoming E b x)

theorem expansion (a : Vec) (h : NullAt M E x)
    (hd : ∀ v, M.g x (E 0 x) v = -2 * v 1)
    (hf : E 0 x = axis 0) (hc : Spin.cross E x ≠ 0) :
    a = incoming E a x • E 0 x + a 1 • E 1 x + first E a x • E 2 x +
      second E a x • E 3 x := by
  have he (i : Slot) := (hd (E i x)).symm.trans (h.gram 0 i)
  have hv : E 1 x 1 = 1 ∧ E 2 x 1 = 0 ∧ E 3 x 1 = 0 := by
    have hl := he 1
    have ha := he 2
    have hb := he 3
    simp [normalGram] at hl ha hb
    exact ⟨by linarith,by linarith,by linarith⟩
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hf]
  fin_cases i
  · simp [incoming,residual,axis]; ring
  · simp [axis,hv.1,hv.2.1,hv.2.2]
  · simp [axis,first,second,residual]
    field_simp
    unfold Spin.cross
    ring
  · simp [axis,first,second,residual]
    field_simp
    unfold Spin.cross
    ring

theorem expression (a b : Vec) (h : NullAt M E x)
    (hd : ∀ v, M.g x (E 0 x) v = -2 * v 1)
    (hf : E 0 x = axis 0) (hc : Spin.cross E x ≠ 0) :
    M.g x a b = metric E a b x := by
  conv_lhs => rw [expansion a h hd hf hc,expansion b h hd hf hc]
  simp [h.gram,normalGram,metric]
  ring

theorem germ (a b : Vec) (h : NormalizedAt M E x)
    (hf : ∀ᶠ y in 𝓝 x, E 0 y = axis 0) (hc : Spin.cross E x ≠ 0) :
    (fun y => M.g y a b) =ᶠ[𝓝 x] metric E a b := by
  have ht (i j : Slot) : ContinuousAt (fun y => E i y j) x :=
    (continuous_apply j).continuousAt.comp (h.diff i).continuousAt
  have hh : ContinuousAt (Spin.cross E) x :=
    ((ht 2 2).mul (ht 3 3)).sub ((ht 2 3).mul (ht 3 2))
  filter_upwards [h.near,h.dual,hf,hh.eventually_ne hc] with y hy hy' hy'' hn
  exact expression _ _ hy hy' hy'' hn

end Vacuum.Geometry.Spin.Spherical.Calc.Resolve
