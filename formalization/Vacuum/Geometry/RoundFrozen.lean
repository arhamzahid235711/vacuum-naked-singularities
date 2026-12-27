module

public import Vacuum.Geometry.RoundGain
public import Vacuum.Geometry.RecoverySigned
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
A smooth angular coefficient is fixed by the conormal derivatives
u∂ᵤ and ∂ᵥ. It therefore factors out of every word in those two
directions even on the front. The angular derivatives commute
with the same words with the exact finite regularity count.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Filter
open scoped Topology

def temporal (J : List Slot) := ∀ i ∈ J, Normal i

structure Frozen (a : Scalar) : Prop where
  regular : ∀ x, DifferentiableAt ℝ a x
  fixed : ∀ i, Normal i → ∀ x, du i a x = 0

variable {a b f : Scalar} {x : Vec} {J : List Slot}

theorem Frozen.const (z : ℂ) : Frozen (fun _ => z) :=
  ⟨fun _ => differentiableAt_const _,fun _ _ _ => D_const _ _ _⟩

theorem Frozen.add (ha : Frozen a) (hb : Frozen b) : Frozen (fun x => a x + b x) := by
  refine ⟨fun x => (ha.regular x).fun_add (hb.regular x),?_⟩
  intro i hi x
  rw [du,D_add _ (ha.regular x) (hb.regular x)]
  exact (congrArg₂ (·+·) (ha.fixed i hi x) (hb.fixed i hi x)).trans (zero_add _)

theorem Frozen.mul (ha : Frozen a) (hb : Frozen b) : Frozen (fun x => a x * b x) := by
  refine ⟨fun x => (ha.regular x).fun_mul (hb.regular x),?_⟩
  intro i hi x
  change D _ _ _ = _
  have hu : D (conormal i x) a x = 0 := ha.fixed i hi x
  have hv : D (conormal i x) b x = 0 := hb.fixed i hi x
  rw [D_product (ha.regular x) (hb.regular x),hu,hv,zero_mul,mul_zero,zero_add]

theorem Frozen.coord {j : Slot} (hj : Horizontal j) : Frozen (fun x => ↑(x j)) := by
  refine ⟨fun x => ofRealCLM.differentiableAt.comp x (coord_diff _ _),?_⟩
  intro i hi x
  have he : D (conormal i x) (fun y => (y j:ℂ)) x = ↑(conormal i x j) :=
    (DFunLike.congr_fun (ofRealCLM.hasFDerivAt.comp x (coord_diff x j).hasFDerivAt).fderiv _).trans
      (congrArg ofReal (D_coord _ _ _))
  rw [du,he]
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp [conormal]

theorem Frozen.factor : Frozen (fun x => ↑(Spherical.factor x)) := by
  refine ⟨fun x => ofRealCLM.differentiableAt.comp x (factor_diff x),?_⟩
  intro i hi x
  have he : D (conormal i x) (fun y => (Spherical.factor y:ℂ)) x =
      ↑(D (conormal i x) Spherical.factor x) :=
    DFunLike.congr_fun (ofRealCLM.hasFDerivAt.comp x (factor_diff x).hasFDerivAt).fderiv _
  rw [du,he,D_factor]
  rcases hi with rfl|rfl <;> simp [conormal]

theorem Frozen.iter (ha : Frozen a) (ht : temporal J)
    (hf : ContDiffAt ℝ J.length f x) :
    Calc.iter J (fun y => a y * f y) x = a x * Calc.iter J f x := by
  induction J generalizing x with
  | nil => rfl
  | cons i J ih =>
    have hi := ht i (by simp)
    have hj : temporal J := fun j h => ht j (List.mem_cons.mpr (.inr h))
    have he : Calc.iter J (fun y => a y * f y) =ᶠ[𝓝 x] fun y => a y * Calc.iter J f y := by
      filter_upwards [hf.eventually (Inputs.finite _)] with y hy
      exact ih hj (hy.of_le (Nat.cast_le.mpr (by simp)))
    have hu : D (conormal i x) a x = 0 := ha.fixed i hi x
    rw [Calc.iter,du,D_congr he,D_product (ha.regular x) (iter_diff J hf (by simp)),hu,
      zero_mul,zero_add]
    rfl

end Vacuum.Geometry.Spin.Spherical.Round
