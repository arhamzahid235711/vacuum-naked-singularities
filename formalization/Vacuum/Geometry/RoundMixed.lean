module

public import Vacuum.Geometry.RoundRaw
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
The actual Codazzi relation on a fixed cut after any temporal
conormal word. This includes the subtraction of the trace from the
full shape derivative before angular inversion, and preserves the
normal screen drift in the unexpanded source.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Filter
open scoped Topology

def rawSource (M : Lorentz) (E : Tetrad) (a : Slot) (x : Vec) : ℂ :=
  ↑(radius x) * (codazziLower M E a x + frameError M E a x)

def cut (J : List Slot) (f : Scalar) (u v : ℝ) := iter J f ∘ place u v

variable {M : Lorentz} {E : Tetrad} {x : Vec} {a : Slot} {u v : ℝ}
    {J : List Slot} {n : ℕ}

theorem raw_identity (h : OpticalAt M E x) (hv : M.IsVacuum) (ha : Normal a) (hu : x ∈ region) :
    raw (-1) 2 (shapeShear M E a) x =
      raw 1 0 (shapeScalar M E a) x + rawSource M E a x := by
  let z : Point := ![x 2,x 3]
  have he : place (x 0) (x 1) z = x := by funext i; fin_cases i <;> rfl
  have ht : OpticalAt M E (place (x 0) (x 1) z) := he.symm ▸ h
  have hh := codazzi_point ht hv ha (show x 0 < x 1 from sub_pos.mp hu)
  have hw : rawSource M E a (place (x 0) (x 1) z) = source M E a (x 0) (x 1) z := rfl
  rw [← he,raw_cut _ _ (ht.shear_diff _),raw_cut _ _ (ht.scalar_diff _),edth_lower,edth_raise,hw]
  exact hh

theorem shape_regular (h : Reserve M E n x) (a : Slot) :
    ContDiffAt ℝ (↑(n+1:ℕ)) (shapeShear M E a) x ∧
    ContDiffAt ℝ (↑(n+1:ℕ)) (shapeScalar M E a) x := by
  have hg := h.metric.of_le (Nat.cast_le.mpr (show n+2 ≤ n+3 by omega))
  have he := h.tetrad
  rw [Nat.cast_succ] at hg
  simp only [Nat.cast_succ] at he hg ⊢
  have hr := rot_regular h.here.inside hg he
  exact ⟨mk_regular (((hr 2 a 2).sub (hr 3 a 3)).div_const 2)
      (((hr 2 a 3).add (hr 3 a 2)).div_const 2),
    mk_regular (((hr 2 a 2).add (hr 3 a 3)).div_const 2)
      (((hr 2 a 3).sub (hr 3 a 2)).div_const 2)⟩

theorem raw_temporal (h : OpticalAt M E x) (hv : M.IsVacuum) (ha : Normal a)
    (hr : Reserve M E J.length x) (ht : temporal J) :
    raw (-1) 2 (iter J (shapeShear M E a)) x =
      raw 1 0 (iter J (shapeScalar M E a)) x + iter J (rawSource M E a) x := by
  have he : rawSource M E a =ᶠ[𝓝 x] fun y =>
      raw (-1) 2 (shapeShear M E a) y - raw 1 0 (shapeScalar M E a) y := by
    filter_upwards [h.optical_near,region_open.eventually_mem hr.patch_mem.1] with y hy hu
    rw [raw_identity hy hv ha hu,add_sub_cancel_left]
  obtain ⟨hs,hq⟩ := shape_regular hr a
  have hu := raw_regular (-1) 2 hs
  have hw := raw_regular 1 0 hq
  have hm : iter J (fun y => -(raw 1 0 (shapeScalar M E a) y)) x =
      -iter J (raw 1 0 (shapeScalar M E a)) x :=
    iter_linear (-(ContinuousLinearMap.id ℝ ℂ)) hw le_rfl
  rw [iter_congr he]
  simp only [sub_eq_add_neg]
  rw [iter_add hu hw.neg le_rfl,hm,raw_commutes _ _ ht hs,raw_commutes _ _ ht hq]
  ring

theorem cut_temporal (h : ∀ z, OpticalAt M E (place u v z)) (hv : M.IsVacuum)
    (ha : Normal a) (hr : ∀ z, Reserve M E J.length (place u v z)) (ht : temporal J) :
    lower 2 (cut J (shapeShear M E a) u v) =
      raiseScalar (cut J (shapeScalar M E a) u v) + cut J (rawSource M E a) u v := by
  funext z
  obtain ⟨hs,hq⟩ := shape_regular (hr z) a
  have he := raw_temporal (h z) hv ha (hr z) ht
  rw [raw_cut _ _ (iter_diff J hs (by omega)),raw_cut _ _ (iter_diff J hq (by omega)),
    edth_lower,edth_raise] at he
  exact he

end Vacuum.Geometry.Spin.Spherical.Round
