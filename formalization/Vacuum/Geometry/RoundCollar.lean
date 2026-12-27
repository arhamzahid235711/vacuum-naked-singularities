module

public import Vacuum.Geometry.RoundPartition
public import Vacuum.Geometry.WedgeMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
The entire derivative support of the angular partition is fixed by
reciprocal change of stereographic variables. This remains true on
every wedge, including triangular tips and the signed fronts.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Set

structure AngularBox (a b : Vec) : Prop where
  left : a 2 = -2
  bottom : a 3 = -2
  right : b 2 = 2
  top : b 3 = 2

variable {x a b : Vec} {r : Wedge}

theorem collar_point (h : x ∈ collar) : angles x ∈ punctured :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) h.1

theorem collar_change (h : x ∈ collar) : changeChart x ∈ collar := by
  change 1/4 ≤ angularSize x ∧ angularSize x ≤ 4 at h
  have hx := collar_point h
  change 1/4 ≤ angularSize (changeChart x) ∧ angularSize (changeChart x) ≤ 4
  unfold angularSize at *
  have hp : 0 < radialSq (angles x) := hx
  rw [change_angles,radialSq_invert hx]
  rw [← one_div,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith

theorem chart_reverse (h : angles x ∈ punctured) : changeChart (changeChart x) = x := by
  rw [change_apply,change_angles,change_u,change_v,invert_involutive h,place_angles]

theorem size_eq (x : Vec) : angularSize x = x 2 ^ 2 + x 3 ^ 2 := rfl

theorem collar_box (h : x ∈ collar) : |x 2| ≤ 2 ∧ |x 3| ≤ 2 := by
  have hs : angularSize x ≤ 4 := h.2
  rw [size_eq] at hs
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg (x 2),sq_nonneg (x 3)]

theorem wedge_angles (r : Wedge) (x : Vec) : angles (r.map x) = angles x := rfl

theorem wedge_commutes (r : Wedge) (x : Vec) :
    changeChart (r.map x) = r.map (changeChart x) := by
  rw [change_apply,wedge_angles,change_apply]
  funext i
  fin_cases i <;> rfl

namespace AngularBox

variable (hab : AngularBox a b)
include hab

theorem contains (h : x ∈ collar) (h₀ : x 0 ∈ Icc (a 0) (b 0))
    (h₁ : x 1 ∈ Icc (a 1) (b 1)) : x ∈ Icc a b := by
  obtain ⟨ha,hb⟩ := collar_box h
  rw [abs_le] at ha hb
  constructor <;> intro i <;> fin_cases i <;>
    simp [hab.left,hab.bottom,hab.right,hab.top,h₀.1,h₀.2,h₁.1,h₁.2,ha.1,ha.2,hb.1,hb.2]

theorem change_strip (hx : x ∈ r.strip a b ∩ collar) :
    changeChart x ∈ r.strip a b ∩ collar := by
  obtain ⟨⟨y,hy,rfl⟩,hc⟩ := hx
  refine ⟨⟨changeChart y,?_,(wedge_commutes r y).symm⟩,collar_change hc⟩
  apply hab.contains (collar_change (x:=y) hc)
  · rw [change_u]
    exact ⟨hy.1 _,hy.2 _⟩
  · rw [change_v]
    exact ⟨hy.1 _,hy.2 _⟩

theorem image_strip (r : Wedge) :
    changeChart '' (r.strip a b ∩ collar) = r.strip a b ∩ collar := by
  refine Subset.antisymm (image_subset_iff.mpr (fun _ => hab.change_strip)) ?_
  intro x hx
  exact ⟨_,hab.change_strip hx,chart_reverse (collar_point hx.2)⟩

end AngularBox

theorem change_inj (r : Wedge) (a b : Vec) : InjOn changeChart (r.strip a b ∩ collar) :=
  (show LeftInvOn changeChart changeChart (r.strip a b ∩ collar) from
    fun _ hx => chart_reverse (collar_point hx.2)).injOn

end Vacuum.Geometry.Spin.Spherical.Round
