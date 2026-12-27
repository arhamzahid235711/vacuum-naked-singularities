module

public import Vacuum.Global.AdapterMetric

/-!
# Positive affine directions and the marked vertex

The labels use normalized vectors with zeroth coordinate one. The
closed future null cone provides the parameter space including its
vertex, with all zero-radius labels identified.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace Vacuum.Global
open Geometry
local notation "η" => Geometry.minkowski

theorem model_norm {v : Vec} (hq : η v v ≤ 0) (ht : 0 ≤ v 0) : ‖v‖ ≤ v 0 := by
  rw [pi_norm_le_iff_of_nonneg ht]
  intro i
  rw [Real.norm_eq_abs]
  rw [minkowski_eq_mink,mink] at hq
  fin_cases i
  · exact (abs_of_nonneg ht).le
  all_goals
    apply abs_le_of_sq_le_sq _ ht
    norm_num
    nlinarith only [hq,sq_nonneg (v 1),sq_nonneg (v 2),sq_nonneg (v 3)]

def skySet : Set Vec := {v | v 0 = 1 ∧ η v v = 0}
abbrev Sky := ↥skySet

theorem sky_compact : IsCompact skySet := by
  refine (isCompact_closedBall (0 : R4) 1).of_isClosed_subset ?_ ?_
  · exact (isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_eq ((continuous_const (y := η)).clm_apply continuous_id |>.clm_apply continuous_id)
        continuous_const)
  intro v hv
  have ht : 0 ≤ v 0 := hv.1.symm ▸ zero_le_one
  simpa [mem_closedBall,hv.1] using model_norm hv.2.le ht

instance : CompactSpace Sky := isCompact_iff_compactSpace.mp sky_compact

instance : Nonempty Sky :=
  ⟨⟨![1,0,0,1],rfl,by norm_num [minkowski_eq_mink,mink]⟩⟩

def nullCone : Set Vec := {v | 0 ≤ v 0 ∧ η v v = 0}
abbrev NullCone := ↥nullCone

namespace NullCone

def origin : NullCone := ⟨0,le_rfl,by simp⟩

def radial {s : ℝ} (hs : 0 ≤ s) (ξ : Sky) : NullCone :=
  ⟨s • ξ.val,by simpa [ξ.property.1],by simp [ξ.property.2]⟩

theorem radial_time {s : ℝ} (hs : 0 ≤ s) (ξ : Sky) :
    (radial hs ξ).val 0 = s := by simp [radial,ξ.property.1]

theorem origin_iff (z : NullCone) : z = origin ↔ z.val 0 = 0 := by
  constructor
  · rintro rfl; rfl
  intro h
  have hz := model_norm z.property.2.le z.property.1
  rw [h,norm_le_zero_iff] at hz
  exact Subtype.ext hz

theorem decompose (z : NullCone) :
    z = origin ∨ ∃ s : ℝ, ∃ hs : 0 < s, ∃ ξ : Sky, z = radial hs.le ξ := by
  rcases z.property.1.eq_or_lt with h|h
  · exact Or.inl ((origin_iff z).mpr h.symm)
  let ξ : Sky := ⟨(z.val 0)⁻¹ • z.val,
    by simp [h.ne'],by simp [z.property.2]⟩
  exact Or.inr ⟨_,h,ξ,Subtype.ext (smul_inv_smul₀ h.ne' z.val).symm⟩

theorem radial_inj {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {ξ ζ : Sky}
    (he : radial hs.le ξ = radial ht.le ζ) : s = t ∧ ξ = ζ := by
  have hst := congrArg (fun z : NullCone => z.val 0) he
  rw [radial_time,radial_time] at hst
  subst t
  refine ⟨rfl,Subtype.ext ?_⟩
  have hv : s • ξ.val = s • ζ.val := congrArg Subtype.val he
  simpa only [inv_smul_smul₀ hs.ne'] using congrArg (fun x : Vec => s⁻¹ • x) hv

end NullCone
end Vacuum.Global
