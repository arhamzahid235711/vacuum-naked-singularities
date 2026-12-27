module

public import Vacuum.Repair.LinearWave

/-!
# Every auxiliary residual of a linear variable-coefficient wave
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave
namespace Hyper

variable {ι : Type*} [Fintype ι] {T R c : ℝ} {p : Space} {z : Event}
    {B : DriftField} {C : SpatialField} {U : Column ι}

def residual (B : DriftField) (C : SpatialField) (U : Column ι) :=
  remainder (tensorField ι B C) (liftedState C U)

lemma residual_field (B : DriftField) (C : SpatialField) (U : Column ι) (i : ι) (z : Event) :
    residual B C U (i,fieldSlot) z = td (U i) z := by
  rw [residual,remainder,tensor_row]
  simp [Tag,block]
  rfl

lemma principal_rate (B : DriftField) (C : SpatialField) (U : Column ι)
    (i : ι) (z : Event) :
    act (tensorField ι B C) (liftedState C U) (i,rateSlot) z =
      drift (B z) (U i) z + ∑ d,
        speedField C d z * along d (liftedState C U (i,beamSlot d)) z := by
  rw [tensor_row]
  simp only [Tag,Fintype.sum_option,rateSlot,block,zero_mul,Finset.sum_const_zero,zero_add]
  simp only [along,drift,speedField,liftedState,Finset.mul_sum,mul_assoc]

lemma principal_beam (B : DriftField) (C : SpatialField) (U : Column ι)
    (i : ι) (d : Beam) (z : Event) :
    act (tensorField ι B C) (liftedState C U) (i,beamSlot d) z =
      speedField C d z * along d (td (U i)) z := by
  rw [tensor_row]
  simp only [Tag,Fintype.sum_option,beamSlot,block,zero_mul,Finset.sum_const_zero,add_zero,zero_add]
  simp only [along,speedField,liftedState,Finset.mul_sum,mul_assoc]

namespace Causal
variable (h : Causal T p R c B C) (hu : ∀ i, Regular T p R (U i))
include h hu

lemma residual_beam (hz : z ∈ cyl T p R) (i : ι) (d : Beam) :
    residual B C U (i,beamSlot d) z =
      td (speedField C d) z * along d (U i) z := by
  rw [residual,remainder,principal_beam]
  change td (speedField C d * along d (U i)) z - _ = _
  rw [td_mul (h.multiplier_reg d z hz) (along_smooth (hu i z hz) d),
    td_along (hu i z hz)]
  simp_rw [fun k => (hu i).td_sd hz k]
  exact add_sub_cancel_right _ _

lemma residual_rate (hz : z ∈ cyl T p R) (i : ι) :
    residual B C U (i,rateSlot) z = wave (B z) (C z) (U i) z -
      ∑ d, along d (speedField C d) z * liftedState C U (i,beamSlot d) z := by
  have he :
      (∑ d, speedField C d z * along d (liftedState C U (i,beamSlot d)) z) -
      ∑ d, along d (speedField C d) z * liftedState C U (i,beamSlot d) z =
        Hyper.spatial (C z) (U i) z := by
    rw [← Finset.sum_sub_distrib,← (h.positive _ hz).spatial_eq (hu i z hz)]
    exact Finset.sum_congr rfl fun d _ => weighted_along (d:=d) (W:=liftedState C U (i,beamSlot d))
      (h.multiplier_reg d z hz) (hu i z hz) (EventuallyEq.rfl)
  rw [residual,remainder,principal_rate,wave,← he]
  change td (td (U i)) z - (_ + _) = _
  ring

end Causal

end Hyper
end Vacuum.Repair
