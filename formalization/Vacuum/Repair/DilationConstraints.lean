module

public import Vacuum.Repair.DilationData

/-!
# Both unmodified spacelike Einstein constraints have homogeneity two
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

variable {A : Data} (h : A.Smooth) (r : ℝ) (p x : Space)
include h

lemma zoom_blockR (i j k l : Index) :
    (zoom r p A).blockedR i j k l x = r^2 * A.blockedR i j k l (point r p x) := by
  simp only [Data.blockedR,Data.principalR,Data.lowerR,Pi.sub_apply,Pi.mul_apply,
    zoom_inv,zoom_first h,zoom_dFirst h,mul_add,Finset.mul_sum]
  congr 1
  · ring
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma zoom_blockK (i j k : Index) :
    (zoom r p A).blockedK i j k x = r^2 * A.blockedK i j k (point r p x) := by
  simp only [Data.blockedK,Data.principalK,Data.lowerK,Pi.sub_apply,Pi.mul_apply,
    zoom_inv,zoom_first h,zoom_dk h,mul_add,Finset.mul_sum]
  congr 1
  · ring
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Data.curv,zoom]
  ring

lemma zoom_hamiltonian :
    (zoom r p A).hamiltonian x = r^2 * A.hamiltonian (point r p x) := by
  simp only [Data.hamiltonian,Finset.mul_sum,zoom_inv,zoom_blockR h]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [Data.fundamentalK,Pi.sub_apply,Pi.mul_apply,Data.curv,zoom]
  ring

lemma zoom_momentum (i : Index) :
    (zoom r p A).momentum i x = r^2 * A.momentum i (point r p x) := by
  simp only [Data.momentum,Finset.mul_sum,zoom_inv,zoom_blockK h]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem zoom_vacuum (hv : A.VacuumAt (point r p x)) : (zoom r p A).VacuumAt x := by
  refine ⟨⟨hv.symmetric.1,fun i j => congrArg (r*·) (hv.symmetric.2 i j)⟩,
    hv.metric,hv.nonsingular,Prod.ext ?_ ?_⟩
  · change (zoom r p A).hamiltonian x = 0
    have he : A.hamiltonian (point r p x) = 0 := congrArg Prod.fst hv.constraints
    rw [zoom_hamiltonian h,he,mul_zero]
  funext i
  change (zoom r p A).momentum i x = 0
  have he : A.momentum i (point r p x) = 0 := congrArg (fun z => z.2 i) hv.constraints
  rw [zoom_momentum h,he,mul_zero]

omit h in
lemma zoom_lapse : lapseRate (zoom r p A) x = r * lapseRate A (point r p x) := by
  simp only [lapseRate,zoom_inv,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [zoom]; ring

lemma zoom_shift (l : Index) : shiftRate (zoom r p A) l x = r * shiftRate A l (point r p x) := by
  simp only [shiftRate,zoom_inv,zoom_first h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Einstein
end Vacuum.Repair
