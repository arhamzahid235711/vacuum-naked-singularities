module

public import Vacuum.Repair.WaveReduction

/-!
# The projected evolution equations for the fields, velocities and weighted gradients
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave
namespace Hyper

variable {ι : Type*} [Fintype ι] {Q : Model ι} {r T R : ℝ} {p : Space} {z : Event}
    {H : Band Q r} {Y : Column (Node ι)}

def field (Y : Column (Node ι)) : Column ι := fun i => Y (i,fieldSlot)
def rate (Y : Column (Node ι)) : Column ι := fun i => Y (i,rateSlot)
def rays (d : Beam) (Y : Column (Node ι)) : Column ι := fun i => Y (i,beamSlot d)

def along (d : Beam) (F : Spacetime) (z : Event) := ∑ k, vector d k * sd k F z

lemma axis_along (k : Index) (F : Spacetime) : along (.inl k) F = sd k F := by
  funext z
  simp [along,vector,project,unit,eye]

lemma block_row (H : Band Q r) (Y : Column (Node ι)) (i : ι) (a : Tag) (z : Event) :
    act (H.law.freeze Y) Y (i,a) z =
      ∑ b, ∑ k, block (Q.B (evaluate (field Y) z)) (Q.C (evaluate (field Y) z)) k a b *
        sd k (Y (i,b)) z :=
  blocks_act (block (Q.B (evaluate (field Y) z)) (Q.C (evaluate (field Y) z)))
    i a (fun j k => sd k (Y j) z)

lemma field_row (H : Band Q r) (Y : Column (Node ι)) (i : ι) (z : Event) :
    act (H.law.freeze Y) Y (i,fieldSlot) z = 0 := by
  rw [block_row]
  simp [Tag,block]

lemma rate_row (H : Band Q r) (Y : Column (Node ι)) (i : ι) (z : Event) :
    act (H.law.freeze Y) Y (i,rateSlot) z =
      (∑ k, 2 * Q.B (evaluate (field Y) z) k * sd k (rate Y i) z) +
      ∑ d, Q.scale d (evaluate (field Y) z) * along d (rays d Y i) z := by
  rw [block_row]
  simp only [Tag,Fintype.sum_option,rateSlot,block,zero_mul,Finset.sum_const_zero,zero_add]
  simp only [along,rate,rateSlot,rays,beamSlot,Model.scale,Finset.mul_sum,mul_assoc]

lemma beam_row (H : Band Q r) (Y : Column (Node ι)) (i : ι) (d : Beam) (z : Event) :
    act (H.law.freeze Y) Y (i,beamSlot d) z =
      Q.scale d (evaluate (field Y) z) * along d (rate Y i) z := by
  rw [block_row]
  simp only [Tag,Fintype.sum_option,beamSlot,block,zero_mul,Finset.sum_const_zero,add_zero,zero_add]
  simp only [along,rate,rateSlot,Model.scale,Finset.mul_sum,mul_assoc]

namespace Development
variable (h : Solves H.law T p R Y)
include h

lemma field_deriv (hz : z ∈ cyl T p R) (i : ι) :
    td (field Y i) z = rate Y i z := by
  have hh := h.law z hz (i,fieldSlot)
  rw [field_row,zero_add] at hh
  exact hh

lemma beam_deriv (hz : z ∈ cyl T p R) (i : ι) (d : Beam) :
    td (rays d Y i) z = Q.scale d (evaluate (field Y) z) * along d (rate Y i) z +
      Q.variation d (evaluate (field Y) z) (evaluate (rate Y) z) * Q.raw d (evaluate Y z) i := by
  have hh := h.law z hz (i,beamSlot d)
  rw [beam_row] at hh
  exact hh

lemma rate_deriv (hz : z ∈ cyl T p R) (i : ι) :
    td (rate Y i) z =
      ((∑ k, 2 * Q.B (evaluate (field Y) z) k * sd k (rate Y i) z) +
      ∑ d, Q.scale d (evaluate (field Y) z) * along d (rays d Y i) z) +
        (Q.F i (inputs (evaluate Y z)) - ∑ d, Q.correction d i (evaluate Y z)) := by
  have hh := h.law z hz (i,rateSlot)
  rw [rate_row] at hh
  exact hh

end Development

end Hyper
end Vacuum.Repair
