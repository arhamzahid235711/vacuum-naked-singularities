module

public import Vacuum.Repair.Directional

/-!
# Recovery of the genuine second-order spatial operator
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave
namespace Hyper

def spatial (C : Tensor) (F : Spacetime) (z : Event) :=
  ∑ k, ∑ j, C k j * sd k (sd j F) z

def drift (B : Shift) (F : Spacetime) (z : Event) :=
  ∑ k, 2 * B k * sd k (td F) z

def wave (B : Shift) (C : Tensor) (F : Spacetime) (z : Event) :=
  td (td F) z - drift B F z - spatial C F z

variable {F : Spacetime} {z : Event} {C : Tensor}

lemma along_square (h : SmoothAt F z) (d : Beam) :
    along d (along d F) z =
      ∑ k, ∑ j, (vector d k * vector d j) * sd k (sd j F) z := by
  rw [along]
  simp only [sd_along h,Finset.mul_sum,mul_assoc]

theorem Admissible.spatial_eq (h : Admissible C) (hf : SmoothAt F z) :
    ∑ d, multiplier C d ^ 2 * along d (along d F) z =
      spatial C F z := by
  simp_rw [along_square hf,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← h.complete k j,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma weighted_along {g W : Spacetime} {d : Beam} (h : SmoothAt g z)
    (hf : SmoothAt F z) (hw : W =ᶠ[𝓝 z] g * along d F) :
    g z * along d W z - along d g z * W z = (g z)^2 * along d (along d F) z := by
  rw [along_congr d hw,along_mul h (along_smooth hf d),hw.eq_of_nhds,Pi.mul_apply]
  ring

variable {ι : Type*} [Fintype ι] {Q : Model ι} {r T R : ℝ} {p : Space}
    {H : Band Q r} {Y : Column (Node ι)}

namespace Development
variable (h : Solves H.law T p R Y) (hi : Aligned Q p R Y)
include h hi

lemma correction_eq (hz : z ∈ cyl T p R) (d : Beam) (i : ι) :
    Q.correction d i (evaluate Y z) =
      along d (Q.scale d ∘ evaluate (field Y)) z * rays d Y i z := by
  have he : Q.raw d (evaluate Y z) = fun j => along d (field Y j) z :=
    funext (recovered_gradient h hi hz d)
  rw [Model.correction,he,along_chain (U:=field Y)
    (fun i => h.regular (i,fieldSlot) z hz) (scalar_reg h hz d)]
  rfl

lemma beam_principal (hz : z ∈ cyl T p R) (i : ι) :
    (∑ d, Q.scale d (evaluate (field Y) z) * along d (rays d Y i) z) -
        ∑ d, Q.correction d i (evaluate Y z) =
      spatial (Q.C (evaluate (field Y) z)) (field Y i) z := by
  have ha : Admissible (Q.C (evaluate (field Y) z)) := (H.valid _ (h.ball z hz)).positive
  rw [← Finset.sum_sub_distrib,← ha.spatial_eq (F:=field Y i) (h.regular (i,fieldSlot) z hz)]
  apply Finset.sum_congr rfl
  intro d _
  rw [correction_eq h hi hz]
  have hs : SmoothAt (Q.scale d ∘ evaluate (field Y)) z :=
    (scalar_reg h hz d).comp _ (smooth_evaluate (fun i => h.regular (i,fieldSlot) z hz))
  apply weighted_along (W:=rays d Y i) (F:=field Y i) (d:=d) hs (h.regular _ _ hz)
  filter_upwards [(cyl_open ..).mem_nhds hz] with y hy
  exact compatible h hi hy d i

end Development

end Hyper
end Vacuum.Repair
