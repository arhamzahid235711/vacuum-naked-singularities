module

public import Vacuum.Repair.Consistency

/-!
# Directional product and chain rules for the wave reduction
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave
namespace Hyper

variable {F G : Spacetime} {z : Event}

lemma along_smooth (h : SmoothAt F z) (d : Beam) : SmoothAt (along d F) z :=
  ContDiffAt.sum (s:=Finset.univ) (fun k _ => contDiffAt_const.mul (smooth_sd h k))

lemma along_congr (d : Beam) (h : F =ᶠ[𝓝 z] G) : along d F z = along d G z :=
  Finset.sum_congr rfl fun k _ => congrArg (vector d k * ·) (sd_congr k h)

lemma along_mul (h : SmoothAt F z) (k : SmoothAt G z) (d : Beam) :
    along d (F*G) z = along d F z * G z + F z * along d G z := by
  simp only [along,sd_mul h k]
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma sd_along (h : SmoothAt F z) (k : Index) (d : Beam) :
    sd k (along d F) z = ∑ i, vector d i * sd k (sd i F) z := by
  apply (sd_sum (fun i y => vector d i * sd i F y)
    (fun i => contDiffAt_const.mul (smooth_sd h i)) k).trans
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh := sd_mul (F:=fun _ => vector d i) contDiffAt_const (smooth_sd h i) k
  have hc : sd k (fun _ => vector d i) z = 0 := by
    change fderiv ℝ (fun _ : Space => vector d i) z.2 (axis k) = 0
    simp
  rw [hc,zero_mul,zero_add] at hh
  exact hh

lemma td_along (h : SmoothAt F z) (d : Beam) :
    td (along d F) z = ∑ i, vector d i * td (sd i F) z :=
  (HasDerivAt.fun_sum (u:=Finset.univ) (A:=fun i t => vector d i * sd i F (t,z.2))
    (fun i _ => (has_td (smooth_sd h i)).const_mul _)).deriv

variable {ι : Type*} [Fintype ι] {U : Column ι} {f : State ι → ℝ}

lemma sd_chain (h : ∀ i, SmoothAt (U i) z) (hf : ContDiffAt ℝ ∞ f (evaluate U z))
    (k : Index) :
    sd k (f ∘ evaluate U) z =
      fderiv ℝ f (evaluate U z) (fun i => sd k (U i) z) := by
  rw [← del_space (hf.comp (f:=evaluate U) z (smooth_evaluate h))]
  have hh := (hf.differentiableAt (by simp)).hasFDerivAt.comp z
    ((smooth_evaluate h).differentiableAt (by simp)).hasFDerivAt
  have he : fderiv ℝ (evaluate U) z (direction (some k)) = fun i => sd k (U i) z := by
    unfold evaluate
    rw [fderiv_pi (φ := U) (fun i => (h i).differentiableAt (by simp))]
    exact funext fun i => del_space (h i) k
  rw [del,hh.fderiv,ContinuousLinearMap.comp_apply,he]

lemma along_chain (h : ∀ i, SmoothAt (U i) z) (hf : ContDiffAt ℝ ∞ f (evaluate U z))
    (d : Beam) :
    along d (f ∘ evaluate U) z =
      fderiv ℝ f (evaluate U z) (fun i => along d (U i) z) := by
  have he : (fun i => along d (U i) z) =
      ∑ k, vector d k • (fun i => sd k (U i) z) := by
    funext i
    simp [along,Finset.sum_apply]
  rw [he,map_sum]
  simp only [along,sd_chain h hf,map_smul,smul_eq_mul]

end Hyper
end Vacuum.Repair
