module

public import Vacuum.Repair.WaveComparison

/-!
# Exact scaling of first and second derivatives under a spacetime homothety
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave
namespace Hyper

def hom (s : ℝ) (p : Space) (z : Event) : Event := s • z + (0,p)

@[simp] lemma hom_time (s : ℝ) (p : Space) (z : Event) : (hom s p z).1 = s*z.1 := by simp [hom]
@[simp] lemma hom_space (s : ℝ) (p : Space) (z : Event) : (hom s p z).2 = s • z.2+p := rfl

@[simp] lemma hom_face (s : ℝ) (p y : Space) : hom s p (0,y) = (0,s • y+p) := by
  exact Prod.ext (by simp) rfl

lemma hom_smooth (s : ℝ) (p : Space) : ContDiff ℝ ∞ (hom s p) :=
  (contDiff_const_smul s).add contDiff_const

variable {s T R : ℝ} {p q : Space} {z : Event} {F : Spacetime}

lemma pull_del (a : Axis) (h : SmoothAt F (hom s p z)) :
    del a (F ∘ hom s p) z = s * del a F (hom s p z) := by
  have hh := (h.differentiableAt (by simp)).hasFDerivAt.comp z
    (((hasFDerivAt_id (𝕜:=ℝ) z).const_smul s).add_const (0,p))
  unfold del
  erw [hh.fderiv]
  simp

lemma pull_td (h : SmoothAt F (hom s p z)) :
    td (F ∘ hom s p) z = s * td F (hom s p z) := by
  rw [← del_time (h.comp z (hom_smooth ..).contDiffAt),pull_del _ h,del_time h]

lemma pull_sd (h : SmoothAt F (hom s p z)) (k : Index) :
    sd k (F ∘ hom s p) z = s * sd k F (hom s p z) := by
  rw [← del_space (h.comp z (hom_smooth ..).contDiffAt),pull_del _ h,del_space h]

lemma pull_td_near (h : Regular T q R F) (hz : hom s p z ∈ cyl T q R) :
    td (F ∘ hom s p) =ᶠ[𝓝 z] fun y => s * td F (hom s p y) :=
  (((hom_smooth ..).continuous.continuousAt).eventually
    ((cyl_open ..).eventually_mem hz)).mono fun _ hy => pull_td (h _ hy)

lemma pull_sd_near (h : Regular T q R F) (hz : hom s p z ∈ cyl T q R) (k : Index) :
    sd k (F ∘ hom s p) =ᶠ[𝓝 z] fun y => s * sd k F (hom s p y) :=
  (((hom_smooth ..).continuous.continuousAt).eventually
    ((cyl_open ..).eventually_mem hz)).mono fun _ hy => pull_sd (h _ hy) k

lemma pull_td_weight (h : SmoothAt F (hom s p z)) :
    td (fun y => s * F (hom s p y)) z = s^2 * td F (hom s p z) := by
  have hh := (has_td (h.comp z (hom_smooth ..).contDiffAt)).const_mul s
  rw [sq,mul_assoc,← pull_td h]
  exact hh.deriv

lemma pull_sd_weight (h : SmoothAt F (hom s p z)) (k : Index) :
    sd k (fun y => s * F (hom s p y)) z = s^2 * sd k F (hom s p z) := by
  have hh := ((smooth_space (h.comp z (hom_smooth ..).contDiffAt)).differentiableAt
    (by simp)).hasFDerivAt.const_mul s
  rw [sq,mul_assoc,← pull_sd h]
  change fderiv ℝ (fun x => s * atTime (F ∘ hom s p) z.1 x) z.2 (axis k) = _
  rw [hh.fderiv]
  rfl

lemma wave_scale (h : Regular T q R F) (hz : hom s p z ∈ cyl T q R) (B : Shift) (C : Tensor) :
    wave B C (F ∘ hom s p) z = s^2 * wave B C F (hom s p z) := by
  simp only [wave,drift,spatial,td_congr (pull_td_near h hz),
    fun k => sd_congr k (pull_td_near h hz),fun k l => sd_congr k (pull_sd_near h hz l),
    pull_td_weight (h.time _ hz),pull_sd_weight (h.time _ hz),
    fun k l => pull_sd_weight (h.space k _ hz) l,mul_sub,Finset.mul_sum]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Hyper
end Vacuum.Repair
