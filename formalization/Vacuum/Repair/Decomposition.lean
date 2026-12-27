module

public import Vacuum.Repair.Beams

/-!
# Positive smooth frame weights with exact matrix reconstruction
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave
namespace Hyper

variable {C : Tensor}

theorem beam_decomposition (h : Symmetric C) (y z : Shift) :
    ∑ d, beamPair C y z d = form C y z := by
  rw [Fintype.sum_sum_type]
  have h₀ : (∑ i, beamPair C y z (.inl i)) = 1/4 * ∑ i, y i * z i :=
    (Finset.mul_sum ..).symm
  rw [h₀]
  simp only [Fintype.sum_prod_type,beam_pair_sum,Finset.sum_add_distrib,diagonal_sum,
    correction_sum,form_symm h z y,form_symm eye_symm z y,form_eye]
  ring

def multiplier (C : Tensor) (d : Beam) := Real.sqrt (weight C d)

lemma Admissible.positive (h : Admissible C) (d : Beam) : 0 < multiplier C d :=
  Real.sqrt_pos.mpr (h.2 _)

lemma multiplier_axis (C : Tensor) (k : Index) : multiplier C (.inl k) = 1/2 := by
  change Real.sqrt (1/4) = _
  rw [Real.sqrt_div zero_le_one,Real.sqrt_one]
  rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]

theorem Admissible.bilinear (h : Admissible C) (y z : Shift) :
    ∑ d, multiplier C d ^ 2 * (project d y * project d z) = form C y z := by
  simp_rw [multiplier,fun d => Real.sq_sqrt (h.2 d).le]
  exact beam_decomposition h.1 y z

theorem Admissible.complete (h : Admissible C) (k l : Index) :
    ∑ d, multiplier C d ^ 2 * (vector d k * vector d l) = C k l := by
  apply (h.bilinear (unit k) (unit l)).trans
  simp [form,unit,eye]

lemma flat_energy (x : Space) :
    ∑ d, (multiplier eye d * project d (fun i => x i))^2 = ‖x‖^2 := by
  have hh := eye_admissible.bilinear (fun i => x i) (fun i => x i)
  rw [form_eye] at hh
  rw [EuclideanSpace.real_norm_sq_eq]
  simp_rw [mul_pow]
  simpa only [sq] using hh

lemma weight_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {F : E → Tensor} (h : ∀ i j, ContDiffAt ℝ ∞ (fun y => F y i j) x) (d : Beam) :
    ContDiffAt ℝ ∞ (fun y => weight (F y) d) x := by
  rcases d with i|⟨i,j,_|_⟩
  · exact contDiffAt_const
  · exact contDiffAt_const.sub (((h i j).sub contDiffAt_const).div_const _)
  exact contDiffAt_const.add (((h i j).sub contDiffAt_const).div_const _)

lemma multiplier_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {F : E → Tensor} (h : ∀ i j, ContDiffAt ℝ ∞ (fun y => F y i j) x)
    (ha : Admissible (F x)) (d : Beam) :
    ContDiffAt ℝ ∞ (fun y => multiplier (F y) d) x :=
  (weight_regular h d).sqrt (ha.2 d).ne'

end Hyper
end Vacuum.Repair
