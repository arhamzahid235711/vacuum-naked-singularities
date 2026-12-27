module

public import Vacuum.Repair.LocalStability

/-!
# A finite symmetric decomposition of spatial quadratic forms near the identity
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave
namespace Hyper

abbrev Beam := Index ⊕ (Index × Index × Bool)

def eye : Tensor := fun i j => if i = j then 1 else 0

def unit (i : Index) : Shift := fun k => eye i k

def project : Beam → Shift → ℝ
  | .inl i, y => y i
  | .inr (i,j,false), y => y i - y j
  | .inr (i,j,true), y => y i + y j

def vector (d : Beam) (k : Index) := project d (unit k)

def weight (C : Tensor) : Beam → ℝ
  | .inl _ => 1/4
  | .inr (i,j,false) => 1/16 - (C i j - eye i j)/4
  | .inr (i,j,true) => 1/16 + (C i j - eye i j)/4

def Symmetric (C : Tensor) : Prop := ∀ i j, C i j = C j i

def Admissible (C : Tensor) : Prop := Symmetric C ∧ ∀ d, 0 < weight C d

def beamPair (C : Tensor) (y z : Shift) (d : Beam) :=
  weight C d * (project d y * project d z)

def form (C : Tensor) (y z : Shift) := ∑ i, ∑ j, C i j * (y i * z j)

lemma eye_symm : Symmetric eye := by
  intro i j
  simp [eye,eq_comm]

lemma eye_admissible : Admissible eye := by
  refine ⟨eye_symm,?_⟩
  rintro (k|⟨i,j,_|_⟩) <;> norm_num [weight]

lemma project_eq (d : Beam) (y : Shift) : project d y = ∑ k, vector d k * y k := by
  rcases d with i|⟨i,j,_|_⟩ <;>
    simp [vector,project,unit,eye,sub_mul,add_mul,ite_mul,
      Finset.sum_sub_distrib,Finset.sum_add_distrib]

lemma form_eye (y z : Shift) : form eye y z = ∑ i, y i * z i := by
  simp [form,eye]

lemma form_symm {C : Tensor} (hc : Symmetric C) (y z : Shift) :
    form C y z = form C z y := by
  unfold form
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hc j i,mul_comm (y j)]

lemma beam_pair_sum (C : Tensor) (y z : Shift) (i j : Index) :
    (∑ t, beamPair C y z (.inr (i,j,t))) =
      (y i*z i + y j*z j)/8 +
      ((C i j-eye i j)*(y i*z j) + (C i j-eye i j)*(z i*y j))/2 := by
  simp [beamPair,project,weight]
  ring

lemma diagonal_sum (y z : Shift) :
    (∑ i, ∑ j, (y i*z i + y j*z j)/8) = 3/4 * (∑ i, y i*z i) := by
  simp [Index,Fin.sum_univ_three]
  ring

lemma correction_sum (C : Tensor) (y z : Shift) :
    (∑ i, ∑ j,
      ((C i j-eye i j)*(y i*z j) + (C i j-eye i j)*(z i*y j))/2) =
      (form C y z - form eye y z + (form C z y - form eye z y))/2 := by
  simp only [form,← Finset.sum_div,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]

end Hyper
end Vacuum.Repair
