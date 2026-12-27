module

public import Vacuum.Repair.Degree

/-!
# Uniform determinant and adjugate estimates

The zero-order value at the Euclidean metric is separated before
controlling the nonlinear remainder.
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Vacuum.Repair

def Coefficient (m : ℕ) (d : ℝ) (F : Data → Scalar) : Prop :=
  Degree m d 0 0 0 F ∧ Degree m d 0 1 0 (fun D => F D - F Data.flat)

namespace Coefficient

variable {m : ℕ} {d : ℝ} {F G : Data → Scalar}

lemma flat (h : Coefficient m d F) : Degree m d 0 0 0 (fun _ => F Data.flat) := by
  have hh := h.1.sub (h.2.grade (u := 0) (by decide) le_rfl)
  simpa only [sub_sub_cancel] using hh

lemma add (h : Coefficient m d F) (k : Coefficient m d G) :
    Coefficient m d (fun D => F D + G D) := by
  refine ⟨h.1.add k.1,?_⟩
  simp only [add_sub_add_comm]
  exact h.2.add k.2

lemma sub (h : Coefficient m d F) (k : Coefficient m d G) :
    Coefficient m d (fun D => F D - G D) := by
  refine ⟨h.1.sub k.1,?_⟩
  have he : (fun D => F D - G D - (F Data.flat - G Data.flat)) =
      fun D => (F D - F Data.flat) - (G D - G Data.flat) := by
    funext D; abel
  rw [he]
  exact h.2.sub k.2

lemma smul (h : Coefficient m d F) (z : ℝ) :
    Coefficient m d (fun D => z • F D) := by
  refine ⟨h.1.smul z,?_⟩
  simp only [← smul_sub]
  exact h.2.smul z

lemma mul (h : Coefficient m d F) (k : Coefficient m d G) :
    Coefficient m d (fun D => F D * G D) := by
  have h₀ := h.1.mul k.1 le_rfl le_rfl (u := 0) (v := 0) le_rfl le_rfl le_rfl
  have h₁ := h.2.mul k.1 le_rfl le_rfl (u := 1) (v := 0) le_rfl le_rfl (by decide)
  have h₂ := h.flat.mul k.2 le_rfl le_rfl (u := 1) (v := 0) le_rfl (by decide) le_rfl
  rw [add_zero] at h₀ h₁ h₂
  refine ⟨h₀,?_⟩
  have he : (fun D => F D * G D - F Data.flat * G Data.flat) =
      fun D => (F D - F Data.flat) * G D + F Data.flat * (G D - G Data.flat) := by
    funext D; ring
  rw [he]
  exact h₁.add h₂

lemma sum (F : Index → Data → Scalar) (h : ∀ i, Coefficient m d (F i)) :
    Coefficient m d (fun D x => ∑ i, F i D x) := by
  refine ⟨Degree.sum _ (fun i => (h i).1),?_⟩
  have he : (fun D => (fun x => ∑ i, F i D x) - (fun x => ∑ i, F i Data.flat x)) =
      fun D x => ∑ i, (F i D - F i Data.flat) x := by
    funext D x; simp [Finset.sum_sub_distrib]
  rw [he]
  exact Degree.sum _ (fun i => (h i).2)

lemma met (m : ℕ) (d : ℝ) (i j : Index) :
    Coefficient m d (fun D => D.met i j) := by
  have h : Degree m d 0 1 0 (fun D => D.met i j - Data.flat.met i j) :=
    Degree.primitive fun _ _ hP => hP.met i j
  refine ⟨?_,h⟩
  have he : (fun D : Data => D.met i j) =
      (fun D => D.met i j - Data.flat.met i j + Data.flat.met i j) :=
    funext fun D => (sub_add_cancel _ _).symm
  rw [he]
  exact (h.grade (by decide) le_rfl).add (Degree.constant m d _)

lemma adj (m : ℕ) (d : ℝ) (i j : Index) :
    Coefficient m d (fun D => D.adj i j) := by
  let F (a b : Fin 2) (D : Data) := D.met (j.succAbove a) (i.succAbove b)
  have hF (a b : Fin 2) : Coefficient m d (F a b) := met m d _ _
  have he : (fun D : Data => D.adj i j) = fun D =>
      ((-1:ℝ) ^ (j.val + i.val)) • (F 0 0 D * F 1 1 D - F 0 1 D * F 1 0 D) := by
    funext D x
    rw [Data.adj, Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_two]
    rfl
  rw [he]
  exact (((hF 0 0).mul (hF 1 1)).sub ((hF 0 1).mul (hF 1 0))).smul _

lemma det (m : ℕ) (d : ℝ) : Coefficient m d Data.det := by
  have he : Data.det = fun D x => ∑ j, (D.met 0 j * D.adj j 0) x :=
    funext fun D => funext fun x => Matrix.det_eq_sum_mul_adjugate_row (D.matrix x) 0
  rw [he]
  exact sum _ fun j => (met m d 0 j).mul (adj m d j 0)

end Coefficient
end Vacuum.Repair
