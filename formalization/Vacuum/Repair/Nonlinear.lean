module

public import Vacuum.Repair.Coefficient

/-!
# Uniform quadratic estimates for every nonlinear term of the constraints
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Vacuum.Repair.Degree

variable {m : ℕ} {d : ℝ} {F G : Data → Scalar}

lemma quadratic (h : Degree m d 1 1 0 F) (k : Degree m d 1 1 0 G) :
    Degree m d 2 2 1 (fun D => F D * G D) := by
  have hh := h.mul k zero_le_one zero_le_one (u := 2) (v := 1) le_rfl le_rfl le_rfl
  rw [one_add_one_eq_two] at hh
  exact hh

lemma error_mul (h : Degree m d 0 1 0 F) (k : Degree m d 2 1 0 G) :
    Degree m d 2 2 1 (fun D => F D * G D) := by
  have hh := h.mul k le_rfl zero_le_two (u := 2) (v := 1) le_rfl le_rfl le_rfl
  rw [zero_add] at hh
  exact hh

lemma coefficient_mul (h : Coefficient m d F) (k : Degree m d 2 2 1 G) :
    Degree m d 2 2 1 (fun D => F D * G D) := by
  have hh := h.1.mul k le_rfl zero_le_two (u := 2) (v := 1) le_rfl (by decide) le_rfl
  rw [zero_add] at hh
  exact hh

variable (m d)

lemma curv (i j : Index) : Degree m d 1 1 0 (fun D => D.curv i j) :=
  primitive fun _ _ h => h.curv i j

lemma dg (p i j : Index) : Degree m d 1 1 0 (fun D => D.dg p i j) :=
  primitive fun _ _ h => h.dg p i j

lemma ddg (p q i j : Index) : Degree m d 2 1 0 (fun D => D.ddg p q i j) :=
  primitive fun _ _ h => h.ddg p q i j

lemma dk (p i j : Index) : Degree m d 2 1 0 (fun D => D.dk p i j) :=
  primitive fun _ _ h => h.dk p i j

lemma first (l i j : Index) : Degree m d 1 1 0 (fun D => D.first l i j) :=
  (((dg m d i l j).add (dg m d j l i)).sub (dg m d l i j)).smul (2⁻¹:ℝ)

lemma dFirst (p l i j : Index) : Degree m d 2 1 0 (fun D => D.dFirst p l i j) :=
  (((ddg m d p i l j).add (ddg m d p j l i)).sub (ddg m d p l i j)).smul (2⁻¹:ℝ)

lemma principalR (i j k l : Index) : Degree m d 2 1 0 (fun D => D.principalR i j k l) :=
  (dFirst m d k l i j).sub (dFirst m d j l i k)

lemma principalK (i j k : Index) : Degree m d 2 1 0 (fun D => D.principalK i j k) :=
  (dk m d j k i).sub (dk m d i j k)

lemma lowerR (i j k l a b : Index) : Degree m d 2 2 1 (fun D => D.lowerR i j k l a b) :=
  ((first m d a j l).quadratic (first m d b i k)).sub
    ((first m d a k l).quadratic (first m d b i j))

lemma lowerK (i j k a b : Index) : Degree m d 2 2 1 (fun D => D.lowerK i j k a b) :=
  ((first m d b i k).quadratic (curv m d j a)).sub
    ((first m d b j k).quadratic (curv m d a i))

lemma fundamentalK (i j k l : Index) : Degree m d 2 2 1 (fun D => D.fundamentalK i j k l) :=
  ((curv m d i j).quadratic (curv m d k l)).sub
    ((curv m d i l).quadratic (curv m d j k))

lemma remH (i j k l : Index) : Degree m d 2 2 1 (fun D => D.remH i j k l) := by
  have H := (Coefficient.adj m d i j).mul (Coefficient.adj m d k l)
  have E := (H.mul (Coefficient.det m d)).2
  have e : Data.flat.adj i j * Data.flat.adj k l * Data.flat.det =
      fun _ => eucl i j * eucl k l := by funext x; simp
  simp only [e] at E
  exact (E.error_mul (principalR m d i j k l)).add (coefficient_mul H
    ((coefficient_mul (Coefficient.det m d) (fundamentalK m d i j k l)).add
      (sum _ (fun a => sum _ (fun b =>
        coefficient_mul (Coefficient.adj m d a b) (lowerR m d i j k l a b))))))

lemma remM (i j k : Index) : Degree m d 2 2 1 (fun D => D.remM i j k) := by
  have H := Coefficient.adj m d j k
  have E := (H.mul (Coefficient.det m d)).2
  have e : Data.flat.adj j k * Data.flat.det = fun _ => eucl j k := by funext x; simp
  simp only [e] at E
  exact (E.error_mul (principalK m d i j k)).add
    (coefficient_mul H (sum _ (fun a => sum _ (fun b =>
      coefficient_mul (Coefficient.adj m d a b) (lowerK m d i j k a b)))))

lemma scalar : Degree m d 2 2 1 (fun D => Potential.scalar D.nonlinear) :=
  sum _ fun i => sum _ fun j => sum _ fun k => sum _ fun l => remH m d i j k l

lemma vector (i : Index) : Degree m d 2 2 1 (fun D => Potential.vector D.nonlinear i) :=
  sum _ fun j => sum _ fun k => remM m d i j k

lemma linScalar : Degree m d 2 1 0 (fun D => Potential.scalar D.linear) :=
  sum _ fun i => sum _ fun k => principalR m d i i k k

lemma linVector (i : Index) : Degree m d 2 1 0 (fun D => Potential.vector D.linear i) :=
  sum _ fun j => principalK m d i j j

end Vacuum.Repair.Degree
