module

public import Vacuum.Repair.SmoothNewton

/-!
# Smoothness of the Cartesian polynomial operator
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

namespace Data

def Compact (D : Data) : Prop :=
  (∀ i j, HasCompactSupport (D.met i j)) ∧ ∀ i j, HasCompactSupport (D.curv i j)

def prolong (w : Word) (D : Data) : Data where
  g x i j := jet w (D.met i j) x
  K x i j := jet w (D.curv i j) x

variable {D E : Data}

lemma Smooth.regular (h : Smooth D) (m : ℕ) : Regular m D :=
  ⟨fun i j => contDiff_infty.mp (h.g i j) _, fun i j => contDiff_infty.mp (h.K i j) _⟩

lemma Smooth.add (h : Smooth D) (k : Smooth E) : Smooth (D+E) :=
  ⟨fun i j => (h.g i j).add (k.g i j),fun i j => (h.K i j).add (k.K i j)⟩

lemma Smooth.sub (h : Smooth D) (k : Smooth E) : Smooth (D-E) :=
  ⟨fun i j => (h.g i j).sub (k.g i j),fun i j => (h.K i j).sub (k.K i j)⟩

lemma smooth_flat : Smooth flat :=
  ⟨fun _ _ => contDiff_const,fun _ _ => contDiff_const⟩

lemma Smooth.prolonged (h : Smooth D) (w : Word) : Smooth (prolong w D) :=
  ⟨fun i j => jet_smooth (h.g i j) w,fun i j => jet_smooth (h.K i j) w⟩

lemma Smooth.adj (h : Smooth D) (i j : Index) : ContDiff ℝ ∞ (D.adj i j) := by
  let F (a b : Fin 2) := D.met (j.succAbove a) (i.succAbove b)
  have hF (a b : Fin 2) : ContDiff ℝ ∞ (F a b) := h.g _ _
  have he : D.adj i j = fun x =>
      ((-1:ℝ) ^ (j.val + i.val)) * (F 0 0 x * F 1 1 x - F 0 1 x * F 1 0 x) := by
    funext x
    rw [Data.adj, Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_two]
    rfl
  rw [he]
  exact contDiff_const.mul (((hF 0 0).mul (hF 1 1)).sub ((hF 0 1).mul (hF 1 0)))

lemma Smooth.det (h : Smooth D) : ContDiff ℝ ∞ D.det := by
  have he : D.det = fun x => ∑ j, D.met 0 j x * D.adj j 0 x :=
    funext fun x => Matrix.det_eq_sum_mul_adjugate_row (D.matrix x) 0
  rw [he]
  exact ContDiff.sum (s := (Finset.univ : Finset Index)) fun i _ => (h.g 0 i).mul (h.adj i 0)

lemma Smooth.dg (h : Smooth D) (p i j : Index) : ContDiff ℝ ∞ (D.dg p i j) :=
  diff_smooth (h.g _ _) p

lemma Smooth.ddg (h : Smooth D) (p q i j : Index) : ContDiff ℝ ∞ (D.ddg p q i j) :=
  diff_smooth (h.dg _ _ _) p

lemma Smooth.dk (h : Smooth D) (p i j : Index) : ContDiff ℝ ∞ (D.dk p i j) :=
  diff_smooth (h.K _ _) p

lemma Smooth.first (h : Smooth D) (l i j : Index) : ContDiff ℝ ∞ (D.first l i j) :=
  contDiff_const.mul (((h.dg _ _ _).add (h.dg _ _ _)).sub (h.dg _ _ _))

lemma Smooth.dFirst (h : Smooth D) (p l i j : Index) : ContDiff ℝ ∞ (D.dFirst p l i j) :=
  contDiff_const.mul (((h.ddg _ _ _ _).add (h.ddg _ _ _ _)).sub (h.ddg _ _ _ _))

lemma Smooth.principalR (h : Smooth D) (i j k l : Index) : ContDiff ℝ ∞ (D.principalR i j k l) :=
  (h.dFirst _ _ _ _).sub (h.dFirst _ _ _ _)

lemma Smooth.principalK (h : Smooth D) (i j k : Index) : ContDiff ℝ ∞ (D.principalK i j k) :=
  (h.dk _ _ _).sub (h.dk _ _ _)

lemma Smooth.lowerR (h : Smooth D) (i j k l a b : Index) :
    ContDiff ℝ ∞ (D.lowerR i j k l a b) :=
  ((h.first _ _ _).mul (h.first _ _ _)).sub ((h.first _ _ _).mul (h.first _ _ _))

lemma Smooth.lowerK (h : Smooth D) (i j k a b : Index) : ContDiff ℝ ∞ (D.lowerK i j k a b) :=
  ((h.first _ _ _).mul (h.K _ _)).sub ((h.first _ _ _).mul (h.K _ _))

lemma Smooth.fundamentalK (h : Smooth D) (i j k l : Index) :
    ContDiff ℝ ∞ (D.fundamentalK i j k l) :=
  ((h.K _ _).mul (h.K _ _)).sub ((h.K _ _).mul (h.K _ _))

lemma Smooth.remH (h : Smooth D) (i j k l : Index) : ContDiff ℝ ∞ (D.remH i j k l) :=
  (((((h.adj i j).mul (h.adj k l)).mul h.det).sub contDiff_const).mul
    (h.principalR i j k l)).add (((h.adj i j).mul (h.adj k l)).mul
      ((h.det.mul (h.fundamentalK i j k l)).add (ContDiff.sum (s := (Finset.univ : Finset Index)) fun a _ =>
        ContDiff.sum (s := (Finset.univ : Finset Index)) fun b _ => (h.adj a b).mul (h.lowerR i j k l a b))))

lemma Smooth.remM (h : Smooth D) (i j k : Index) : ContDiff ℝ ∞ (D.remM i j k) :=
  ((((h.adj j k).mul h.det).sub contDiff_const).mul (h.principalK i j k)).add
    ((h.adj j k).mul (ContDiff.sum (s := (Finset.univ : Finset Index)) fun a _ => ContDiff.sum (s := (Finset.univ : Finset Index)) fun b _ =>
      (h.adj a b).mul (h.lowerK i j k a b)))

lemma Smooth.nonlinear (h : Smooth D) : Potential.Smooth D.nonlinear :=
  ⟨ContDiff.sum (s := (Finset.univ : Finset Index)) fun i _ => ContDiff.sum (s := (Finset.univ : Finset Index)) fun j _ => ContDiff.sum (s := (Finset.univ : Finset Index)) fun k _ =>
     ContDiff.sum (s := (Finset.univ : Finset Index)) fun l _ => h.remH i j k l,
   fun i => ContDiff.sum (s := (Finset.univ : Finset Index)) fun j _ => ContDiff.sum (s := (Finset.univ : Finset Index)) fun k _ => h.remM i j k⟩

lemma Smooth.linear (h : Smooth D) : Potential.Smooth D.linear :=
  ⟨ContDiff.sum (s := (Finset.univ : Finset Index)) fun i _ => ContDiff.sum (s := (Finset.univ : Finset Index)) fun k _ => h.principalR i i k k,
    fun i => ContDiff.sum (s := (Finset.univ : Finset Index)) fun j _ => h.principalK i j j⟩

end Data
end Vacuum.Repair
