module

public import Vacuum.Repair.VacuumLaunch

/-!
# Cartesian translations, dilations and homogeneity of the initial data and first derivatives
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

def point (r : ℝ) (p x : Space) := r • (x+p)

def zoom (r : ℝ) (p : Space) (A : Data) : Data where
  g x := A.g (point r p x)
  K x i j := r * A.K (point r p x) i j

variable {A : Data}

lemma zoom_g (r : ℝ) (p : Space) (A : Data) (i j : Index) :
    (zoom r p A).met i j = move p (dilate r 1 (A.met i j)) := by
  funext x
  simp [move,dilate,Data.met,zoom,point]

lemma zoom_k (r : ℝ) (p : Space) (A : Data) (i j : Index) :
    (zoom r p A).curv i j = move p (dilate r r (A.curv i j)) := rfl

lemma zoom_g_error (r : ℝ) (p : Space) (A : Data) (i j : Index) :
    (zoom r p A-Data.flat).met i j = move p (dilate r 1 ((A-Data.flat).met i j)) := by
  funext x
  simp only [move,dilate,one_mul]
  rfl

lemma zoom_k_error (r : ℝ) (p : Space) (A : Data) (i j : Index) :
    (zoom r p A).curv i j = move p (dilate r r ((A-Data.flat).curv i j)) := by
  rw [zoom_k,Data.curv_sub,Data.curv_flat,sub_zero]

lemma zoom_smooth (h : A.Smooth) (r : ℝ) (p : Space) : (zoom r p A).Smooth := by
  constructor <;> intro i j
  · rw [zoom_g]
    exact move_smooth (dilate_smooth (h.g _ _) _ _) _
  rw [zoom_k]
  exact move_smooth (dilate_smooth (h.K _ _) _ _) _

lemma zoom_inv (r : ℝ) (p : Space) (A : Data) (x : Space) (i j : Index) :
    (zoom r p A).inv i j x = A.inv i j (point r p x) := rfl

lemma zoom_dg (h : A.Smooth) (r : ℝ) (p x : Space) (i j k : Index) :
    (zoom r p A).dg i j k x = r * A.dg i j k (point r p x) := by
  rw [Data.dg,zoom_g,move_diff ((dilate_smooth (h.g _ _) _ _).differentiable (by simp)),
    diff_dilate ((h.g _ _).differentiable (by simp)),one_mul]
  rfl

lemma zoom_dk (h : A.Smooth) (r : ℝ) (p x : Space) (i j k : Index) :
    (zoom r p A).dk i j k x = r^2 * A.dk i j k (point r p x) := by
  rw [Data.dk,zoom_k,move_diff ((dilate_smooth (h.K _ _) _ _).differentiable (by simp)),
    diff_dilate ((h.K _ _).differentiable (by simp)),sq]
  rfl

lemma zoom_ddg (h : A.Smooth) (r : ℝ) (p x : Space) (a i j k : Index) :
    (zoom r p A).ddg a i j k x = r^2 * A.ddg a i j k (point r p x) := by
  change jet [a,i] ((zoom r p A).met j k) x = _
  rw [zoom_g,move_jet (dilate_smooth (h.g _ _) _ _),
    jet_dilate (contDiff_infty.mp (h.g _ _) 2) _ _ _ le_rfl,one_mul]
  rfl

lemma zoom_first (h : A.Smooth) (r : ℝ) (p x : Space) (a i j : Index) :
    (zoom r p A).first a i j x = r * A.first a i j (point r p x) := by
  simp only [Data.first,zoom_dg h]
  ring

lemma zoom_dFirst (h : A.Smooth) (r : ℝ) (p x : Space) (k a i j : Index) :
    (zoom r p A).dFirst k a i j x = r^2 * A.dFirst k a i j (point r p x) := by
  simp only [Data.dFirst,zoom_ddg h]
  ring

end Einstein
end Vacuum.Repair
