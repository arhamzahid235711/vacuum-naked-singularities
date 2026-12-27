module

public import Vacuum.Repair.Window

/-!
# The filled metric and second form and locality of the cleared constraints
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

namespace Data

def fill (a L : ℝ) (D : Data) : Data where
  g x i j := eucl i j + window a L x * (D.g x i j - eucl i j)
  K x i j := window a L x * D.K x i j

structure EqNear (D E : Data) (x : Space) : Prop where
  g : ∀ i j, D.met i j =ᶠ[𝓝 x] E.met i j
  K : ∀ i j, D.curv i j =ᶠ[𝓝 x] E.curv i j

variable {a L : ℝ} {x : Space} {D E : Data}

lemma EqNear.dg (h : D.EqNear E x) (i j k : Index) :
    D.dg i j k x = E.dg i j k x := (jet_local (h.g j k) [i]).eq_of_nhds

lemma EqNear.ddg (h : D.EqNear E x) (i j k l : Index) :
    D.ddg i j k l x = E.ddg i j k l x := (jet_local (h.g k l) [i,j]).eq_of_nhds

lemma EqNear.dk (h : D.EqNear E x) (i j k : Index) :
    D.dk i j k x = E.dk i j k x := (jet_local (h.K j k) [i]).eq_of_nhds

lemma EqNear.matrix (h : D.EqNear E x) : D.matrix x = E.matrix x := by
  ext i j
  exact (h.g i j).eq_of_nhds

lemma EqNear.cleared (h : D.EqNear E x) : D.cleared x = E.cleared x := by
  have hk (i j) : D.curv i j x = E.curv i j x := (h.K i j).eq_of_nhds
  simp only [Data.cleared, linear, nonlinear, linearH,linearM,remH,remM,principalR,principalK,
    lowerR,lowerK,fundamentalK,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,first,dFirst,adj,det,
    h.matrix,h.dg,h.ddg,h.dk,hk]

lemma fill_g (D : Data) (a L : ℝ) (i j : Index) :
    (fill a L D-flat).met i j = window a L * (D-flat).met i j := by
  funext x
  change eucl i j + window a L x * (D.g x i j - eucl i j) - eucl i j = _
  rw [add_sub_cancel_left]
  rfl

lemma fill_K (D : Data) (a L : ℝ) (i j : Index) :
    (fill a L D-flat).curv i j = window a L * D.curv i j := by
  rw [curv_sub,curv_flat,sub_zero]
  rfl

lemma fill_compact (hL : 0 < L) (D : Data) (a : ℝ) : (fill a L D-flat).Compact := by
  constructor <;> intro i j
  · rw [fill_g]
    exact (window_compact hL).mul_right
  rw [fill_K]
  exact (window_compact hL).mul_right

lemma fill_eq (ha : 0 < a) (hL : 0 < L) (D : Data) (hx : 5/4*a < ‖x‖)
    (hy : ‖x‖ < 3/2*L) : (fill a L D).EqNear D x := by
  constructor <;> intro i j <;> filter_upwards [window_middle_near ha hL hx hy] with y he
  · simp [met,fill,he]
  simp [curv,fill,he]

lemma EqNear.sub (h : D.EqNear E x) (G : Data) : (G-D).EqNear (G-E) x :=
  ⟨fun i j => (EventuallyEq.rfl.sub (h.g i j)),fun i j => (EventuallyEq.rfl.sub (h.K i j))⟩

end Data

variable {m : ℕ} {a L ε : ℝ} {D : Data}

theorem Raw.fill_symmetric (h : Raw m L ε D) (ha : 0 < a) (x : Space) :
    (Data.fill a L D).SymmAt x := by
  by_cases he : window a L x = 0
  · constructor <;> intro i j <;> simp [Data.fill,he,eucl_symm j i]
  have hx : 0 < ‖x‖ := ha.trans (lt_of_not_ge (fun hh => he (window_core ha L hh)))
  have hy : ‖x‖ < 15/8*L := lt_of_not_ge (fun hh => he (window_outer h.outer a hh))
  have hs := (h.vacuum x hx (by linarith [h.outer])).symmetric
  constructor <;> intro i j <;>
    simp only [Data.fill, hs.1 i j, hs.2 i j,eucl_symm i j]

end Vacuum.Repair
