module

public import Vacuum.Repair.SliceInverse

/-!
# Connection and tangential derivatives on a Gaussian initial face
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

variable {M : Lorentz} {A : Data} {s : Set Space} {y : Space}

namespace Slice
variable (h : Slice M s A)
include h

lemma lc_space (hy : y ∈ s) (l i j : Index) :
    lc M l.succ i.succ j.succ (face y) = A.first l i j y := by
  rw [lc_eq (h.domain _ hy),h.P_spatial hy,h.P_spatial hy,h.P_spatial hy,Data.first]
  ring

lemma lc_lapse (hy : y ∈ s) :
    lc M 0 0 0 (face y) = P 0 (ge M 0 0) (face y)/2 := by
  rw [lc_eq (h.domain _ hy)]
  ring

lemma lc_shift (hy : y ∈ s) (i : Index) :
    lc M i.succ 0 0 (face y) = P 0 (ge M i.succ 0) (face y) := by
  rw [lc_eq (h.domain _ hy),h.P_lapse hy]
  ring

lemma lc_normal (hy : y ∈ s) (i j : Index) :
    lc M 0 i.succ j.succ (face y) = A.K y i j := by
  rw [lc_eq (h.domain _ hy),h.P_shift hy,h.P_shift hy,h.normal _ hy]
  ring

lemma lc_tangent (hy : y ∈ s) (a i : Index) :
    lc M a.succ i.succ 0 (face y) = -A.K y a i := by
  rw [lc_eq (h.domain _ hy),h.P_shift' hy,h.P_shift' hy,h.normal _ hy]
  ring

lemma lc_orthogonal (hy : y ∈ s) (i : Index) :
    lc M 0 i.succ 0 (face y) = 0 := by
  rw [lc_eq (h.domain _ hy),h.P_lapse hy,P_congr 0 (ge_symm (h.domain _ hy) 0 i.succ)]
  ring

lemma lc_smooth (hy : y ∈ s) (l i j : Four) :
    ContDiffAt ℝ ∞ (lc M l i j) (face y) := by
  have he : lc M l i j =ᶠ[𝓝 (face y)] fun x =>
      (P i (ge M l j) x + P j (ge M l i) x - P l (ge M i j) x)/2 :=
    (M.isOpen.eventually_mem (h.domain _ hy)).mono fun _ hx => lc_eq hx l i j
  exact ((((P_smooth i (h.ge_reg hy _ _)).add (P_smooth j (h.ge_reg hy _ _))).sub
    (P_smooth l (h.ge_reg hy _ _))).div_const 2).congr_of_eventuallyEq he

lemma derivative_space (hy : y ∈ s) (k l i j : Index) :
    P k.succ (lc M l.succ i.succ j.succ) (face y) = A.dFirst k l i j y := by
  have he (a b c : Index) : P k.succ (P a.succ (ge M b.succ c.succ)) (face y) =
      A.ddg k a b c y := spatial_partial (P_smooth a.succ (h.ge_reg hy _ _))
        (f:=A.dg a b c) ((h.isOpen.eventually_mem hy).mono fun _ hz => h.P_spatial hz a b c) k
  rw [lc_second (h.domain _ hy) (h.smooth _ hy),he,he,he,Data.dFirst]
  ring

lemma derivative_normal (hy : y ∈ s) (k i j : Index) :
    P k.succ (lc M 0 i.succ j.succ) (face y) = A.dk k i j y :=
  spatial_partial (h.lc_smooth hy _ _ _) (f:=A.curv i j)
    ((h.isOpen.eventually_mem hy).mono fun _ hz => h.lc_normal hz i j) k

end Slice

end Einstein
end Vacuum.Repair
