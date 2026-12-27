module

public import Vacuum.Repair.York

/-!
# The exact scalar and vector Laplacians in the repair variables
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

namespace Potential

variable {U V : Potential}

lemma Regular.york_linearH (h : Regular 2 U) (x : Space) :
    (york U).linearH x = lap (scalar U) x := by
  unfold Data.linearH lap
  simp only [Data.principalR, Pi.sub_apply, Data.dFirst, h.york_ddg]
  simp [eucl, Index, Fin.sum_univ_three]
  ring

lemma Regular.york_linearM (h : Regular 2 U) (i : Index) (x : Space) :
    (york U).linearM i x = lap (vector U i) x := by
  have he (j : Index) : diff j (diff i (vector U j)) = diff i (diff j (vector U j)) :=
    diff_comm (by simpa using h.X j) j i
  have hh := h.diff_div i x
  unfold Data.linearM lap
  simp only [Data.principalK, Pi.sub_apply, h.york_dk, he, eucl_self]
  simp [Index, Fin.sum_univ_three, eucl] at hh ⊢
  fin_cases i <;> simp [Index] at * <;> linarith

theorem Regular.diagonal (h : Regular 2 U) : (york U).linear = laplace U := by
  funext x
  exact Prod.ext (h.york_linearH x) (funext fun i => h.york_linearM i x)

@[simp] lemma scalar_sub (U V : Potential) : scalar (U-V) = scalar U - scalar V := rfl
@[simp] lemma vector_sub (U V : Potential) (i : Index) :
    vector (U-V) i = vector U i - vector V i := rfl

lemma york_sub (hu : Regular 2 U) (hv : Regular 2 V) :
    york (U - V) = york U - york V := by
  have he (i j : Index) : diff i (vector (U-V) j) = diff i (vector U j) - diff i (vector V j) :=
    diff_sub ((hu.X j).differentiable (by norm_num)) ((hv.X j).differentiable (by norm_num)) i
  have hd : divergence (U-V) = divergence U - divergence V := by
    funext x
    simp only [divergence, he, Pi.sub_apply, Finset.sum_sub_distrib]
  apply Data.ext
  · intro i j
    simp [york_met, smul_sub]
  intro i j
  simp only [Data.curv_sub, york_curv, hd, smul_sub, strain, he]
  abel

@[simp] lemma york_zero : york 0 = 0 := by
  apply Data.ext
  · intro i j
    simp [york_met, show scalar 0 = 0 from rfl]
  intro i j
  funext x
  simp [york_curv, strain, divergence, show ∀ i, vector 0 i = 0 from fun _ => rfl]

end Potential

namespace Data

variable {D E : Data} {m : ℕ}

lemma Regular.g_diff (h : Regular m D) (i j : Index) :
    Differentiable ℝ (D.met i j) := (h.g i j).differentiable (by simp)

lemma Regular.k_diff (h : Regular m D) (i j : Index) :
    Differentiable ℝ (D.curv i j) := (h.K i j).differentiable (by simp)

lemma Regular.dg_diff (h : Regular m D) (k i j : Index) :
    Differentiable ℝ (D.dg k i j) :=
  (diff_regular (h.g i j) k (n := m+1) le_rfl).differentiable (by simp)

lemma Regular.add (h : Regular m D) (h' : Regular m E) : Regular m (D+E) :=
  ⟨fun i j => (h.g i j).add (h'.g i j),fun i j => (h.K i j).add (h'.K i j)⟩

lemma Regular.dg_add (h : Regular m D) (h' : Regular m E) (p i j : Index) :
    (D+E).dg p i j = D.dg p i j + E.dg p i j :=
  diff_add (h.g_diff i j) (h'.g_diff i j) p

lemma Regular.dk_add (h : Regular m D) (h' : Regular m E) (p i j : Index) :
    (D+E).dk p i j = D.dk p i j + E.dk p i j :=
  diff_add (h.k_diff i j) (h'.k_diff i j) p

lemma Regular.ddg_add (h : Regular m D) (h' : Regular m E) (p q i j : Index) :
    (D+E).ddg p q i j = D.ddg p q i j + E.ddg p q i j := by
  rw [ddg, h.dg_add h', diff_add (h.dg_diff q i j) (h'.dg_diff q i j)]
  rfl

lemma Regular.principalR_add (h : Regular m D) (h' : Regular m E)
    (i j k l : Index) : (D+E).principalR i j k l = D.principalR i j k l + E.principalR i j k l := by
  funext x
  simp only [principalR, dFirst, Pi.sub_apply, h.ddg_add h', Pi.add_apply]
  ring

lemma Regular.principalK_add (h : Regular m D) (h' : Regular m E)
    (i j k : Index) : (D+E).principalK i j k = D.principalK i j k + E.principalK i j k := by
  simp only [principalK, h.dk_add h']
  abel

theorem Regular.linear_add (h : Regular m D) (h' : Regular m E) :
    (D+E).linear = D.linear + E.linear := by
  funext x
  apply Prod.ext
  · change (D+E).linearH x = D.linearH x + E.linearH x
    simp only [linearH, h.principalR_add h', Pi.add_apply, Finset.sum_add_distrib]
  funext i
  change (D+E).linearM i x = D.linearM i x + E.linearM i x
  simp only [linearM, h.principalK_add h', Pi.add_apply, Finset.sum_add_distrib]

theorem Regular.correction (h : Regular m D) {U : Potential} (hu : Potential.Regular (m+2) U) :
    (D + Potential.york U).cleared =
      D.linear + Potential.laplace U + (D + Potential.york U).nonlinear := by
  rw [cleared, h.linear_add hu.york_regular, (hu.lower (show 2 ≤ m+2 by omega)).diagonal]

end Data
end Vacuum.Repair
