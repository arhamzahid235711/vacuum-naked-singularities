module

public import Vacuum.Repair.Prolongation

/-!
# The differentiated variable system on an arbitrary open domain
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

variable {ι : Type} [Fintype ι] {Q : Quasi ι} {Y : Column ι} {z : Event} {D : Set Event}

lemma mixed_space {F : Spacetime} (h : ∀ᶠ y in 𝓝 z, SmoothAt F y) (k j : Index) :
    sd k (sd j F) z = sd j (sd k F) z := by
  have h₀ := h.self_of_nhds
  rw [← del_space (smooth_sd h₀ j),← del_space (smooth_sd h₀ k)]
  have he (k) : sd k F =ᶠ[𝓝 z] del (some k) F := h.mono fun _ hy => (del_space hy k).symm
  rw [del_congr _ (he j),del_congr _ (he k),del_comm h₀]

namespace Quasi

def matrixAt (Q : Quasi ι) (Y : Column ι) : Coefficients ι :=
  fun k i j => Q.A k i j ∘ record Y

lemma tangent_act (Q : Quasi ι) (Y : Column ι) (d : Axis) (i : ι) (z : Event) :
    act (Q.tangent.matrixAt (enrich Y)) (enrich Y) (d,i) z =
      act (Q.matrixAt Y) (fun j => enrich Y (d,j)) i z := by
  simp only [act,matrixAt,tangent,principalLayer,matrix,Layer,Function.comp_apply,
    Fintype.sum_prod_type,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  rfl

namespace Solution

variable (h : Q.Solution D Y)
include h

lemma term (hz : z ∈ D) (k : Index) (i j : ι) :
    SmoothAt (Q.matrixAt Y k i j * sd k (Y j)) z :=
  (((h.valid z hz).1 k i j).1.comp z (smooth_record fun i => h.regular i z hz)).mul
    (smooth_sd (h.regular j z hz) k)

lemma principal (hz : z ∈ D) (i : ι) : SmoothAt (act (Q.matrixAt Y) Y i) z :=
  smooth_sum (F:=fun j y => ∑ k, (Q.matrixAt Y k i j * sd k (Y j)) y) fun j =>
    smooth_sum (F:=fun k => Q.matrixAt Y k i j * sd k (Y j)) fun k => h.term hz k i j

lemma diff_term (ho : IsOpen D) (hz : z ∈ D) (l k : Index) (i j : ι) :
    sd l (Q.matrixAt Y k i j * sd k (Y j)) z =
      Q.chain (some l) (Q.A k i j) (record (enrich Y) z) * sd k (Y j) z +
      Q.matrixAt Y k i j z * sd k (sd l (Y j)) z := by
  have hh : ∀ᶠ y in 𝓝 z, SmoothAt (Y j) y :=
    (ho.eventually_mem hz).mono fun y hy => h.regular j y hy
  have hs : SmoothAt (Q.matrixAt Y k i j) z :=
    ((h.valid z hz).1 k i j).1.comp z (smooth_record fun i => h.regular i z hz)
  rw [sd_mul hs (smooth_sd (h.regular j z hz) k),mixed_space hh l k,matrixAt,
    h.spatial hz ((h.valid z hz).1 k i j).1 l]

lemma diff_act (ho : IsOpen D) (hz : z ∈ D) (i : ι) (l : Index) :
    sd l (act (Q.matrixAt Y) Y i) z =
      (∑ j, ∑ k, Q.chain (some l) (Q.A k i j) (record (enrich Y) z) * sd k (Y j) z) +
        act (Q.matrixAt Y) (fun j => sd l (Y j)) i z := by
  let G (j : ι) (k : Index) := Q.matrixAt Y k i j * sd k (Y j)
  have hg (j k) : SmoothAt (G j k) z := h.term hz k i j
  apply (sd_sum (fun j y => ∑ k, G j k y) (fun j => smooth_sum (hg j)) l).trans
  simp_rw [fun j => sd_sum (G j) (hg j) l]
  simp only [G,h.diff_term ho hz,Finset.sum_add_distrib]
  rfl

theorem tangent (ho : IsOpen D) : Q.tangent.Solution D (enrich Y) := by
  refine ⟨?_,fun z hz => smooth.tangent (w:=record (enrich Y) z) (h.valid z hz),?_⟩
  · rintro ⟨_|k,i⟩ z hz
    · exact h.regular i z hz
    exact smooth_sd (h.regular i z hz) k
  intro z hz i
  change _ = act (Q.tangent.matrixAt (enrich Y)) (enrich Y) i z +
    Q.tangent.F i (record (enrich Y) z)
  rcases i with ⟨_|l,i⟩ <;> rw [tangent_act]
  · exact h.solve _ hz i
  let A := act (Q.matrixAt Y) Y i
  let F := Q.F i ∘ record Y
  have he : td (Y i) =ᶠ[𝓝 z] A+F :=
    (ho.eventually_mem hz).mono fun y hy => h.solve y hy i
  have hF : SmoothAt F z := ((h.valid z hz).2 i).comp z
    (smooth_record fun j => h.regular j z hz)
  have hd : sd l F z = Q.chain (some l) (Q.F i) (record (enrich Y) z) :=
    h.spatial hz ((h.valid z hz).2 i) l
  have hs : ∀ᶠ y in 𝓝 z, SmoothAt (Y i) y :=
    (ho.eventually_mem hz).mono fun y hy => h.regular i y hy
  change td (sd l (Y i)) z = _
  rw [mixed hs,sd_congr l he,sd_add (F:=A) (h.principal hz i) hF,hd]
  unfold A
  rw [h.diff_act ho hz,add_comm _ (act _ _ _ _),add_assoc]
  rfl

lemma iter_chain {f : Base ι → ℝ} (ho : IsOpen D) (hz : z ∈ D)
    (hf : ∀ y ∈ D, ContDiffAt ℝ ∞ f (record Y y)) (w : List Axis) (d : Axis) :
    iter (w++[d]) (f ∘ record Y) z = iter w (Q.chain d f ∘ record (enrich Y)) z := by
  rw [iter_append]
  apply iter_congr
  exact (ho.eventually_mem hz).mono fun y hy => h.chain hy (hf y hy) d

end Solution
end Quasi
end LocalWave
end Vacuum.Repair

