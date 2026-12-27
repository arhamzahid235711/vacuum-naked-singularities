module

public import Vacuum.Repair.SpacetimePartial

/-!
# Differentiating the local PDE, including all coefficient terms
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι : Type*} [Fintype ι] {r T R : ℝ} {p : Space} {z : Event}
    {U : Column ι} {f : State ι → ℝ} {L : Law ι r}

lemma Coeff.del_eq (hf : Coeff r f) (hu : ∀ i, SmoothAt (U i) z)
    (hb : ‖evaluate U z‖ ≤ r) (d : Axis) :
    del d (f ∘ evaluate U) z = ∑ i, componentD f i (evaluate U z) * del d (U i) z := by
  have hh := (hf.diff _ hb).hasFDerivAt.comp z
    ((smooth_evaluate hu).differentiableAt (by simp)).hasFDerivAt
  have he : fderiv ℝ (evaluate U) z (direction d) = fun i => del d (U i) z := by
    unfold evaluate
    rw [fderiv_pi (φ := U) (fun i => (hu i).differentiableAt (by simp))]
    rfl
  rw [del,hh.fderiv,ContinuousLinearMap.comp_apply,he]
  rw [← state_expand (fun i => del d (U i) z),map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

lemma Coeff.sd_eq (hf : Coeff r f) (hu : ∀ i, SmoothAt (U i) z)
    (hb : ‖evaluate U z‖ ≤ r) (k : Index) :
    sd k (f ∘ evaluate U) z = Wave.differentiate f k (evaluate (enrich U) z) := by
  rw [← del_space (smooth_composition hu hb hf),hf.del_eq hu hb (some k)]
  simp_rw [fun i => del_space (hu i) k]
  rfl

namespace Solves
variable (h : Solves L T p R U)
include h

lemma term_regular (i j : ι) (k : Index) :
    Regular T p R (L.freeze U k i j * sd k (U j)) :=
  (h.principal k i j).mul ((h.regular j).space k)

lemma act_regular (i : ι) : Regular T p R (act (L.freeze U) U i) :=
  fun z hz => smooth_sum (F := fun j y => ∑ k, (L.freeze U k i j * sd k (U j)) y)
    fun j => smooth_sum (F := fun k => L.freeze U k i j * sd k (U j))
      fun k => h.term_regular i j k z hz

lemma term_derivative (hz : z ∈ cyl T p R) (i j : ι) (k l : Index) :
    sd l (L.freeze U k i j * sd k (U j)) z =
      differentiate (L.A k i j) l (evaluate (enrich U) z) * sd k (U j) z +
        L.freeze U k i j z * sd k (sd l (U j)) z := by
  rw [sd_mul (h.principal k i j z hz) ((h.regular j).space k z hz),
    (h.regular j).sd_sd hz l k]
  have hd : sd l (L.freeze U k i j) z = differentiate (L.A k i j) l (evaluate (enrich U) z) :=
    (L.regularA k i j).sd_eq (fun i => h.regular i z hz) (h.ball _ hz) l
  rw [hd]

lemma act_derivative (hz : z ∈ cyl T p R) (i : ι) (l : Index) :
    sd l (act (L.freeze U) U i) z =
      (∑ j, ∑ k, differentiate (L.A k i j) l (evaluate (enrich U) z) * sd k (U j) z)
      + act (L.freeze U) (fun j => sd l (U j)) i z := by
  let G (j : ι) (k : Index) := L.freeze U k i j * sd k (U j)
  have hg (j k) : SmoothAt (G j k) z := h.term_regular i j k z hz
  apply (sd_sum (fun j y => ∑ k, G j k y) (fun j => smooth_sum (hg j)) l).trans
  simp_rw [fun j => sd_sum (G j) (hg j) l]
  simp only [G,h.term_derivative hz,Finset.sum_add_distrib]
  rfl

theorem tangent (hb : ∀ z ∈ cyl T p R, ‖evaluate (enrich U) z‖ ≤ r) :
    Solves L.tangent T p R (enrich U) := by
  refine ⟨regular_enrich h.regular,hb,?_⟩
  rintro z hz ⟨_|l,i⟩ <;> rw [act_enrich]
  · exact h.law _ hz i
  let D := act (L.freeze U) U i
  let F := L.B i ∘ evaluate U
  have he : td (U i) =ᶠ[𝓝 z] D+F := by
    filter_upwards [(cyl_open ..).mem_nhds hz] with y hy
    exact h.law y hy i
  have hF : SmoothAt F z := smooth_composition
    (fun j => h.regular j z hz) (h.ball _ hz) (L.regularB i)
  have hd : sd l F z = differentiate (L.B i) l (evaluate (enrich U) z) :=
    (L.regularB i).sd_eq (fun j => h.regular j z hz) (h.ball _ hz) l
  change td (sd l (U i)) z = _
  rw [(h.regular i).td_sd hz,sd_congr l he,sd_add (F:=D) (h.act_regular i z hz) hF,hd]
  unfold D
  rw [h.act_derivative hz,add_comm _ (act _ _ _ _),add_assoc]
  rfl

end Solves


end Wave
end Vacuum.Repair
