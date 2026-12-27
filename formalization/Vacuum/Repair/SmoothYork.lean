module

public import Vacuum.Repair.SmoothData

/-!
# Smoothness and commutation for all Cartesian words of the correction
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

lemma jet_smul_smooth {f : Scalar} (hf : ContDiff ℝ ∞ f) (c : ℝ) (w : Word) :
    jet w (c • f) = c • jet w f :=
  jet_smul (contDiff_infty.mp hf w.length) c w le_rfl

lemma jet_sub_smooth {f g : Scalar} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (w : Word) : jet w (f-g) = jet w f - jet w g :=
  jet_sub (contDiff_infty.mp hf w.length) (contDiff_infty.mp hg _) w le_rfl

lemma jet_sum_smooth {ι : Type*} (s : Finset ι) (f : ι → Scalar)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (w : Word) :
    jet w (fun x => ∑ i ∈ s, f i x) = fun x => ∑ i ∈ s, jet w (f i) x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [jet_cons, ih]
    exact diff_sum s (fun j => jet w (f j))
      (fun j hj => (jet_smooth (hf j hj) w).differentiable (by simp)) i

lemma Data.Smooth.prolong_add {D E : Data} (h : D.Smooth) (k : E.Smooth) (w : Word) :
    Data.prolong w (D+E) = Data.prolong w D + Data.prolong w E := by
  apply Data.ext <;> intro i j
  · exact jet_add_smooth (h.g i j) (k.g i j) w
  exact jet_add_smooth (h.K i j) (k.K i j) w

namespace Potential

variable {U V : Potential}

lemma smooth_zero : Smooth 0 := ⟨contDiff_const, fun _ => contDiff_const⟩

lemma Smooth.add (h : Smooth U) (k : Smooth V) : Smooth (U+V) :=
  ⟨h.1.add k.1,fun i => (h.2 i).add (k.2 i)⟩

lemma Smooth.neg (h : Smooth U) : Smooth (-U) :=
  ⟨h.1.neg,fun i => (h.2 i).neg⟩

lemma Smooth.product {f : Scalar} (h : Smooth U) (hf : ContDiff ℝ ∞ f) :
    Smooth (product f U) :=
  ⟨hf.mul h.1,fun i => hf.mul (h.2 i)⟩

lemma Smooth.str (h : Smooth U) (i j : Index) : ContDiff ℝ ∞ (strain U i j) :=
  (diff_smooth (h.2 j) i).add (diff_smooth (h.2 i) j)

lemma Smooth.div (h : Smooth U) : ContDiff ℝ ∞ (divergence U) :=
  ContDiff.sum fun i _ => diff_smooth (h.2 i) i

lemma Smooth.correction (h : Smooth U) : (york U).Smooth := by
  constructor
  · intro i j
    rw [york_met]
    exact contDiff_const.smul h.1
  intro i j
  rw [york_curv]
  exact (h.str i j).sub (contDiff_const.smul h.div)

lemma Smooth.prolong_div (h : Smooth U) (w : Word) :
    jet w (divergence U) = divergence (prolong w U) := by
  unfold Potential.divergence
  rw [jet_sum_smooth Finset.univ (fun j => diff j (vector U j))
    (fun j _ => diff_smooth (h.2 j) j)]
  simp only [jet_comm_diff_smooth (h.2 _)]
  rfl

lemma Smooth.prolong_str (h : Smooth U) (i j : Index) (w : Word) :
    jet w (strain U i j) = strain (prolong w U) i j := by
  rw [strain, jet_add_smooth (diff_smooth (h.2 j) i) (diff_smooth (h.2 i) j),
    jet_comm_diff_smooth (h.2 j), jet_comm_diff_smooth (h.2 i)]
  rfl

theorem Smooth.prolong_york (h : Smooth U) (w : Word) :
    Data.prolong w (york U) = york (prolong w U) := by
  apply Data.ext <;> intro i j
  · change jet w ((york U).met i j) = _
    rw [york_met, jet_smul_smooth h.1]
    rfl
  change jet w ((york U).curv i j) = _
  rw [york_curv, jet_sub_smooth (g := (2⁻¹ * eucl i j) • divergence U) (h.str i j) (contDiff_const.smul h.div),
    jet_smul_smooth h.div, h.prolong_div, h.prolong_str]
  rfl

end Potential
end Vacuum.Repair
