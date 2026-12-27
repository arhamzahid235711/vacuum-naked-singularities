module

public import Vacuum.Repair.MollifierError

/-!
# One common mollification radius for the entire symmetric data set
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

variable {m : ℕ} {a b d α t ε : ℝ} {f : Scalar} {D : Data}

theorem approximation_eventually (hf : ContDiff ℝ (m+1:ℕ) f) (hc : HasCompactSupport f)
    (ha : 0 < a) (hb : 0 ≤ b) (hα : 0 < α) (hα' : α < 1) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Weighted m α b a ε (mollify t f-f) := by
  obtain ⟨R,hR,he⟩ := compact_radius hc
  have hp : 0 < 1-α := by linarith
  have hh : Tendsto (fun t : ℝ => rateCost m f (a+R+1) b * t^(1-α)) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using
      (Real.continuousAt_rpow_const 0 (1-α) (Or.inr hp.le)).tendsto.const_mul
        (rateCost m f (a+R+1) b)
  filter_upwards [eventually_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1)),(hh.mono_left nhdsWithin_le_nhds).eventually_lt_const hε]
    with t ht ht' hs
  exact (error_weighted hf hc he hR ha hb hα hα' ht (le_of_lt ht')).mono ha hs.le

namespace Data

def polish (t : ℝ) (D : Data) : Data where
  g x i j := eucl i j + mollify t ((D-flat).met i j) x
  K x i j := mollify t ((D-flat).curv i j) x

theorem polish_smooth (ht : 0 < t) (h : Regular (m+1) (D-flat)) : (polish t D).Smooth :=
  ⟨fun i j => contDiff_const.add (mollify_smooth ht (h.g i j).continuous),
    fun i j => mollify_smooth ht (h.K i j).continuous⟩

lemma polish_g (D : Data) (t : ℝ) (i j : Index) :
    (polish t D-flat).met i j = mollify t ((D-flat).met i j) := by
  funext x
  exact add_sub_cancel_left (eucl i j) (mollify t ((D-flat).met i j) x)

lemma polish_K (D : Data) (t : ℝ) (i j : Index) :
    (polish t D-flat).curv i j = mollify t ((D-flat).curv i j) := by
  rw [curv_sub,curv_flat,sub_zero]
  rfl

lemma polish_compact (ht : 0 < t) (h : (D-flat).Compact) : (polish t D-flat).Compact := by
  constructor <;> intro i j
  · rw [polish_g]
    exact mollify_compact ht (h.1 i j)
  rw [polish_K]
  exact mollify_compact ht (h.2 i j)

lemma polish_symmetry (h : ∀ x, D.SymmAt x) (t : ℝ) (x : Space) : (polish t D).SymmAt x := by
  constructor <;> intro i j
  · have he : (D-flat).met i j = (D-flat).met j i := by
      funext y
      exact congrArg₂ (· - ·) ((h y).1 i j) (eucl_symm i j)
    simp only [polish,he,eucl_symm i j]
  have he : (D-flat).curv i j = (D-flat).curv j i := by
    funext y
    rw [curv_sub,curv_flat,sub_zero,curv_sub,curv_flat,sub_zero]
    exact (h y).2 i j
  simp only [polish,he]

theorem polish_bounds (ha : 0 < a) (hd : 0 ≤ d) (hα : 0 < α) (hα' : α < 1) (hε : 0 < ε)
    (h : Regular (m+1) (D-flat)) (hc : (D-flat).Compact) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Bound m α d a ε (polish t D-D) := by
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j,
      Weighted (m+2) α d a ε (mollify t ((D-flat).met i j)-(D-flat).met i j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      approximation_eventually (h.g i j) (hc.1 i j) ha hd hα hα' hε
  have hk : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j,
      Weighted (m+1) α (d+1) a ε (mollify t ((D-flat).curv i j)-(D-flat).curv i j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      approximation_eventually (h.K i j) (hc.2 i j) ha (by positivity) hα hα' hε
  filter_upwards [hh,hk] with t hg hK
  have he : polish t D - D = (polish t D-flat)-(D-flat) := by
    apply Data.ext <;> intro i j <;> simp only [met_sub,curv_sub,sub_sub_sub_cancel_right]
  rw [he]
  constructor <;> intro i j
  · rw [met_sub,polish_g]
    exact hg i j
  rw [curv_sub,polish_K]
  exact hK i j

end Data
end Vacuum.Repair
