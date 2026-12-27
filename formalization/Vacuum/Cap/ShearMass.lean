module

public import Vacuum.Geometry.RoundPhysical
public import Vacuum.Cap.Annular

/-! The spin-two Casimir recovers the value of the difference of shears on
the same two physical charts as the differentiated Codazzi estimate. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc Round MeasureTheory Set
open scoped Topology

theorem shear_mass {f : Round.Section} (hf : ∀ z, ContDiffAt ℝ 2 f z) :
    4 * Round.patch f ≤ patchRotation 2 f := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  have hi (i : Fin 3) (_ : i ∈ Finset.univ) :
      Integrable (fun z => ‖Round.lie (basis i) 2 f z‖^2) (volume.restrict disk) := by
    have hg : Continuous (Round.lie (basis i) 2 f) :=
      continuous_iff_continuousAt.mpr fun z => (lie_regular _ _ (n:=1)
        (show ContDiffAt ℝ (1+1) f z by norm_num; exact hf z)).continuousAt
    exact (hg.norm.pow 2).integrableOn_Icc
  unfold Round.patch patchRotation
  simp only [Round.patch]
  rw [← integral_const_mul,← integral_finsetSum Finset.univ hi]
  refine integral_mono (((hc.norm.pow 2).integrableOn_Icc).const_mul 4)
    (integrable_finsetSum _ hi) (fun z => ?_)
  simp only [← normSq_eq_norm_sq,casimir]
  have hg : 0 ≤ Round.gradient 2 f z := add_nonneg (normSq_nonneg _) (normSq_nonneg _)
  linarith only [mul_nonneg (sq_nonneg (weight z)) hg]

theorem mass_slice {f : Scalar} {u v : ℝ} (hf : sliceReg 2 f u v) :
    4 * Round.slice u v (sumSq 0 f) ≤ patchRotation 2 (cut [] f u v) := by
  have hr (z : Point) : ContDiffAt ℝ 2 (cut [] f u v) z :=
    (hf z).comp z (place_regular u v z _)
  rw [slice_sumSq (hf.weaken (by decide))]
  simpa only [bundle,Finset.sum_singleton] using shear_mass hr

theorem shear_parts {f : Scalar} {u v : ℝ} (hf : sliceReg 1 f u v) :
    Round.slice u v (shearAndAngle 0 f) =
      Round.slice u v (angularSum 0 f) + Round.slice u v (sumSq 0 f) := by
  exact integral_add ((sliceReg.angular (n:=0) hf).integrableOn_Icc)
    ((hf.weaken (k:=0) (by decide)).sum.integrableOn_Icc)

theorem incoming_both {K : Set Vec} (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A B u v, onTile K u v → Pair A B 0 u v →
      Round.slice u v (shearAndAngle 0 A.shear) ≤ C * bill true 0 A B u v := by
  obtain ⟨C,hC,hb⟩ := conormal_comparison true 0 hc hk
  obtain ⟨R,hR,hr⟩ := rotation_comparison true 0 hc hk [] [] (by simp [temporal]) (by simp)
  refine ⟨C+R/4,by positivity,fun A B u v ht h => ?_⟩
  have he := h.first.target_reg true
  have hm := hr _ _ _ (bill true 0 A B u v) ht he ⟨A,B,h,rfl,rfl⟩
  rw [shear_parts (h.first.shape.weaken (by decide))]
  have hb' : Round.slice u v (angularSum 0 A.shear) ≤ C*bill true 0 A B u v := hb _ _ _ _ ht h
  have hg : 4*Round.slice u v (sumSq 0 A.shear) ≤ R*bill true 0 A B u v :=
    (mass_slice h.first.shape).trans hm
  linarith only [hg,hb']

end Vacuum.Cap.Comparison
