module

public import Vacuum.Optical.Shear
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.Abel

/-!
# Strong convergence with moving matrix coefficients

Only differences of the singular second derivatives have to be small.
One approximating member with a bounded second derivative suffices to
obtain an integral bound for the limiting derivative.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace Vacuum.Optical
open Geometry

theorem measurable_sdiff (f : ℝ → Screen) : StronglyMeasurable (sdiff f) := by
  have h : Measurable (fun u i j => deriv (fun t => f t i j) u) :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_deriv _
  have c : Continuous (Matrix.of : (Fin 2 → Fin 2 → ℝ) → Screen) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  exact c.comp_stronglyMeasurable h.stronglyMeasurable

theorem unit_const (A : ℝ) :
    IntegrableOn (fun _ : ℝ => A) (Ioo 0 1) :=
  integrableOn_const (by rw [Real.volume_Ioo]; finiteness)

theorem unit_const_eq (A : ℝ) : (∫ _ : ℝ in Ioo 0 1, A) = A := by
  rw [setIntegral_const,Real.volume_real_Ioo]; norm_num

theorem limit_integral {f g : ℝ → Screen} {H : ℝ}
    (hg : StronglyMeasurable g)
    (hf : ∀ u ∈ Ioo (0:ℝ) 1, ‖f u‖ ≤ H)
    (hi : IntegrableOn (fun u => ‖f u - g u‖) (Ioo 0 1))
    (hb : (∫ u in Ioo 0 1, ‖f u - g u‖) ≤ 1) :
    IntegrableOn (fun u => ‖g u‖) (Ioo 0 1) ∧ (∫ u in Ioo 0 1, ‖g u‖) ≤ H + 1 := by
  let d := fun u => H + ‖f u - g u‖
  have hd : IntegrableOn d (Ioo (0:ℝ) 1) := (unit_const H).add hi
  have hm : (fun u => ‖g u‖) ≤ᵐ[volume.restrict (Ioo 0 1)] d := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have h := norm_sub_le (f u) (f u - g u)
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add_left (hf u hu) _)
  have hl := hd.mono' hg.aestronglyMeasurable hm
  refine ⟨hl.norm, (integral_mono_ae hl.norm hd hm).trans ?_⟩
  dsimp only [d]
  rw [integral_add (unit_const H) hi,unit_const_eq]
  linarith


theorem matrix_error {A B U V P Q : Screen} {H δ : ℝ}
    (ha : ‖A‖ ≤ H) (hb : ‖A-B‖ ≤ δ) (hp : ‖P-Q‖ ≤ δ) :
    ‖(A * U + P) - (B * V + Q)‖ ≤ H*‖U-V‖ + δ*‖V‖ + δ := by
  rw [show (A * U + P) - (B * V + Q) = A * (U-V) + (A-B) * V + (P-Q) by
    rw [mul_sub,sub_mul]; abel]
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hp
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

theorem integral_error {u v : ℝ → Screen} {e : ℝ → ℝ} {H K δ : ℝ}
    (hH : 0 ≤ H) (hd : 0 ≤ δ)
    (hi : IntegrableOn (fun t => ‖u t - v t‖) (Ioo 0 1))
    (hb : (∫ t in Ioo 0 1, ‖u t - v t‖) ≤ δ)
    (hj : IntegrableOn (fun t => ‖v t‖) (Ioo 0 1))
    (hc : (∫ t in Ioo 0 1, ‖v t‖) ≤ K)
    (hm : AEStronglyMeasurable e (volume.restrict (Ioo (0:ℝ) 1)))
    (bound : ∀ t ∈ Ioo (0:ℝ) 1,
      0 ≤ e t ∧ e t ≤ H*‖u t - v t‖ + δ*‖v t‖ + δ) :
    IntegrableOn e (Ioo 0 1) ∧ (∫ t in Ioo 0 1, e t) ≤ (H+K+1)*δ := by
  let d := fun t => H*‖u t - v t‖ + δ*‖v t‖ + δ
  have hs : IntegrableOn d (Ioo 0 1) :=
    ((hi.const_mul H).add (hj.const_mul δ)).add (unit_const δ)
  have hf := hs.mono' hm (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (bound t ht).1]
    exact (bound t ht).2)
  refine ⟨hf,(integral_mono_ae hf hs ?_).trans ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using (bound t ht).2
  · dsimp only [d]
    have hi' : IntegrableOn (fun t => H*‖u t - v t‖ + δ*‖v t‖) (Ioo 0 1) :=
      (hi.const_mul H).add (hj.const_mul δ)
    rw [integral_add hi' (unit_const δ),
      unit_const_eq,integral_add (hi.const_mul H) (hj.const_mul δ),
      integral_const_mul,integral_const_mul]
    nlinarith [mul_le_mul_of_nonneg_left hb hH,mul_le_mul_of_nonneg_left hc hd]

namespace Ray
variable {q r : Ray} {H K δ : ℝ}

def second (q : Ray) := sdiff (sdiff q.C)
def tidalError (q r : Ray) (s : ℝ) :=
  s * ‖markedCurvature q.G s - markedCurvature r.G s‖

theorem density_meas (h : q.Regular) (c : ContinuousOn q.jet (Ioo 0 1)) :
    AEStronglyMeasurable q.density (volume.restrict (Ioo 0 1)) := by
  let : TopologicalSpace.PseudoMetrizableSpace Screen :=
    (inferInstance : TopologicalSpace.PseudoMetrizableSpace (Fin 2 → Fin 2 → ℝ))
  have hm := (CutJet.multiplier_cont.comp_continuousOn c).aestronglyMeasurable
    measurableSet_Ioo (μ := volume)
  have hr : ContinuousOn (CutJet.regularTerm ∘ q.jet) (Ioo 0 1) :=
    fun t ht => (CutJet.regular_cont (p := q.jet t) (h.positive _ ht)).comp_continuousWithinAt
      (c t ht)
  have he := (hm.mul (measurable_sdiff (sdiff q.C)).aestronglyMeasurable).add
    (hr.aestronglyMeasurable measurableSet_Ioo)
  apply he.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (h.density_jet ht).symm

theorem tidal_pull (hq : q.Regular) (hr : r.Regular) :
    (fun u => jac u * tidalError q r (affine u)) =ᵐ[volume.restrict (Ioo 0 1)]
      (fun u => ‖q.density u - r.density u‖) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,hq.curvature_eq,hr.curvature_eq]
    with u hu hq' hr'
  have hj : 0 ≤ jac u := by unfold jac; positivity
  rw [← hq',← hr',← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hj (affine_pos hu).le),tidalError,mul_assoc]


/-- Quantitative strong L¹ estimate on a single marked generator. -/
theorem tidal_bound (hq : q.Regular) (hr : r.Regular)
    (cq : ContinuousOn q.jet (Ioo 0 1)) (cr : ContinuousOn r.jet (Ioo 0 1))
    (hH : 0 ≤ H) (hd : 0 ≤ δ)
    (hL : ∀ u ∈ Ioo (0:ℝ) 1, ‖(q.jet u).multiplier‖ ≤ H)
    (hM : ∀ u ∈ Ioo (0:ℝ) 1, ‖(q.jet u).multiplier - (r.jet u).multiplier‖ ≤ δ)
    (hB : ∀ u ∈ Ioo (0:ℝ) 1, ‖(q.jet u).regularTerm - (r.jet u).regularTerm‖ ≤ δ)
    (hi : IntegrableOn (fun u => ‖q.second u - r.second u‖) (Ioo 0 1))
    (hb : (∫ u in Ioo 0 1, ‖q.second u - r.second u‖) ≤ δ)
    (hj : IntegrableOn (fun u => ‖r.second u‖) (Ioo 0 1))
    (hc : (∫ u in Ioo 0 1, ‖r.second u‖) ≤ K) :
    IntegrableOn (tidalError q r) (Ioi 0) ∧
      (∫ s in Ioi 0, tidalError q r s) ≤ (H+K+1)*δ := by
  have hm := ((density_meas hq cq).sub (density_meas hr cr)).norm
  have hs := integral_error hH hd hi hb hj hc hm (by
    intro u hu
    refine ⟨norm_nonneg _,?_⟩
    simp only [Pi.sub_apply,hq.density_jet hu,hr.density_jet hu]
    exact matrix_error (hL u hu) (hM u hu) (hB u hu))
  have hx := pull (tidal_pull hq hr) hs.1
  exact ⟨hx.1,hx.2.le.trans hs.2⟩

end Ray
end Vacuum.Optical
