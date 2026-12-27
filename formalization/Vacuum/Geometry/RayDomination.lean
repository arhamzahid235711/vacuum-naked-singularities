module

public import Vacuum.Geometry.RayFubini
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
Reduce pointwise ray estimates to the exact mixed majorant norm.
The extent of a ray may vary with v and angle. No regularity of
the endpoint function or common angular starting cut is needed.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory Filter Set

def Reached (S : Set Vec) (c : ℝ) :=
  ∀ x ∈ S, x 0 ≠ 0 → ∃ r : SignedRay, ∃ R ∈ Icc c 2, ∃ t ∈ Ioc 0 R,
    r.point t = x ∧ MapsTo r.point (Icc 0 R) S

variable {G F : Vec → ℝ} {r : SignedRay} {S : Set Vec} {c R : ℝ}

theorem SignedRay.label (r : SignedRay) (t : ℝ) :
    (separate (r.point t)).2 = (r.v,r.θ) :=
  label_exact _ _ _

theorem SignedRay.reflect (r : SignedRay) :
    MeasurePreserving (fun t => r.side*t) volume volume := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp r.unit with h|h
  · simp only [h,one_mul]
    exact MeasurePreserving.id _
  · simp only [h,neg_mul,one_mul]
    exact Measure.measurePreserving_neg (volume : Measure ℝ)

theorem SignedRay.side_equiv (r : SignedRay) : MeasurableEmbedding (fun t => r.side*t) := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp r.unit with h|h
  · simp only [h,one_mul]
    exact (MeasurableEquiv.refl ℝ).measurableEmbedding
  · simp only [h,neg_mul,one_mul]
    exact (MeasurableEquiv.neg ℝ).measurableEmbedding

theorem SignedRay.fiber_le (R : ℝ) (hn : 0 ≤ G) (hi : Integrable (fiber G (r.v,r.θ))) :
    (∫ t in Icc 0 R, G (r.point t)) ≤ fiberTotal G (r.v,r.θ) := by
  have he : G ∘ r.point = fiber G (r.v,r.θ) ∘ (fun t => r.side*t) := by
    funext t
    rw [Function.comp_apply,Function.comp_apply,fiber,separate_symm]
    rfl
  have ht : Integrable (G ∘ r.point) volume := he.symm ▸
    (r.reflect.integrable_comp_emb r.side_equiv).mpr hi
  have hu : (∫ t, G (r.point t)) = fiberTotal G (r.v,r.θ) := by
    change (∫ t, (G ∘ r.point) t) = _
    rw [he]
    exact r.reflect.integral_comp r.side_equiv _
  exact (integral_mono_measure (f:=G ∘ r.point) (Measure.restrict_le_self (s:=Icc 0 R))
    (Eventually.of_forall fun _ => hn _) ht).trans_eq hu

theorem Reached.dominate (h : Reached S c) (hs : MeasurableSet S)
    (hm : Measurable (S.indicator G)) (hn : ∀ x ∈ S, 0 ≤ G x)
    (hi : IntegrableOn G S)
    (hh : ∀ r : SignedRay, ∀ R ∈ Icc c 2, ∀ t ∈ Ioc 0 R,
      MapsTo r.point (Icc 0 R) S → F (r.point t) ≤ ∫ s in Icc 0 R, G (r.point s)) :
    MixedHigh (across (S.indicator G)) (∫ x in S, G x) ∧
      ∀ᵐ x ∂volume.restrict S, F x ≤ across (S.indicator G) x := by
  have hp : 0 ≤ S.indicator G := fun x => indicator_nonneg hn x
  have ht := hi.integrable_indicator hs
  refine ⟨by rw [← integral_indicator hs]; exact across_mixed hm hp ht,?_⟩
  have hzero : ∀ᵐ x : Vec, x 0 ≠ 0 := by
    rw [volume_pi]
    exact Measure.ae_eval_ne _ _ _
  filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae hzero,
    ae_restrict_of_ae (fiber_integrable ht)] with x hx hu hv
  obtain ⟨r,R,hR,t,ht',rfl,hmap⟩ := h x hx hu
  rw [SignedRay.label] at hv
  rw [across,SignedRay.label]
  apply (hh r R hR t ht' hmap).trans
  refine le_trans (le_of_eq ?_) (SignedRay.fiber_le R hp hv)
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs'
  exact (indicator_of_mem (hmap hs') G).symm

end Vacuum.Geometry.Spin.Spherical.Calc
