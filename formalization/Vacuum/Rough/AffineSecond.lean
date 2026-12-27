module

public import Vacuum.Rough.Optical
public import Vacuum.Optical.AffineTrace

/-!
# Failure of square integrability for the second affine derivative

On either regular side the argument uses only differentiability of
the physical shear. Differentiating c' = 2cS gives an affine
dependence of the marked curvature on c''. The regular terms are bounded
on compact bands including the moving cut because the first jets are
continuous throughout.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Matrix.Norms.Frobenius
namespace Vacuum.Optical
open Geometry

namespace Ray
variable {r : Ray} {s : ℝ}

def shape (r : Ray) := conformal ∘ r.G

theorem Regular.shape_derivative (h : r.Regular) (hs : 0 < s) :
    HasScreenDerivAt r.shape (sdiff r.shape s) s := by
  have he : r.shape =ᶠ[𝓝 s] r.C ∘ compact :=
    (lt_mem_nhds hs).mono fun _ ht => h.shape _ ht
  have hd := (parameter_change (h.first _ (compact_mem hs)) hs).congr he
  rw [hd.sdiff_eq]
  exact hd

theorem Regular.shape_rate (h : r.Regular) (hs : 0 < s) :
    sdiff r.shape s = (2 : ℝ) • (r.shape s * cutShear r.G s) := by
  have hm : IsUnit (conformal (r.G s)).det := by
    rw [h.shape s hs,h.unimodular _ (compact_mem hs)]
    exact isUnit_one
  rw [Ray.shape,Function.comp_apply,cutShear,shear,Matrix.mul_smul,smul_smul,
    Matrix.mul_nonsing_inv_cancel_left _ _ hm]
  norm_num

theorem Regular.shape_second_of_shear (h : r.Regular) (hv : r.ShearAt s) (hs : 0 < s) :
    HasScreenDerivAt (sdiff r.shape) (sdiff (sdiff r.shape) s) s := by
  have hm : HasScreenDerivAt (cutShear r.G) (sdiff (cutShear r.G) s) s := hv.shear
  have he : sdiff r.shape =ᶠ[𝓝 s] fun t => (2:ℝ) • (r.shape t * cutShear r.G t) :=
    (lt_mem_nhds hs).mono fun _ ht => h.shape_rate ht
  have hd := (((h.shape_derivative hs).mul hm).smul (hasDerivAt_const _ (2:ℝ))).congr he
  rw [hd.sdiff_eq]
  exact hd

theorem Regular.shape_second (h : r.Regular) (hv : r.VacuumAt s) (hs : 0 < s) :
    HasScreenDerivAt (sdiff r.shape) (sdiff (sdiff r.shape) s) s :=
  h.shape_second_of_shear hv.toShearAt hs

theorem Regular.shape_formula_of_shear (h : r.Regular) (hv : r.ShearAt s) (hs : 0 < s) :
    markedCurvature r.G s =
      (- (1/2:ℝ)) • ((r.shape s).adjugate * sdiff (sdiff r.shape) s)
       + (2:ℝ) • (cutShear r.G s * cutShear r.G s) - r.drift s := by
  have hn : (r.shape s).det = 1 := by
    rw [Ray.shape,Function.comp_apply,h.shape s hs,h.unimodular _ (compact_mem hs)]
  have hd := ((h.shape_derivative hs).inv_mul (h.shape_second_of_shear hv hs)
    (by rw [hn]; norm_num)).smul (hasDerivAt_const s (1/2:ℝ))
  have he : sdiff (cutShear r.G) s = _ := hd.sdiff_eq
  have hi : (r.shape s)⁻¹ = (r.shape s).adjugate := by
    rw [Matrix.inv_def,hn,Ring.inverse_one,one_smul]
  have hx : (r.shape s)⁻¹ * sdiff r.shape s = (2:ℝ) • cutShear r.G s := by
    rw [Ray.shape,Function.comp_apply,cutShear,shear,smul_smul]
    norm_num
  rw [markedCurvature,he,zero_smul,zero_add,mul_sub,← mul_assoc,hx,hi,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_sub,smul_smul,neg_sub,neg_smul]
  norm_num [drift]
  abel

theorem Regular.shape_formula (h : r.Regular) (hv : r.VacuumAt s) (hs : 0 < s) :
    markedCurvature r.G s =
      (- (1/2:ℝ)) • ((r.shape s).adjugate * sdiff (sdiff r.shape) s)
       + (2:ℝ) • (cutShear r.G s * cutShear r.G s) - r.drift s :=
  h.shape_formula_of_shear hv.toShearAt hs

end Ray

variable {D : Type*} [TopologicalSpace D] {q : D → Ray} {K : Set (ℝ × D)}

def secondAffine (q : D → Ray) (p : ℝ × D) := sdiff (sdiff (q p.2).shape) p.1

namespace Family

def factor (q : D → Ray) (p : ℝ × D) :=
  (- (1/2:ℝ)) • (extension q p).2.2.1.adjugate

def smoothPart (q : D → Ray) (p : ℝ × D) :=
  (2:ℝ) • (extendedShear q p * extendedShear q p) -
    (2 * ((extension q p).speed / (p.1*(extension q p).2.1.1))) • extendedShear q p

variable (h : Family q)
include h

theorem regular_bound (hp : ∀ p ∈ K, 0 < p.1) :
    Continuous (factor q) ∧ ContinuousOn (smoothPart q) K := by
  have hu := h.extend_cont
  have he := h.extended_cont
  have ha : ContinuousOn (fun p => 2*((extension q p).speed /
      (p.1*(extension q p).2.1.1))) K := by
    refine continuousOn_const.mul (((CutJet.speed_cont.comp hu).continuousOn).div
      ((continuous_fst.mul hu.snd.fst.fst).continuousOn) ?_)
    intro p hk
    exact mul_ne_zero (hp p hk).ne'
      (h.positive _ _ (compact_nonneg (le_max_left _ _))).ne'
  exact ⟨(continuous_const (y := -(1/2:ℝ))).smul (CutJet.adj_cont.comp hu),
    ((continuous_const (y := (2:ℝ))).smul (he.mul he)).continuousOn.sub (ha.smul he.continuousOn)⟩

theorem affine_eq_of_shear {p : ℝ × D} (hp : 0 < p.1) (hv : (q p.2).ShearAt p.1) :
    curvature q p = factor q p * secondAffine q p + smoothPart q p := by
  rcases p with ⟨s,ξ⟩
  change 0 < s at hp
  simp only [curvature,(h.regular ξ).shape_formula_of_shear hv hp,factor,secondAffine,smoothPart,
    h.extended_eq ξ hp,Ray.drift,Ray.shape,Function.comp_apply,
    (h.regular ξ).shape s hp,(h.regular ξ).factor s hp, ((h.regular ξ).area_deriv hp).deriv,
    extension,max_eq_right hp.le,Matrix.smul_mul,add_sub_assoc]
  rfl

theorem affine_eq {p : ℝ × D} (hp : 0 < p.1) (hv : (q p.2).VacuumAt p.1) :
    curvature q p = factor q p * secondAffine q p + smoothPart q p :=
  h.affine_eq_of_shear hp hv.toShearAt

variable [MeasurableSpace D] {μ : Measure D} [IsFiniteMeasure μ]

omit h [TopologicalSpace D] in
theorem off_graph {c : D → ℝ} (hc : Measurable c) :
    ∀ᵐ q ∂volume.prod μ, q.1 ≠ c q.2 := by
  have H : ∀ᵐ p ∂μ.prod volume, p.2 ≠ c p.1 := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun p : D × ℝ => p.2 ≠ c p.1)
      (measurableSet_eq_fun measurable_snd (hc.comp measurable_fst)).compl).mpr
    refine .of_forall fun x => ?_
    rw [ae_iff]
    simp
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae H

variable [T2Space D] [SecondCountableTopology D] [OpensMeasurableSpace D]

omit h in
private theorem majorant (L Y Z : Screen) :
    ‖L*Y+Z‖^2 ≤ 2*(‖Y‖^2 * ‖L‖^2 + ‖Z‖^2) := by
  have hb := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_add_le (L*Y) Z).trans (add_le_add_left (norm_mul_le _ _) _)) 2
  nlinarith only [hb,sq_nonneg (‖L‖*‖Y‖-‖Z‖)]

theorem second_not_square_of_shear {c : D → ℝ} (hc : Measurable c)
    (hv : ∀ ξ s, 0 < s → s ≠ c ξ → (q ξ).ShearAt s)
    (hk : IsCompact K) (hp : ∀ p ∈ K, 0 < p.1)
    (hbad : ¬ IntegrableOn (fun p => ‖curvature q p‖^2) K (volume.prod μ)) :
    ¬ IntegrableOn (fun p => ‖secondAffine q p‖^2) K (volume.prod μ) := by
  intro hi
  obtain ⟨ha,hb⟩ := h.regular_bound hp
  have hu := hi.mul_continuousOn (ha.norm.continuousOn.pow 2) hk
  have hw := (hb.norm.pow 2).integrableOn_compact (μ := volume.prod μ) hk
  have hm := h.curvature_meas
    (ν := (volume.prod μ).restrict K) ((ae_restrict_mem hk.measurableSet).mono hp)
  apply hbad
  refine ((hu.add hw).const_mul 2).mono' (hm.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem hk.measurableSet,ae_restrict_of_ae (off_graph hc)]
    with p hpk hn
  simp only [Pi.pow_apply,Real.norm_eq_abs,
    h.affine_eq_of_shear (hp p hpk) (hv _ _ (hp p hpk) hn),Pi.add_apply]
  rw [abs_of_nonneg (sq_nonneg _)]
  exact majorant _ _ _

theorem second_not_square {c : D → ℝ} (hc : Measurable c)
    (hv : ∀ ξ s, 0 < s → s ≠ c ξ → (q ξ).VacuumAt s)
    (hk : IsCompact K) (hp : ∀ p ∈ K, 0 < p.1)
    (hbad : ¬ IntegrableOn (fun p => ‖curvature q p‖^2) K (volume.prod μ)) :
    ¬ IntegrableOn (fun p => ‖secondAffine q p‖^2) K (volume.prod μ) :=
  h.second_not_square_of_shear hc (fun ξ _ hs hn => (hv ξ _ hs hn).toShearAt) hk hp hbad

end Family
end Vacuum.Optical
