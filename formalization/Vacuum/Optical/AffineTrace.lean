module

public import Vacuum.Optical.Crossing

/-!
# The weak Sachs equation on the actual affine ray

We first prove global integrability of the weighted physical curvature,
then absolute continuity on every compact positive interval, including
intervals straddling the exceptional cut. The classical input on either
side may be supplied either by a regular cut profile or by
the geometric congruence equation.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius
namespace Vacuum.Optical.Ray
open Geometry

variable {q : Ray} {a b c s : ℝ}

theorem VacuumAt.shear (h : q.VacuumAt s) (i j : Fin 2) :
    HasDerivAt (fun t => cutShear q.G t i j) (sdiff (cutShear q.G) s i j) s := by
  obtain ⟨M,σ,k,A,r,_,hr,hc,he⟩ := h
  let G := M.cut σ A ∘ r
  have eq : cutShear q.G =ᶠ[𝓝 s] cutShear G := by
    filter_upwards [he.eventuallyEq_nhds] with t ht
    have hd : sdiff (conformal ∘ q.G) t = sdiff (conformal ∘ G) t := by
      ext m n
      exact ((ht.fun_comp conformal).fun_comp (fun N : Screen => N m n)).deriv_eq
    rw [cutShear,cutShear,hd,ht.self_of_nhds]
  have H := (Lorentz.sachs_of_congruence hr hc).shear_deriv.congr eq
  rw [H.sdiff_eq]
  exact H i j

structure ShearAt (q : Ray) (s : ℝ) : Prop where
  shear : HasScreenDerivAt (cutShear q.G) (sdiff (cutShear q.G) s) s

theorem VacuumAt.toShearAt (h : q.VacuumAt s) : q.ShearAt s := ⟨h.shear⟩

theorem Regular.shear_at (h : q.Regular) (hs : 0 < s)
    (d2 : HasScreenDerivAt (sdiff q.C) (sdiff (sdiff q.C) (compact s)) (compact s)) :
    q.ShearAt s := by
  have hd := h.shear_deriv hs d2
  constructor
  rw [hd.sdiff_eq]
  exact hd

theorem Regular.density_L1 (h : q.Regular) (cj : ContinuousOn q.jet (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < q.F u)
    (hi : IntegrableOn (fun u => ‖q.second u‖) (Ioo 0 1)) :
    IntegrableOn (fun u => ‖q.density u‖) (Ioo 0 1) := by
  have hl := CutJet.multiplier_cont.comp_continuousOn cj
  obtain ⟨H,hh⟩ := isCompact_Icc.exists_bound_of_continuousOn hl
  have hb : ContinuousOn (CutJet.regularTerm ∘ q.jet) (Icc 0 1) :=
    fun u hu => (CutJet.regular_cont (p := q.jet u) (hp u hu)).comp_continuousWithinAt (cj u hu)
  have ht := (hi.const_mul H).add (hb.norm.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  apply ht.mono' (density_meas h (cj.mono Ioo_subset_Icc_self)).norm
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht'
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),h.density_jet ht']
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans
       (mul_le_mul_of_nonneg_right (hh t (Ioo_subset_Icc_self ht')) (norm_nonneg _))) le_rfl)

theorem Regular.weighted (h : q.Regular) (cj : ContinuousOn q.jet (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < q.F u)
    (hi : IntegrableOn (fun u => ‖q.second u‖) (Ioo 0 1)) :
    IntegrableOn (fun s => s * ‖markedCurvature q.G s‖) (Ioi 0) := by
  refine (pull (g := fun u => ‖q.density u‖) ?_ (h.density_L1 cj hp hi)).1
  filter_upwards [ae_restrict_mem measurableSet_Ioo,h.curvature_eq] with u hu he
  have hj : 0 ≤ jac u := by unfold jac; positivity
  rw [← he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hj (affine_pos hu).le),mul_assoc]


def drift (q : Ray) (s : ℝ) :=
  (2*(deriv (area ∘ q.G) s / area (q.G s))) • cutShear q.G s

theorem Regular.first_fields (h : q.Regular) (cj : ContinuousOn q.jet (Icc 0 1)) :
    ContinuousOn (cutShear q.G) (Ioi 0) ∧ ContinuousOn q.drift (Ioi 0) := by
  have hc : ContinuousOn compact (Ioi 0) :=
    fun _ hs => (compact_deriv hs).continuousAt.continuousWithinAt
  have hJ := cj.comp hc (fun _ hs => Ioo_subset_Icc_self (compact_mem hs))
  have hS : ContinuousOn (cutShear q.G) (Ioi 0) := by
    apply (((continuousOn_const.sub hc).pow 2).smul
      (CutJet.shear_cont.comp_continuousOn hJ)).congr
    intro s hs
    rw [h.shear_eq hs,h.shear_jet (compact_mem hs)]
    rfl
  have hv : ContinuousOn (deriv (area ∘ q.G)) (Ioi 0) :=
    (CutJet.speed_cont.comp_continuousOn hJ).congr fun _ hs => (h.area_deriv hs).deriv
  have ha : ContinuousOn (fun s => area (q.G s)) (Ioi 0) :=
    fun _ hs => (h.area_deriv hs).continuousAt.continuousWithinAt
  have hn (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) : area (q.G s) ≠ 0 := by
    rw [h.factor s hs]
    exact (mul_pos hs (h.positive _ (compact_mem hs))).ne'
  exact ⟨hS,(continuousOn_const.mul (hv.div ha hn)).smul hS⟩

theorem entry_bound (a : Screen) (i j : Fin 2) : ‖a i j‖ ≤ ‖a‖ :=
  Matrix.norm_apply_le_frobenius_norm a i j

theorem Regular.local_derivative (h : q.Regular) (cj : ContinuousOn q.jet (Icc 0 1))
    (hw : IntegrableOn (fun s => s * ‖markedCurvature q.G s‖) (Ioi 0))
    (ha : 0 < a) (b : ℝ) (i j : Fin 2) :
    IntegrableOn (fun s => sdiff (cutShear q.G) s i j) (Icc a b) := by
  have sub : Icc a b ⊆ Ioi 0 := fun s hs => lt_of_lt_of_le ha hs.1
  have hT := (hw.mono_set sub).mul_continuousOn
    (continuousOn_id.inv₀ (fun t hs => (show 0 < t from sub hs).ne')) isCompact_Icc
  have hd := ((h.first_fields cj).2.mono sub).norm.integrableOn_Icc (μ := volume)
  apply (hT.add hd).mono' (measurable_deriv (fun s => cutShear q.G s i j)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  change ‖sdiff (cutShear q.G) s i j‖ ≤
    s*‖markedCurvature q.G s‖*s⁻¹ + ‖q.drift s‖
  rw [mul_comm s, mul_inv_cancel_right₀ (show 0 < s from sub hs).ne']
  apply (entry_bound _ _ _).trans
  have eq : sdiff (cutShear q.G) s = -(markedCurvature q.G s + q.drift s) := by
    unfold markedCurvature drift
    abel
  rw [eq,norm_neg]
  exact norm_add_le _ _


/-- The full weak Sachs identity and the vanishing of a putative surface
coefficient in each component, even for tests with nonzero value at c. -/
theorem Regular.no_impulse_of_shear (h : q.Regular) (cj : ContinuousOn q.jet (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < q.F u)
    (hi : IntegrableOn (fun u => ‖q.second u‖) (Ioo 0 1))
    (hv : ∀ s, 0 < s → s ≠ c → q.ShearAt s)
    (ha : 0 < a) (hc : c ∈ Ioo a b) (i j : Fin 2) :
    Junction.NoImpulse a b c (fun s => cutShear q.G s i j)
      (fun s => -(markedCurvature q.G s i j + q.drift s i j)) := by
  have he : (fun s => -(markedCurvature q.G s i j + q.drift s i j)) =
      (fun s => sdiff (cutShear q.G) s i j) := by
    funext s
    simp [markedCurvature,drift]
  have hs := (h.first_fields cj).1.mono (show Icc a b ⊆ Ioi 0 from
    fun _ ht => lt_of_lt_of_le ha ht.1)
  rw [he]
  exact Optical.no_impulse (d := c) hc
    (((continuous_id (X := Screen)).matrix_elem i j).comp_continuousOn hs)
    (fun s ht hn => (hv s (ha.trans ht.1) hn).shear i j)
    (h.local_derivative cj (h.weighted cj hp hi) ha b i j)

theorem Regular.no_impulse (h : q.Regular) (cj : ContinuousOn q.jet (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < q.F u)
    (hi : IntegrableOn (fun u => ‖q.second u‖) (Ioo 0 1))
    (hv : ∀ s, 0 < s → s ≠ c → q.VacuumAt s)
    (ha : 0 < a) (hc : c ∈ Ioo a b) (i j : Fin 2) :
    Junction.NoImpulse a b c (fun s => cutShear q.G s i j)
      (fun s => -(markedCurvature q.G s i j + q.drift s i j)) :=
  h.no_impulse_of_shear cj hp hi (fun _ hs hn => (hv _ hs hn).toShearAt) ha hc i j

end Vacuum.Optical.Ray

namespace Vacuum.Optical
open Geometry

theorem Tube.affine_trace_of_shear {ι D : Type*} [TopologicalSpace D] [CompactSpace D]
    {l : Filter ι} [NeBot l] {q : D → Ray} {Q : ι → D → Ray} {σ : ℝ}
    (t : Tube l Q q σ) (h : Family q)
    (hs : ∀ᶠ i in l, ContinuousOn (seconds (Q i)) (cyl D))
    {d : D → ℝ} (hv : ∀ ξ s, 0 < s → s ≠ d ξ → (q ξ).ShearAt s) (ξ : D) :
    IntegrableOn (fun s => s*‖markedCurvature (q ξ).G s‖) (Ioi 0) ∧
    ∀ (a b : ℝ), 0 < a → d ξ ∈ Ioo a b → ∀ i j,
      Junction.NoImpulse a b (d ξ) (fun s => cutShear (q ξ).G s i j)
        (fun s => -(markedCurvature (q ξ).G s i j + (q ξ).drift s i j)) := by
  obtain ⟨_,_,hh⟩ := t.integral hs
  have hi := (hh ξ).1
  exact ⟨(h.regular ξ).weighted (h.cont ξ) (h.positive ξ) hi,
    fun _ _ ha hd => (h.regular ξ).no_impulse_of_shear (h.cont ξ) (h.positive ξ) hi (hv ξ) ha hd⟩

theorem Tube.affine_trace {ι D : Type*} [TopologicalSpace D] [CompactSpace D]
    {l : Filter ι} [NeBot l] {q : D → Ray} {Q : ι → D → Ray} {σ : ℝ}
    (t : Tube l Q q σ) (h : Family q)
    (hs : ∀ᶠ i in l, ContinuousOn (seconds (Q i)) (cyl D))
    {d : D → ℝ} (hv : ∀ ξ s, 0 < s → s ≠ d ξ → (q ξ).VacuumAt s) (ξ : D) :
    IntegrableOn (fun s => s*‖markedCurvature (q ξ).G s‖) (Ioi 0) ∧
    ∀ (a b : ℝ), 0 < a → d ξ ∈ Ioo a b → ∀ i j,
      Junction.NoImpulse a b (d ξ) (fun s => cutShear (q ξ).G s i j)
        (fun s => -(markedCurvature (q ξ).G s i j + (q ξ).drift s i j)) :=
  t.affine_trace_of_shear h hs (fun ξ _ hs' hn => (hv ξ _ hs' hn).toShearAt) ξ

end Vacuum.Optical
