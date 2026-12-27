module

public import Vacuum.Geometry.MetricLimit

/-!
# Curvature as a distribution in a crossing chart

In a chart with a C¹ metric it is safer to differentiate the continuous
Christoffel symbols by testing. We pass from classical vacuum charts to
that identity by convergence of the metric jets and strong L¹ convergence
of curvature. Individual derivatives of Christoffel symbols need no
separate convergence assumption.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set Topology

namespace Vacuum.Geometry.Lorentz
variable {ι : Type*} {l : Filter ι} {K : Set Vec}
  {M : ι → Lorentz} {g : Vec → Bilinear}

private theorem constantStrong {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {f : Y → ℝ} (hf : Integrable f μ) :
    StrongL1 (pure ()) μ (fun _ => f) f where
  approx := Eventually.of_forall fun _ => hf
  limit := hf
  diff := by simp

private theorem weak_at (M : Lorentz) (hK : IsCompact K) (hi : K ⊆ M.domain)
    (a b c : Vec) (j : Fin 4) {ψ : Vec → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hs : tsupport ψ ⊆ K) :
    (∫ x in K, (D a M.Γ x b c j) * ψ x) =
      -(∫ x in K, M.Γ x b c j * D a ψ x) := by
  let u : Vec → ℝ := fun x => M.Γ x b c j
  have reg : ∀ x ∈ K, ContDiffAt ℝ 1 u x := by
    intro x hx
    exact (coord j).contDiff.contDiffAt.comp x
      (((M.Γ_c1 (hi hx)).clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  have hc : ContinuousOn u K := fun x hx => (reg x hx).continuousAt.continuousWithinAt
  have hc' : ContinuousOn (D a u) K := by
    intro x hx
    exact (((reg x hx).continuousAt_fderiv one_ne_zero).clm_apply
      (continuousAt_const (y := a))).continuousWithinAt
  have eq : ∀ x ∈ K, D a u x = D a M.Γ x b c j := by
    intro x hx
    have hm := M.Γ_diff (hi hx)
    have hbc : DifferentiableAt ℝ (fun x => M.Γ x b c) x :=
      (hm.clm_apply (differentiableAt_const b)).clm_apply (differentiableAt_const c)
    change D a (coord j ∘ (fun x => M.Γ x b c)) x = _
    rw [D_comp a (coord j).differentiable.differentiableAt hbc,
        D_apply₂_const a hm, D, (coord j).fderiv]
    rfl
  have he := StrongL1.weak_derivative (m := volume) a hK
    (constantStrong (hc.integrableOn_compact hK)) (constantStrong (hc'.integrableOn_compact hK))
    (Eventually.of_forall fun _ x hx => (reg x hx).differentiableAt one_ne_zero) hψ hs
  change _ = -(∫ x in K, u x * fderiv ℝ ψ x a)
  rw [he, neg_neg]
  apply setIntegral_congr_fun hK.measurableSet
  intro x hx
  exact congrArg (· * ψ x) (eq x hx).symm

/-- The quadratic connection term in the curvature of a C¹ chart. -/
def quadraticTerm (G : Vec → Coeff) (a b c : Vec) (j : Fin 4) (x : Vec) : ℝ :=
  G x a (G x b c) j - G x b (G x a c) j

/-- A weak Riemann component including its quadratic connection terms. -/
def IsCurvatureComponent (K : Set Vec) (G : Vec → Coeff)
    (a b c : Vec) (j : Fin 4) (r : Vec → ℝ) : Prop :=
  IntegrableOn r K ∧ ∀ ψ : Vec → ℝ, ContDiff ℝ 1 ψ → tsupport ψ ⊆ K →
    (∫ x in K, r x * ψ x) =
      -(∫ x in K, G x b c j * D a ψ x) +
       (∫ x in K, G x a c j * D b ψ x) +
       (∫ x in K, quadraticTerm G a b c j x * ψ x)

private theorem dgamma_continuous (M : Lorentz) (hi : K ⊆ M.domain)
    (a b c : Vec) (j : Fin 4) : ContinuousOn (fun x => D a M.Γ x b c j) K := by
  intro x hx
  have h := (M.Γ_c1 (hi hx)).continuousAt_fderiv one_ne_zero
  have h' := ((h.clm_apply (continuousAt_const (y := a))).clm_apply
    (continuousAt_const (y := b))).clm_apply (continuousAt_const (y := c))
  exact ((continuous_apply j).continuousAt.comp h').continuousWithinAt

private theorem quad_continuous (M : Lorentz) (hi : K ⊆ M.domain)
    (a b c : Vec) (j : Fin 4) : ContinuousOn (quadraticTerm M.Γ a b c j) K := by
  intro x hx
  have h := (M.Γ_c1 (hi hx)).continuousAt
  have term (u v : Vec) : ContinuousAt (fun y => M.Γ y u (M.Γ y v c) j) x := by
    have h' := (h.clm_apply (continuousAt_const (y := v))).clm_apply (continuousAt_const (y := c))
    exact (continuous_apply j).continuousAt.comp ((h.clm_apply (continuousAt_const (y := u))).clm_apply h')
  exact ((term a b).sub (term b a)).continuousWithinAt

private theorem coordinate_R (M : Lorentz) (a b c : Vec) (j : Fin 4) (x : Vec) :
    M.R x a b c j = D a M.Γ x b c j - D b M.Γ x a c j + quadraticTerm M.Γ a b c j x := by
  simp only [R, Pi.add_apply, Pi.sub_apply, quadraticTerm]
  ring

theorem regular_curvature (M : Lorentz) (hK : IsCompact K) (hi : K ⊆ M.domain)
    (a b c : Vec) (j : Fin 4) :
    IsCurvatureComponent K M.Γ a b c j (fun x => M.R x a b c j) := by
  have hab := dgamma_continuous M hi a b c j
  have hba := dgamma_continuous M hi b a c j
  have hq := quad_continuous M hi a b c j
  constructor
  · simp_rw [coordinate_R]
    exact ((hab.sub hba).add hq).integrableOn_compact hK
  intro ψ hψ hs
  have L := (hab.mul hψ.continuous.continuousOn).integrableOn_compact (μ := volume) hK
  have R' := (hba.mul hψ.continuous.continuousOn).integrableOn_compact (μ := volume) hK
  have Q := (hq.mul hψ.continuous.continuousOn).integrableOn_compact (μ := volume) hK
  simp_rw [coordinate_R, add_mul, sub_mul]
  have ea := integral_add (L.sub R') Q
  have es := integral_sub L R'
  simp only [Pi.sub_apply, Pi.mul_apply] at ea es
  rw [ea, es, weak_at M hK hi a b c j hψ hs,
    weak_at M hK hi b a c j hψ hs, sub_neg_eq_add]

/-- There is no residual distribution in the Riemann tensor. The test
functions may be nonzero on the rough hypersurface. -/
theorem MetricLimit.weak_curvature [NeBot l] (H : MetricLimit M g l K) (a b c : Vec)
    (j : Fin 4) {r : Vec → ℝ}
    (hr : StrongL1 l (volume.restrict K) (fun i x => (M i).R x a b c j) r) :
    IsCurvatureComponent K (christoffel ∘ jet g) a b c j r := by
  refine ⟨hr.limit, ?_⟩
  intro ψ hψ hs
  have Dψ (w : Vec) : Continuous (D w ψ) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have L := (H.gamma b c j).mul_test H.compact (Dψ a)
  have R' := (H.gamma a c j).mul_test H.compact (Dψ b)
  have Q := ((H.quadratic a b c j).sub (H.quadratic b a c j)).mul_test H.compact hψ.continuous
  have ht := ((L.tendsto.neg).add R'.tendsto).add Q.tendsto
  refine tendsto_nhds_unique_of_eventuallyEq
    (hr.mul_test H.compact hψ.continuous).tendsto ht ?_
  filter_upwards [H.inside] with i hi
  exact (regular_curvature _ H.compact hi a b c j).2 ψ hψ hs

/-- Components in the order R(a,b)c. -/
abbrev Components := Vec → Vec → Vec → Vec → Vec

/-- In vacuum each contraction is zero almost everywhere in the box.
The preceding distributional identity is also needed to conclude that
the curvature has no additional trace-free impulse. -/
theorem trace_zero [NeBot l] (hk : MeasurableSet K) (hi : ∀ᶠ i in l, K ⊆ (M i).domain)
    (vac : ∀ᶠ i in l, (M i).IsVacuum) (r : Components) (b c : Vec)
    (h : ∀ j : Fin 4, StrongL1 l (volume.restrict K)
      (fun i x => (M i).R x (axis j) b c j) (fun x => r x (axis j) b c j)) :
    ∀ᵐ x ∂volume.restrict K, (∑ j, r x (axis j) b c j) = 0 := by
  have tr : StrongL1 l (volume.restrict K) (fun i x => (M i).ric x b c)
      (fun x => ∑ j, r x (axis j) b c j) := by
    simp only [ric, Fin.sum_univ_four]
    exact (((h 0).add (h 1)).add (h 2)).add (h 3)
  refine tr.zero_of_ae_zero ?_
  filter_upwards [hi, vac] with i hi' vi
  filter_upwards [ae_restrict_mem hk] with x hx
  exact vi x (hi' hx) b c

abbrev Base := Fin 3 → ℝ

/-- The transverse slot can be any of the four coordinate slots. -/
def insert (n : Fin 4) : ℝ × Base ≃ᵐ Vec :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) n).symm

def box (n : Fin 4) (J : Set ℝ) (S : Set Base) : Set Vec := insert n '' (J ×ˢ S)

theorem chart_volume (n : Fin 4) (J : Set ℝ) (S : Set Base) :
    MeasurePreserving (insert n)
      ((volume.prod volume).restrict (J ×ˢ S)) (volume.restrict (box n J S)) := by
  have h : MeasurePreserving (insert n) (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) n).symm
  exact h.restrict_image_emb (insert n).measurableEmbedding _

/-- A fibre of the fixed box through a base point. -/
def onLine (n : Fin 4) (F : Vec → ℝ) (y : Base) (t : ℝ) : ℝ := F (insert n (t, y))

/-- Uniform hypotheses for a component in a crossing box. We only use the
restriction of that component to the box, irrespective of how the chart was
continued outside. The cut need not be a coordinate level surface. -/
structure Crossing (n : Fin 4) (J : Set ℝ) (S : Set Base)
    (l : Filter ι) (z : ι → Base → ℝ) (d : Base → ℝ) (σ : ℝ) : Prop where
  interval : MeasurableSet J
  length : volume J ≠ ⊤
  base : IsCompact S
  positive : 0 < σ
  moves : ∀ h > (0:ℝ), ∀ᶠ i in l, ∀ y ∈ S, |z i y - d y| < h

def Controlled (n : Fin 4) (J : Set ℝ) (S : Set Base)
    (l : Filter ι) (z : ι → Base → ℝ) (d : Base → ℝ) (σ : ℝ)
    (F : ι → Vec → ℝ) (f : Vec → ℝ) : Prop :=
  Measurable ((box n J S).indicator f) ∧
  (∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧
    (∀ᶠ i in l, ∀ y ∈ S, MovingCut.Envelope J R C σ (z i y) (onLine n (F i) y)) ∧
    (∀ y ∈ S, MovingCut.Envelope J R C σ (d y) (onLine n f y))) ∧
  (∀ h > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ y ∈ S, ∀ t ∈ J, h ≤ |t - d y| →
    ‖onLine n (F i) y t - onLine n f y t‖ ≤ ε)

private theorem measurable_box {n : Fin 4} {J : Set ℝ} {S : Set Base}
    (x : IsCompact (box n J S)) {u : Vec → ℝ} (h : ContinuousOn u (box n J S)) :
    Measurable ((box n J S).indicator u) := by
  classical
  exact h.measurable_piecewise (continuousOn_const (c := 0)) x.measurableSet

variable {n : Fin 4} {J : Set ℝ} {S : Set Base} {z : ι → Base → ℝ}
  {d : Base → ℝ} {σ : ℝ} {F : ι → Vec → ℝ} {f : Vec → ℝ}

private theorem line_measurable (h : Crossing n J S l z d σ)
    {u : Vec → ℝ} (hu : Measurable ((box n J S).indicator u)) (y : ↥S) :
    AEMeasurable (onLine n u y) (volume.restrict J) := by
  have hm : Measurable (fun t => (box n J S).indicator u (insert n (t, y.val))) :=
    hu.comp ((insert n).measurable.comp (measurable_id.prodMk measurable_const))
  refine hm.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem h.interval] with t ht
  exact indicator_of_mem (mem_image_of_mem _ (show (t, y.val) ∈ J ×ˢ S from ⟨ht, y.property⟩)) u

theorem Controlled.rays (h : Crossing n J S l z d σ) (hk : IsCompact (box n J S))
    (hc : ∀ᶠ i in l, ContinuousOn (F i) (box n J S))
    (H : Controlled n J S l z d σ F f)
    {p : ℝ} (hp : 1 ≤ p) (hx : p * (1 - σ) < 1) :
    MovingCut.RayLimit l J p (fun i (y : ↥S) => onLine n (F i) y)
      (fun (y : ↥S) => onLine n f y) := by
  obtain ⟨hm, ⟨C, R, hC, hR, hF, hf⟩, hout⟩ := H
  refine MovingCut.strong (c := fun i (y : ↥S) => z i y) (d := fun y => d y)
    h.interval h.length hp (sub_pos.mpr hx) hC hR ?_ ?_ ?_ ?_ ?_
  · exact hF.mono fun _ hi y => hi y y.property
  · exact fun y => hf y y.property
  · filter_upwards [hc] with i hi
    intro y
    exact ((line_measurable h (measurable_box hk hi) y).sub (line_measurable h hm y)).norm
  · exact fun a ha => (h.moves a ha).mono fun _ hv y => hv y y.property
  · exact fun a ha ε hε => (hout a ha ε hε).mono fun _ hv y => hv y y.property

theorem Controlled.joint [NeBot l] (h : Crossing n J S l z d σ)
    (hk : IsCompact (box n J S)) (hc : ∀ᶠ i in l, ContinuousOn (F i) (box n J S))
    (H : Controlled n J S l z d σ F f) :
    StrongL1 l (volume.restrict (box n J S)) F f := by
  have hvol := chart_volume n J S
  have h1 := H.rays h hk hc (p := 1) le_rfl (by linarith [h.positive])
  refine StrongL1.from_coordinates hvol (StrongL1.of_rays h.base.measurableSet
    h.base.measure_lt_top.ne ?_ ?_ h1)
  · filter_upwards [hc] with i hi
    exact (hvol.integrable_comp_emb (insert n).measurableEmbedding).mpr
      (hi.integrableOn_compact hk)
  · have hf : AEStronglyMeasurable f (volume.restrict (box n J S)) := by
      refine H.1.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
      exact indicator_of_mem hx f
    exact hf.comp_measurePreserving hvol

/-- Distributional vacuum and absence of any additional distributional
curvature in a crossing box. The input is a uniform *pointwise* power
estimate in a punctured strip about each moving front, together with
off-front convergence. No curvature limit in L¹ is assumed. -/
theorem crossing_vacuum [NeBot l] (h : Crossing n J S l z d σ)
    (H : MetricLimit M g l (box n J S)) (vac : ∀ᶠ i in l, (M i).IsVacuum)
    (r : Components)
    (bound : ∀ a b c j, Controlled n J S l z d σ
      (fun i x => (M i).R x a b c j) (fun x => r x a b c j)) :
    (∀ a b c j, StrongL1 l (volume.restrict (box n J S))
      (fun i x => (M i).R x a b c j) (fun x => r x a b c j)) ∧
    (∀ a b c j, IsCurvatureComponent (box n J S) (christoffel ∘ jet g)
      a b c j (fun x => r x a b c j)) ∧
    (∀ b c, ∀ᵐ x ∂volume.restrict (box n J S), (∑ j, r x (axis j) b c j) = 0) := by
  have hl (a b c : Vec) (j : Fin 4) : StrongL1 l (volume.restrict (box n J S))
      (fun i x => (M i).R x a b c j) (fun x => r x a b c j) := by
    refine (bound a b c j).joint h H.compact ?_
    filter_upwards [H.inside] with i hi
    simp_rw [coordinate_R]
    exact ((dgamma_continuous _ hi a b c j).sub
      (dgamma_continuous _ hi b a c j)).add (quad_continuous _ hi a b c j)
  exact ⟨hl, fun a b c j => H.weak_curvature _ _ _ _ (hl a b c j),
    fun b c => trace_zero H.compact.measurableSet H.inside vac r b c
      (fun j => hl (axis j) b c j)⟩

end Vacuum.Geometry.Lorentz
