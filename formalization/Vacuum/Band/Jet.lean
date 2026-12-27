module

public import Vacuum.Band.Nonlinear
public import Vacuum.Band.Weak

/-!
# From classical estimates away from the cut to strong two-jet convergence

The lower-order compact convergence is needed only outside fixed
neighbourhoods of the limiting graph. The graph bound acts on the actual
Fréchet Hessian. No derivative in a radial direction is substituted for
the full Hessian.
-/

@[expose] public section
noncomputable section

open Set Filter Metric Topology MeasureTheory

namespace Vacuum.Band

variable {ι X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Jet (X E : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (ℝ × X) × E × ((ℝ × X) →L[ℝ] E)

def lift (g : ℝ × X → E) (z : ℝ × X) : Jet X E := (z,g z,fderiv ℝ g z)

structure TwoJets (l : Filter ι) (K : Set X) (A L σ : ℝ)
    (d : ι → X → ℝ) (c : X → ℝ) (G : ι → ℝ × X → E) (g : ℝ × X → E) : Prop where
  cut : ∀ x ∈ K, c x ∈ Icc (0:ℝ) 1
  cuts : ∀ᶠ i in l, ∀ x ∈ K, d i x ∈ Icc (0:ℝ) 1
  ref : ∀ z ∈ cylinder K, DifferentiableAt ℝ g z
  smooth : ∀ᶠ i in l, ∀ z ∈ cylinder K, ContDiffAt ℝ 1 (G i) z
  values : OffGraph l K c G g
  gradient : GraphLimit l K A L σ d c (fun i => fderiv ℝ (G i)) (fderiv ℝ g)

variable {l : Filter ι} {K : Set X} {A L σ : ℝ} {c : X → ℝ} {d : ι → X → ℝ}
  {g : ℝ × X → E} {G : ι → ℝ × X → E}

theorem PowerBound.below {R : ℝ} (h : PowerBound K A L σ c (fderiv ℝ g))
    (hr : 0 ≤ R) (hc : ∀ x ∈ K, c x ∈ Icc (0:ℝ) 1)
    (hg : ∀ z ∈ cylinder K, DifferentiableAt ℝ g z)
    (hb : ∀ z ∈ cylinder K, ‖fderiv ℝ g z‖ ≤ R) :
    PowerBound K R L σ c g := by
  refine ⟨h.convex,hr,h.lip,h.pos,h.subunit,h.graph,
    fun z hz => (hg _ hz).continuousAt.continuousWithinAt,
    fun z hz _ => hg z hz,?_⟩
  intro z hz hne
  have hd : dist z.1 (c z.2) ≤ 1 := by
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [hz.1.1,hz.1.2,(hc _ hz.2).1,(hc _ hz.2).2]
  exact (hb z hz).trans (le_mul_of_one_le_right hr
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (dist_pos.mpr hne) hd
      (sub_nonpos.mpr h.subunit)))

theorem TwoJets.values_limit (h : TwoJets l K A L σ d c G g) :
    ∃ R, GraphLimit l K R L σ d c G g := by
  have ht := h.gradient
  obtain ⟨R,hr,hg,hG⟩ := range_bound (isCompact_Icc.prod ht.compact)
    ht.ref.cont ht.uniform
  refine ⟨R,ht.compact,ht.ref.below hr.le h.cut h.ref hg,?_,h.smooth,
    ht.shift,h.values,ht.off⟩
  filter_upwards [ht.app,h.cuts,h.smooth,hG] with i hi hc hs hb
  exact hi.below hr.le hc (fun z hz => (hs z hz).differentiableAt (by simp)) hb

theorem TwoJets.modulus (h : TwoJets l K A L σ d c G g) :
    Modulus l (cylinder K) σ (fun i => lift (G i)) (lift g) := by
  obtain ⟨_,hv⟩ := h.values_limit
  have hi := Modulus.identity (l := l) (D := cylinder K) (isCompact_Icc.prod hv.compact) hv.ref.subunit hv.ref.pos
  exact hi.pair (hv.modulus.pair h.gradient.modulus)


variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ E]
  {ν : Measure X} [ν.IsAddHaarMeasure] [SFinite ν]

abbrev hessian (g : ℝ × X → E) := fderiv ℝ (fderiv ℝ g)

structure StrongTwo (l : Filter ι) (ν : Measure X) (K : Set X) (β p : ℝ)
    (G : ι → ℝ × X → E) (g : ℝ × X → E) : Prop where
  classical : ∀ z ∈ cylinder K, DifferentiableAt ℝ g z
  first : StrongHolder l (cylinder K) β (fun i => lift (G i)) (lift g)
  weak_gradient : WeakAt ν K g
  weak_hessian : WeakAt ν K (fderiv ℝ g)
  values : StrongLp l (chart ν K) p G g
  gradient : StrongLp l (chart ν K) p (fun i => fderiv ℝ (G i)) (fderiv ℝ g)
  second : StrongLp l (chart ν K) p (fun i => hessian (G i)) (hessian g)
  rays : MovingCut.RayLimit l (Icc 0 1) p
    (fun i (x : ↥K) t => hessian (G i) (t,x.val))
    (fun (x : ↥K) t => hessian g (t,x.val))

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ E] in
theorem TwoJets.smooth_members (h : TwoJets l K A L σ d c G g) :
    ∀ᶠ i in l, (∀ z ∈ cylinder K, DifferentiableAt ℝ (G i) z) ∧
      (∀ z ∈ cylinder K, DifferentiableAt ℝ (fderiv ℝ (G i)) z) :=
  (h.smooth.and h.gradient.smooth).mono (fun _ hi =>
    ⟨fun _ hz => (hi.1 _ hz).differentiableAt (by simp),
      fun _ hz => (hi.2 _ hz).differentiableAt (by simp)⟩)


omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem Modulus.joint [NeBot l] (h : Modulus l (cylinder K) σ G g) {p : ℝ} (hp : 0 < p) :
    StrongLp l (chart ν K) p G g := by
  have ha : ∀ᶠ i in l, MemLp (G i) (.ofReal p) (chart ν K) :=
    h.approx.mono fun _ hi => memLp_compact hp h.compact hi
  have hf : MemLp g (.ofReal p) (chart ν K) := memLp_compact hp h.compact h.continuous
  have : IsFiniteMeasure (chart ν K) := ⟨by
    unfold chart
    simpa using h.compact.measure_lt_top (μ := (volume : Measure ℝ).prod ν)⟩
  apply StrongLp.from_integrals hp ha hf.aestronglyMeasurable (C := (chart ν K).real univ)
  intro ε he
  obtain ⟨r,hr,_,hm⟩ := small_radius (C := 1) zero_lt_one hp he
  rw [one_mul] at hm
  filter_upwards [ha,tendstoUniformlyOn_iff.mp h.uniform r hr] with i hi ht
  refine ⟨(memLp_power hp (hi.sub hf).aestronglyMeasurable).mp (hi.sub hf),?_⟩
  refine norm_integral_le_of_norm_le_const ?_
  filter_upwards [ae_restrict_mem h.compact.measurableSet] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),← dist_eq_norm,dist_comm]
  exact (Real.rpow_le_rpow dist_nonneg (ht x hx).le hp.le).trans hm.le

theorem TwoJets.strong [NeBot l] (h : TwoJets l K A L σ d c G g) {β p : ℝ}
    (hb : 0 < β) (hs : β < σ) (hp : 1 ≤ p) (hσ : 0 < 1 - p * (1 - σ)) :
    StrongTwo l ν K β p G g := by
  obtain ⟨_,hv⟩ := h.values_limit
  exact ⟨h.ref,h.modulus.holder hb hs,hv.weak,h.gradient.weak,
    hv.modulus.joint (zero_lt_one.trans_le hp),hv.joint hp hσ,h.gradient.joint hp hσ,
    h.gradient.rays hp hσ⟩

end Vacuum.Band
