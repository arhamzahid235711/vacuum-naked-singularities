module

public import Vacuum.Global.ChartControl
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Dependence of chart ODEs up to a compact time

The chart here is a chart of the smooth phase space. The fields are
locally Lipschitz only there. A trajectory is free to leave a chart, so
Gronwall's estimate must be coupled to a first-exit argument.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
open scoped NNReal
namespace Vacuum.Global

/-- An autonomous ODE in one local phase-space chart. -/
structure ODEChart (X E : Type*) [TopologicalSpace X]
    [NormedAddCommGroup E] where
  e : OpenPartialHomeomorph X E
  field : E → E
  lip : LocallyLipschitzOn e.target field

namespace ODEChart
variable {X E : Type*} [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {d : ODEChart X E} {f g : ℝ → X} {a b t R : ℝ} {z : E} {K : ℝ≥0}

/-- Coordinate equation along an orbit. The equality is local in space
and requires no trajectory to lie in any one patch for all time. -/
structure Solves (d : ODEChart X E) (f : ℝ → X) : Prop where
  cont : ContinuousOn f (Ici 0)
  ode : ∀ t ≥ 0, f t ∈ d.e.source →
    HasDerivWithinAt (d.e ∘ f) (d.field (d.e (f t))) (Ici 0) t

omit [T2Space X] [ProperSpace E] in
theorem Solves.coord_cont (hf : d.Solves f) (ha : 0 ≤ a)
    (hs : ∀ u ∈ Icc a t, f u ∈ d.e.source) :
    ContinuousOn (d.e ∘ f) (Icc a t) :=
  d.e.continuousOn.comp (hf.cont.mono
    (fun _ hu => ha.trans hu.1)) (fun u => hs u)

omit [T2Space X] [ProperSpace E] in
theorem gronwall (hf : d.Solves f) (hg : d.Solves g)
    (hK : LipschitzOnWith K d.field (closedBall z R)) (ha : 0 ≤ a) (ht : t ∈ Icc a b)
    (hfs : ∀ u ∈ Icc a t, f u ∈ d.e.source)
    (hgs : ∀ u ∈ Icc a t, g u ∈ d.e.source)
    (hfR : ∀ u ∈ Ico a t, d.e (f u) ∈ closedBall z R)
    (hgR : ∀ u ∈ Ico a t, d.e (g u) ∈ closedBall z R) :
    dist (d.e (f t)) (d.e (g t)) ≤
      dist (d.e (f a)) (d.e (g a)) * Real.exp (K * (b-a)) := by
  have hmono : Real.exp (K * (t-a)) ≤ Real.exp (K * (b-a)) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 le_rfl) K.coe_nonneg)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmono dist_nonneg)
  apply dist_le_of_trajectories_ODE_of_mem
    (v := fun _ => d.field) (s := fun _ => closedBall z R) (fun _ _ => hK)
    (hf.coord_cont ha hfs) _ hfR (hg.coord_cont ha hgs) _ hgR le_rfl t ⟨ht.1,le_rfl⟩
  · intro u hu
    have hu₀ := ha.trans hu.1
    exact (hf.ode u hu₀ (hfs u (Ico_subset_Icc_self hu))).mono (Ici_subset_Ici.mpr hu₀)
  · intro u hu
    have hu₀ := ha.trans hu.1
    exact (hg.ode u hu₀ (hgs u (Ico_subset_Icc_self hu))).mono (Ici_subset_Ici.mpr hu₀)

/-- Compare a perturbed orbit with a reference staying inside the concentric
half-ball. Starting sufficiently near the reference enforces both chart
retention and the Gronwall estimate. -/
theorem tube (hf : d.Solves f) (hg : d.Solves g)
    (hK : LipschitzOnWith K d.field (closedBall z R))
    (hR : closedBall z R ⊆ d.e.target)
    (ha : 0 ≤ a) (ht : t ∈ Icc a b)
    (href : ∀ u ∈ Icc a b, g u ∈ d.e.source ∧ dist (d.e (g u)) z < R/2)
    (hstart : f a ∈ d.e.source)
    (hsmall : dist (d.e (f a)) (d.e (g a)) * Real.exp (K * (b-a)) < R/2) :
    f t ∈ d.e.source ∧ dist (d.e (f t)) (d.e (g t)) ≤
      dist (d.e (f a)) (d.e (g a)) * Real.exp (K * (b-a)) := by
  have hab := ht.1.trans ht.2
  have hsmall' : dist (d.e (f a)) (d.e (g a)) < R/2 :=
    lt_of_le_of_lt (le_mul_of_one_le_right dist_nonneg (Real.one_le_exp
      (mul_nonneg K.coe_nonneg (sub_nonneg.mpr hab)))) hsmall
  have hpos : 0 < R := by linarith only [dist_nonneg.trans_lt hsmall']
  let P (u : ℝ) := f u ∈ d.e.source ∧ dist (d.e (f u)) z < R
  have h₀ : P a := by
    refine ⟨hstart, ?_⟩
    linarith only [dist_triangle (d.e (f a)) (d.e (g a)) z, hsmall',
      (href a (left_mem_Icc.mpr hab)).2]
  have hopen : ∀ u ≥ a, P u → ∀ᶠ y in 𝓝[Ici a] u, P y := by
    intro u hu hpu
    have hc := (hf.cont u (ha.trans hu)).mono (Ici_subset_Ici.mpr ha)
    have h1 := hc.preimage_mem_nhdsWithin (d.e.open_source.mem_nhds hpu.1)
    have h2 := ((d.e.continuousAt hpu.1).tendsto.comp hc.tendsto).dist
      (tendsto_const_nhds (x := z))
    exact Filter.Eventually.and h1 (h2.eventually (eventually_lt_nhds hpu.2))
  have hcomp (v : ℝ) (hv : v ∈ Icc a b)
      (hfs : ∀ u ∈ Icc a v, f u ∈ d.e.source) (hpr : ∀ u ∈ Ico a v, P u) :
      dist (d.e (f v)) (d.e (g v)) ≤
        dist (d.e (f a)) (d.e (g a)) * Real.exp (K * (b-a)) := by
    apply gronwall hf hg hK ha hv hfs
      (fun u hu => (href u (Icc_subset_Icc_right hv.2 hu)).1)
    · exact fun u hu => mem_closedBall.mpr (hpr u hu).2.le
    · intro u hu
      exact mem_closedBall.mpr (((href u (Icc_subset_Icc_right hv.2
        (Ico_subset_Icc_self hu))).2).le.trans (half_le_self hpos.le))
  have hstay : ∀ u ∈ Icc a t, P u := by
    intro y hy
    by_contra hn
    obtain ⟨v, hv, hbad, hgood⟩ := first_failure P h₀ hn hy.1 hopen
    have hsv := chart_at_limit_after d.e f hf.cont ha hv.1 hR fun u hu =>
      ⟨(hgood u hu).1, by rw [← dist_eq_norm]; exact (hgood u hu).2⟩
    have hfs : ∀ u ∈ Icc a v, f u ∈ d.e.source := by
      intro u hu
      rcases hu.2.eq_or_lt with he|hl
      · rw [he]
        exact hsv.1
      exact (hgood u ⟨hu.1,hl⟩).1
    have hv' : v ∈ Icc a b := ⟨hv.1.le, hv.2.trans (hy.2.trans ht.2)⟩
    have hvd := (hcomp v hv' hfs hgood).trans_lt hsmall
    apply hbad
    refine ⟨hsv.1, ?_⟩
    linarith only [hvd, (href v hv').2, dist_triangle (d.e (f v)) (d.e (g v)) z]
  exact ⟨(hstay t ⟨ht.1, le_rfl⟩).1, hcomp t ht (fun u hu => (hstay u hu).1)
    (fun u hu => hstay u (Ico_subset_Icc_self hu))⟩


/-- Vary initial conditions and observation times simultaneously in one
tube. This statement uses arbitrary filters, so it applies also to data
specified only on the null cone of the tangent bundle. -/
theorem tube_tendsto {α : Type*} {l : Filter α} {F : α → ℝ → X} {τ : α → ℝ}
    (hf : ∀ᶠ i in l, d.Solves (F i)) (hg : d.Solves g)
    (hK : LipschitzOnWith K d.field (closedBall z R))
    (hR : closedBall z R ⊆ d.e.target)
    (ha : 0 ≤ a) (ht : t ∈ Icc a b)
    (href : ∀ u ∈ Icc a b, g u ∈ d.e.source ∧ dist (d.e (g u)) z < R/2)
    (hstart : Tendsto (fun i => F i a) l (𝓝 (g a)))
    (hτ : Tendsto τ l (𝓝[Icc a b] t)) :
    Tendsto (fun i => F i (τ i)) l (𝓝 (g t)) := by
  have hA := href a (left_mem_Icc.mpr (ht.1.trans ht.2))
  have hπ : 0 < R/2 := dist_nonneg.trans_lt hA.2
  have hda := (d.e.continuousAt hA.1).tendsto.comp hstart
  have hd : Tendsto (fun i => dist (d.e (F i a)) (d.e (g a)) * Real.exp (K * (b-a)))
      l (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_iff_dist_tendsto_zero.mp hda).mul_const
      (Real.exp (K * (b-a)))
  have hnext : ∀ᶠ i in l, F i (τ i) ∈ d.e.source ∧
      dist (d.e (F i (τ i))) (d.e (g (τ i))) ≤
        dist (d.e (F i a)) (d.e (g a)) * Real.exp (K * (b-a)) := by
    filter_upwards [hf, hstart.eventually (d.e.open_source.mem_nhds hA.1),
      hd.eventually (eventually_lt_nhds hπ), (tendsto_nhdsWithin_iff.mp hτ).2]
      with i hi hs hb hm
    exact tube hi hg hK hR ha hm href hs hb
  have hdt := ((hg.coord_cont ha (fun u hu => (href u hu).1)) t ht).tendsto.comp hτ
  have hcoord : Tendsto (fun i => d.e (F i (τ i))) l (𝓝 (d.e (g t))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (by simpa using hd.add (tendsto_iff_dist_tendsto_zero.mp hdt))
    filter_upwards [hnext] with i hi
    exact (dist_triangle _ (d.e (g (τ i))) _).trans (add_le_add hi.2 le_rfl)
  have hi := (d.e.symm.continuousAt (d.e.map_source (href t ht).1)).tendsto.comp hcoord
  rw [d.e.left_inv (href t ht).1] at hi
  exact hi.congr' (hnext.mono fun _ he => d.e.left_inv he.1)

omit [T2Space X] [ProperSpace E] in
/-- Select a neighborhood on the time line where the reference orbit
stays in a Lipschitz half-ball of one chart. -/
theorem local_tube (hg : d.Solves g) (ht : 0 ≤ t) (hs : g t ∈ d.e.source) :
    ∃ (R : ℝ) (K : ℝ≥0) (U : Set ℝ), 0 < R ∧
      closedBall (d.e (g t)) R ⊆ d.e.target ∧
      LipschitzOnWith K d.field (closedBall (d.e (g t)) R) ∧
      IsOpen U ∧ t ∈ U ∧
      ∀ u ∈ U, 0 ≤ u → g u ∈ d.e.source ∧ dist (d.e (g u)) (d.e (g t)) < R/2 := by
  have hn := d.e.open_target.mem_nhds (d.e.map_source hs)
  obtain ⟨K, V, hV, hv⟩ := d.lip (d.e.map_source hs)
  have hV' : V ∈ 𝓝 (d.e (g t)) := by
    rw [nhdsWithin_eq_nhds.mpr hn] at hV
    exact hV
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hn hV')
  have h1 := (hg.cont t ht).preimage_mem_nhdsWithin (d.e.open_source.mem_nhds hs)
  have h2 := ((d.e.continuousAt hs).tendsto.comp (hg.cont t ht).tendsto).eventually
    (ball_mem_nhds (d.e (g t)) (half_pos hR))
  obtain ⟨U,ho,hu,hb⟩ := mem_nhdsWithin.mp (inter_mem h1 h2)
  exact ⟨R,K,U,hR,hsub.trans inter_subset_left,hv.mono (hsub.trans inter_subset_right),
    ho, hu, fun _ hy hn => hb ⟨hy,hn⟩⟩

end ODEChart
end Vacuum.Global
