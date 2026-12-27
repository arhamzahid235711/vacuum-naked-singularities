module

public import Vacuum.Optical.Multiplier
public import Vacuum.Optical.Slopes
public import Vacuum.Analysis.MovingCut

/-!
# Families of marked generators

The compact parameter space can be the disjoint union of closed angular
charts carrying orthonormal frames for the direction metric. No continuous
choice of a global orthonormal frame on the sphere is needed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace Vacuum.Optical
open Geometry

variable {ι D : Type*} {l : Filter ι} {Q : ι → D → Ray} {q : D → Ray}

def cyl (D : Type*) := (univ : Set D) ×ˢ Icc (0:ℝ) 1

def jets (q : D → Ray) (p : D × ℝ) := (q p.1).jet p.2

def seconds (q : D → Ray) (p : D × ℝ) := (q p.1).second p.2

theorem cyl_compact (D : Type*) [TopologicalSpace D] [CompactSpace D] : IsCompact (cyl D) :=
  isCompact_univ.prod isCompact_Icc

theorem mem_cyl (ξ : D) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : (ξ,u) ∈ cyl D :=
  ⟨mem_univ _,hu⟩

/-- Second derivatives are bounded relative to the respective moving
fronts. The radii, exponent and constant are independent of the direction. -/
structure Tube (l : Filter ι) (Q : ι → D → Ray) (q : D → Ray) (σ : ℝ) where
  z : ι → D → ℝ
  d : D → ℝ
  C : ℝ
  R : ℝ
  positive : 0 < σ
  size : 0 ≤ C
  width : 0 < R
  approx : ∀ᶠ i in l, ∀ ξ,
    MovingCut.Envelope (Ioo 0 1) R C σ (z i ξ) (Q i ξ).second
  limit : ∀ ξ, MovingCut.Envelope (Ioo 0 1) R C σ (d ξ) (q ξ).second
  moves : ∀ h > (0:ℝ), ∀ᶠ i in l, ∀ ξ, |z i ξ - d ξ| < h
  away : ∀ h > (0:ℝ), ∀ e > (0:ℝ), ∀ᶠ i in l, ∀ ξ, ∀ u ∈ Ioo (0:ℝ) 1,
    h ≤ |u - d ξ| → ‖(Q i ξ).second u - (q ξ).second u‖ ≤ e

variable {σ : ℝ}

theorem Tube.strong (t : Tube l Q q σ) {p : ℝ} (hp : 1 ≤ p) (ha : 0 < 1-p*(1-σ)) :
    MovingCut.RayLimit l (Ioo 0 1) p
      (fun i ξ => (Q i ξ).second) (fun ξ => (q ξ).second) := by
  apply MovingCut.strong measurableSet_Ioo (by rw [Real.volume_Ioo]; finiteness)
    hp ha t.size t.width t.approx t.limit _ t.moves t.away
  filter_upwards with i ξ
  exact ((measurable_sdiff _).sub (measurable_sdiff _)).norm.measurable.aemeasurable


theorem Tube.L1 (t : Tube l Q q σ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ i in l, ∀ ξ,
      IntegrableOn (fun u => ‖(Q i ξ).second u - (q ξ).second u‖) (Ioo 0 1) ∧
      (∫ u in Ioo 0 1, ‖(Q i ξ).second u - (q ξ).second u‖) < e := by
  simpa only [Real.rpow_one] using
    (t.strong (p := 1) le_rfl (by linarith [t.positive]) e he)

variable [TopologicalSpace D]

/-- The two components of the first jet use ordinary one-dimensional
derivatives. At the two endpoints use differentiable extensions. -/
structure Family (q : D → Ray) : Prop where
  regular : ∀ ξ, (q ξ).Regular
  continuous : ContinuousOn (jets q) (cyl D)
  positive : ∀ ξ, ∀ u ∈ Icc (0:ℝ) 1, 0 < (q ξ).F u

theorem Family.cont (h : Family q) (ξ : D) : ContinuousOn (q ξ).jet (Icc 0 1) := by
  exact h.continuous.comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ hu => mem_cyl ξ hu)

theorem Family.open_cont (h : Family q) (ξ : D) : ContinuousOn (q ξ).jet (Ioo 0 1) :=
  (h.cont ξ).mono Ioo_subset_Icc_self

theorem Family.shear_cont (h : Family q) (ξ : D) : ContinuousOn (q ξ).Y (Ioo 0 1) :=
  (CutJet.shear_cont.comp_continuousOn (h.open_cont ξ)).congr
    (fun _ hu => (h.regular ξ).shear_jet hu)

structure Convergence (l : Filter ι) (Q : ι → D → Ray) (q : D → Ray) : Prop where
  approx : ∀ᶠ i in l, Family (Q i)
  limit : Family q
  first : TendstoUniformlyOn (fun i => jets (Q i)) (jets q) l (cyl D)

variable [CompactSpace D]

theorem Convergence.comp {E : Type*} [NormedAddCommGroup E] (h : Convergence l Q q)
    {f : CutJet → E} (hf : ∀ p ∈ cyl D, ContinuousAt f (jets q p))
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ i in l, ∀ ξ, ∀ u ∈ Icc (0:ℝ) 1, ‖f ((Q i ξ).jet u) - f ((q ξ).jet u)‖ < e := by
  have ht := compact_composition (cyl_compact D) h.first h.limit.continuous f hf
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht e he] with i hi ξ u hu
  simpa only [jets,dist_comm (f ((q ξ).jet u)),dist_eq_norm] using hi (ξ,u) (mem_cyl ξ hu)


theorem Convergence.uniform {E : Type*} [NormedAddCommGroup E] (h : Convergence l Q q)
    {f : CutJet → E} (hf : Continuous f) {e : ℝ} (he : 0 < e) :
    ∀ᶠ i in l, ∀ ξ, ∀ u ∈ Icc (0:ℝ) 1, ‖f ((Q i ξ).jet u) - f ((q ξ).jet u)‖ < e :=
  h.comp (fun _ _ => hf.continuousAt) he

theorem Convergence.multiplier (h : Convergence l Q q) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ i in l, ∀ ξ, ∀ u ∈ Ioo (0:ℝ) 1,
      ‖((Q i ξ).jet u).multiplier‖ ≤ H := by
  obtain ⟨A,hA⟩ := (cyl_compact D).exists_bound_of_continuousOn
    (CutJet.multiplier_cont.comp_continuousOn h.limit.continuous)
  refine ⟨1+|A|,by positivity,?_⟩
  filter_upwards [h.uniform CutJet.multiplier_cont zero_lt_one] with i hi ξ u hu
  have hx := Ioo_subset_Icc_self hu
  refine (norm_le_norm_sub_add _ ((q ξ).jet u).multiplier).trans (add_le_add
    (hi ξ u hx).le ?_)
  exact (hA (ξ,u) (mem_cyl ξ hx)).trans (le_abs_self _)

theorem Convergence.Y (h : Convergence l Q q) {e : ℝ} (he : 0 < e) :
    ∀ᶠ i in l, ∀ ξ, ∀ u ∈ Ioo (0:ℝ) 1, ‖(Q i ξ).Y u - (q ξ).Y u‖ ≤ e := by
  filter_upwards [h.approx,h.uniform CutJet.shear_cont he] with i hi ha ξ u hu
  rw [(hi.regular ξ).shear_jet hu,(h.limit.regular ξ).shear_jet hu]
  exact (ha ξ u (Ioo_subset_Icc_self hu)).le

theorem Tube.integral [NeBot l] (t : Tube l Q q σ)
    (hs : ∀ᶠ i in l, ContinuousOn (seconds (Q i)) (cyl D)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ, IntegrableOn (fun u => ‖(q ξ).second u‖) (Ioo 0 1) ∧
      (∫ u in Ioo 0 1, ‖(q ξ).second u‖) ≤ K := by
  obtain ⟨i,hc,hi⟩ := (hs.and (t.L1 zero_lt_one)).exists
  obtain ⟨A,hA⟩ := (cyl_compact D).exists_bound_of_continuousOn hc
  refine ⟨|A|+1,by positivity,fun ξ => ?_⟩
  apply limit_integral (f := (Q i ξ).second) (measurable_sdiff _)
    _ (hi ξ).1 (hi ξ).2.le
  exact fun u hu => (hA (ξ,u) (mem_cyl ξ (Ioo_subset_Icc_self hu))).trans (le_abs_self _)


/-- The full affine integral extends to infinity and is uniform in the
direction. The constants are obtained via the compact first-jet image
and one smooth approximating member, rather than a uniform C² bound. -/
theorem Convergence.tidal [NeBot l] (h : Convergence l Q q) (t : Tube l Q q σ)
    (hs : ∀ᶠ i in l, ContinuousOn (seconds (Q i)) (cyl D)) {e : ℝ} (he : 0 < e) :
    ∀ᶠ i in l, ∀ ξ, IntegrableOn ((Q i ξ).tidalError (q ξ)) (Ioi 0) ∧
      (∫ s in Ioi 0, (Q i ξ).tidalError (q ξ) s) < e := by
  obtain ⟨H,hH,hL⟩ := h.multiplier
  obtain ⟨K,hK,hj⟩ := t.integral hs
  let δ := e/2 / (H+K+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hb : (H+K+1)*δ < e := by
    rw [show (H+K+1)*δ = e/2 from mul_div_cancel₀ _ (by positivity : H+K+1 ≠ 0)]
    linarith
  have hr : ∀ p ∈ cyl D, ContinuousAt CutJet.regularTerm (jets q p) :=
    fun p hp => CutJet.regular_cont (h.limit.positive p.1 p.2 hp.2)
  filter_upwards [h.approx,hL,h.uniform CutJet.multiplier_cont hd,h.comp hr hd,t.L1 hd]
    with i hi hl hm ha hi' ξ
  have hq := Ray.tidal_bound (hi.regular ξ) (h.limit.regular ξ) (hi.open_cont ξ)
    (h.limit.open_cont ξ) hH hd.le (hl ξ)
    (fun u hu => (hm ξ u (Ioo_subset_Icc_self hu)).le)
    (fun u hu => (ha ξ u (Ioo_subset_Icc_self hu)).le)
    (hi' ξ).1 (hi' ξ).2.le (hj ξ).1 (hj ξ).2
  exact ⟨hq.1,hq.2.trans_lt hb⟩

end Vacuum.Optical
