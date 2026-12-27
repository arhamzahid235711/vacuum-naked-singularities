module

public import Vacuum.Optical.Family
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# The marked optical distance

All three supremum norms below use nonnegative physical affine distance,
including the continuously extended vertex value. The fourth term is a
supremum over directions only, after taking the integral and its square
root. Boundedness and integrability are proved before drawing conclusions
from real-valued suprema and integrals.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace Vacuum.Optical
open Geometry

namespace Ray

def cut (q : Ray) (s : ℝ) := if s = 0 then q.C 0 else conformal (q.G s)
def normalized (q : Ray) (s : ℝ) :=
  if s = 0 then q.F 0 ^ 2 • q.C 0 else (s^2)⁻¹ • q.G s
def velocity (q : Ray) (s : ℝ) := if s = 0 then q.F 0 else deriv (area ∘ q.G) s

theorem Regular.physical {q : Ray} (h : q.Regular) {s : ℝ} (hs : 0 ≤ s) :
    q.cut s = (q.jet (compact s)).2.2.1 ∧
    q.normalized s = (q.jet (compact s)).metric ∧
    q.velocity s = (q.jet (compact s)).speed := by
  rcases hs.eq_or_lt with he | ht
  · subst s
    simp [cut,normalized,velocity,jet,compact,CutJet.metric,CutJet.speed]
  simp only [cut,normalized,velocity,ite_eq_right ht.ne']
  exact ⟨h.shape s ht,h.metric_jet ht,(h.area_deriv ht).deriv⟩

end Ray

theorem compact_nonneg {s : ℝ} (hs : 0 ≤ s) : compact s ∈ Icc (0:ℝ) 1 := by
  rcases hs.eq_or_lt with he | ht
  · subst s; simp [compact]
  exact Ioo_subset_Icc_self (compact_mem ht)

variable {D ι : Type*} {q r : D → Ray} {l : Filter ι} {Q : ι → D → Ray}

abbrev Domain (D : Type*) := D × Ici (0:ℝ)

def discrepancy (q r : D → Ray) (p : Domain D) :=
  ‖(q p.1).cut p.2 - (r p.1).cut p.2‖

def metricError (q r : D → Ray) (p : Domain D) :=
  ‖(q p.1).normalized p.2 - (r p.1).normalized p.2‖

def speedError (q r : D → Ray) (p : Domain D) :=
  |(q p.1).velocity p.2 - (r p.1).velocity p.2|

def shearError (q r : D → Ray) (ξ : D) :=
  Real.sqrt (∫ s in Ioi 0, (q ξ).energy (r ξ) s)

def distance (q r : D → Ray) :=
  (⨆ p, discrepancy q r p) + (⨆ p, metricError q r p) +
  (⨆ p, speedError q r p) + (⨆ ξ, shearError q r ξ)


structure Finite (q r : D → Ray) : Prop where
  cut : BddAbove (range (discrepancy q r))
  metric : BddAbove (range (metricError q r))
  velocity : BddAbove (range (speedError q r))
  shear : BddAbove (range (shearError q r))
  integral : ∀ ξ, IntegrableOn ((q ξ).energy (r ξ)) (Ioi 0)

theorem distance_nonneg (q r : D → Ray) : 0 ≤ distance q r :=
  add_nonneg (add_nonneg (add_nonneg
      (Real.iSup_nonneg fun _ => norm_nonneg _) (Real.iSup_nonneg fun _ => norm_nonneg _))
    (Real.iSup_nonneg fun _ => abs_nonneg _))
    (Real.iSup_nonneg fun _ => Real.sqrt_nonneg _)

variable [TopologicalSpace D] [CompactSpace D]

theorem Convergence.physical (h : Convergence l Q q) {e : ℝ} (he : 0 < e) :
    ∀ᶠ i in l, ∀ p : Domain D, discrepancy (Q i) q p < e ∧
      metricError (Q i) q p < e ∧ speedError (Q i) q p < e := by
  have cut : Continuous (fun p : CutJet => p.2.2.1) := continuous_snd.snd.fst
  filter_upwards [h.approx,h.uniform cut he,h.uniform CutJet.metric_cont he,
    h.uniform CutJet.speed_cont he] with i hi hc hm hv p
  have hu := compact_nonneg p.2.property
  obtain ⟨l₁,l₂,l₃⟩ := (hi.regular p.1).physical p.2.property
  obtain ⟨r₁,r₂,r₃⟩ := (h.limit.regular p.1).physical p.2.property
  rw [discrepancy,metricError,speedError,l₁,l₂,l₃,r₁,r₂,r₃,← Real.norm_eq_abs]
  exact ⟨hc p.1 _ hu,hm p.1 _ hu,hv p.1 _ hu⟩

theorem Convergence.quadratic (h : Convergence l Q q) {e : ℝ} (he : 0 < e) :
    ∀ᶠ i in l, ∀ ξ, IntegrableOn ((Q i ξ).energy (q ξ)) (Ioi 0) ∧
      shearError (Q i) q ξ ≤ e := by
  filter_upwards [h.approx,h.Y he] with i hi hy ξ
  obtain ⟨hj,_,hb⟩ := Ray.energy_bound (hi.regular ξ) (h.limit.regular ξ)
    (((hi.shear_cont ξ).sub (h.limit.shear_cont ξ)).norm) (hy ξ)
  exact ⟨hj, Real.sqrt_le_iff.mpr ⟨he.le,hb⟩⟩


theorem Convergence.powers (h : Convergence l Q q) {p : ℝ} (hp : 1 ≤ p) :
    MovingCut.RayLimit l (Ioi 0) p
      (fun i ξ => cutShear (Q i ξ).G) (fun ξ => cutShear (q ξ).G) := by
  intro e he
  have hp' : 0 < p := by linarith
  have hh : 0 < (e/2)^p⁻¹ := by positivity
  filter_upwards [h.approx,h.Y hh] with i hi hy ξ
  obtain ⟨hj,hb⟩ := Ray.power_bound (hi.regular ξ) (h.limit.regular ξ)
    (((hi.shear_cont ξ).sub (h.limit.shear_cont ξ)).norm) (hy ξ) hp
  rw [Real.rpow_inv_rpow (by positivity) hp'.ne'] at hb
  exact ⟨hj,hb.trans_lt (half_lt_self he)⟩

theorem Convergence.distance_limit [Nonempty D] (h : Convergence l Q q) :
    (∀ᶠ i in l, Finite (Q i) q) ∧ Tendsto (fun i => distance (Q i) q) l (𝓝 0) := by
  constructor
  · filter_upwards [h.physical zero_lt_one,h.quadratic zero_lt_one] with i hp he
    refine ⟨⟨1,forall_mem_range.mpr (fun p => (hp p).1.le)⟩,
      ⟨1,forall_mem_range.mpr (fun p => (hp p).2.1.le)⟩,
      ⟨1,forall_mem_range.mpr (fun p => (hp p).2.2.le)⟩,
      ⟨1,forall_mem_range.mpr (fun ξ => (he ξ).2)⟩,fun ξ => (he ξ).1⟩
  rw [Metric.tendsto_nhds]
  intro e he
  have hd : 0 < e/5 := by positivity
  filter_upwards [h.physical hd,h.quadratic hd] with i ht hs
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (distance_nonneg _ _)]
  have hv : distance (Q i) q ≤ e/5 + e/5 + e/5 + e/5 :=
    add_le_add (add_le_add (add_le_add (ciSup_le fun p => (ht p).1.le)
      (ciSup_le fun p => (ht p).2.1.le)) (ciSup_le fun p => (ht p).2.2.le))
      (ciSup_le fun ξ => (hs ξ).2)
  exact hv.trans_lt (by linarith)


/-- The two slopes are the actual asymptotic derivatives, also for
approximants whose tails are reached at different affine parameters. -/
theorem Convergence.slopes (h : Convergence l Q q) :
    (∀ ξ, Tendsto (deriv (area ∘ (q ξ).G)) atTop (𝓝 ((q ξ).F 1))) ∧
    (∀ᶠ i in l, ∀ ξ, Tendsto (deriv (area ∘ (Q i ξ).G)) atTop (𝓝 ((Q i ξ).F 1))) ∧
    (∀ e > (0:ℝ), ∀ᶠ i in l, ∀ ξ, |(Q i ξ).F 1 - (q ξ).F 1| < e) := by
  refine ⟨fun ξ => (h.limit.regular ξ).slopeAtTop (h.limit.cont ξ),
    h.approx.mono (fun _ hi ξ => (hi.regular ξ).slopeAtTop (hi.cont ξ)),?_⟩
  intro e he
  have hc : Continuous (fun p : CutJet => p.2.1.1) := continuous_snd.fst.fst
  filter_upwards [h.uniform hc he] with i hi ξ
  exact hi ξ 1 (by simp)

/-- A common lower bound follows from the *reference*'s positive
asymptotic factor and the vacuum equations off one cut on each ray. -/
theorem Convergence.lower [Nonempty D] (h : Convergence l Q q)
    (hv : ∀ ξ, ∃ c : ℝ, ∀ s, 0 < s → s ≠ c → (q ξ).VacuumAt s) :
    ∃ m : ℝ, 0 < m ∧
      (∀ ξ, m ≤ (q ξ).F 1 ∧ ∀ s, 0 < s → m ≤ deriv (area ∘ (q ξ).G) s) ∧
      ∀ᶠ i in l, ∀ ξ, m ≤ (Q i ξ).F 1 ∧ ∀ s, 0 < s → m ≤ deriv (area ∘ (Q i ξ).G) s := by
  have hc : Continuous (fun ξ => (q ξ).F 1) := by
    have hh : Continuous (fun p : CutJet => p.2.1.1) := continuous_snd.fst.fst
    exact hh.comp (h.limit.continuous.comp_continuous
      (continuous_id.prodMk (continuous_const (y := (1:ℝ)))) (fun ξ => mem_cyl ξ (by simp)))
  obtain ⟨x,_,hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  let m := (q x).F 1 / 2
  have hp := h.limit.positive x 1 (by simp)
  have hm : 0 < m := half_pos hp
  have hl (ξ : D) : 2*m ≤ (q ξ).F 1 := by
    unfold m
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact hmin (mem_univ ξ)
  have hs (ξ : D) (s : ℝ) (hpos : 0 < s) : 2*m ≤ deriv (area ∘ (q ξ).G) s := by
    obtain ⟨c,hv'⟩ := hv ξ
    exact (hl ξ).trans ((h.limit.regular ξ).lower_slope (h.limit.cont ξ) hv' hpos)
  refine ⟨m,hm,fun ξ => ⟨by linarith [hl ξ],fun s hpos => by linarith [hs ξ s hpos]⟩,?_⟩
  filter_upwards [h.physical hm,h.slopes.2.2 m hm] with i h1 h2 ξ
  refine ⟨by linarith [hl ξ,(abs_lt.mp (h2 ξ)).1],?_⟩
  intro s hpos
  have hh := (h1 (ξ,⟨s,hpos.le⟩)).2.2
  simp only [speedError,Ray.velocity,ite_eq_right hpos.ne'] at hh
  linarith [(abs_lt.mp hh).1, hs ξ s hpos]

end Vacuum.Optical
