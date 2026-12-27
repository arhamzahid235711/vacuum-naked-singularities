module

public import Vacuum.Optical.Convergence
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-!
# The scalar null constraint on a one-sided cone

An open vacuum realization implies the scalar equation. The converse
is unnecessary for the slope estimate. In particular the boundary
metric of a one-sided development supplies its own shear and area.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Matrix.Norms.Frobenius
namespace Vacuum.Optical
open Geometry

namespace Ray

variable {q : Ray} {s c : ℝ}

/-- Equation (MS.1) at a regular positive affine parameter, with both
the shear and area computed from the marked cut metric. -/
def ConstraintAt (q : Ray) (s : ℝ) : Prop :=
  let S := cutShear q.G s
  let φ := area ∘ q.G
  HasDerivAt (deriv φ) (-(1/2 : ℝ) * (S * S).trace * φ s) s

theorem VacuumAt.constraint (h : q.VacuumAt s) : q.ConstraintAt s := by
  obtain ⟨M,σ,k,a,r,hv,hr,hc,he⟩ := h
  let G := M.cut σ a ∘ r
  have hd : sdiff (conformal ∘ q.G) s = sdiff (conformal ∘ G) s := by
    ext i j
    exact ((he.fun_comp conformal).fun_comp (fun m : Screen => m i j)).deriv_eq
  have hs : cutShear q.G s = cutShear G s := by
    rw [cutShear,cutShear,hd,he.self_of_nhds]
  obtain ⟨_,_,_,_,hdd,_⟩ := M.vacuum_optics hv hr hc
  unfold ConstraintAt
  dsimp only [Function.comp_apply]
  rw [hs,he.self_of_nhds]
  exact hdd.congr_of_eventuallyEq (he.fun_comp area).deriv

/-- The derivative of the physical cut, reconstructed from the two
compactified factors. This also works at the exceptional cut. -/
theorem Regular.cut_derivative (h : q.Regular) (hs : 0 < s) :
    HasScreenDerivAt q.G (sdiff q.G s) s := by
  have hd := (parameter_change (h.first _ (compact_mem hs)) hs).smul
    ((h.area_deriv hs).pow 2)
  have he : q.G =ᶠ[𝓝 s] fun t => ((area ∘ q.G) t)^2 • (q.C ∘ compact) t := by
    filter_upwards [lt_mem_nhds hs] with t ht
    have hp : 0 < area (q.G t) := (h.factor t ht).symm ▸
      mul_pos ht (h.positive _ (compact_mem ht))
    simp only [Function.comp_apply, ← h.shape t ht, conformal]
    exact (smul_inv_smul₀ (pow_ne_zero 2 hp.ne') _).symm
  have hg := hd.congr he
  rw [hg.sdiff_eq]
  exact hg

/-- Symmetry holds in a neighborhood, hence also for the derivative.
Self-adjointness refers to the cut metric, not the round frame. -/
theorem Regular.energy_nonneg (h : q.Regular)
    (hp : ∀ t, 0 < t → (q.G t).PosDef) (hs : 0 < s) :
    0 ≤ (cutShear q.G s * cutShear q.G s).trace := by
  have hg (t) (ht : 0 < t) : (q.G t).transpose = q.G t :=
    (Matrix.isHermitian_iff_isSymm.mp (hp t ht).isHermitian).eq
  have hd : (sdiff q.G s).transpose = sdiff q.G s := by
    ext i j
    have hh : (fun t => q.G t j i) =ᶠ[𝓝 s] (fun t => q.G t i j) := by
      filter_upwards [lt_mem_nhds hs] with t ht
      exact congrArg (fun M : Screen => M i j) (hg t ht)
    exact hh.deriv_eq
  let H := (1/2:ℝ) • sdiff q.G s
  have hH : H.transpose = H := by
    unfold H
    rw [Matrix.transpose_smul,hd]
  have hG : HasScreenDerivAt q.G ((2:ℝ) • H) s := by
    unfold H
    rw [smul_smul, show (2:ℝ)*(1/2) = 1 by norm_num, one_smul]
    exact h.cut_derivative hs
  have hdet := (hp s hs).det_pos
  rw [cutShear_eq hG hdet]
  exact shear_energy_nonneg (hg s hs) hdet (tf_selfadjoint (hg s hs) hH hdet.ne')
    (trace_tf _)

theorem Regular.decrease (h : q.Regular)
    (hp : ∀ t, 0 < t → (q.G t).PosDef) (hs : 0 < s) (hc : q.ConstraintAt s) :
    DifferentiableAt ℝ (deriv (area ∘ q.G)) s ∧ deriv (deriv (area ∘ q.G)) s ≤ 0 := by
  unfold ConstraintAt at hc
  dsimp only at hc
  refine ⟨hc.differentiableAt,?_⟩
  rw [hc.deriv]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (h.energy_nonneg hp hs))
    (area_pos (hp s hs).det_pos).le

theorem Regular.lower_constraint (h : q.Regular) (hj : ContinuousOn q.jet (Icc 0 1))
    (hp : ∀ t, 0 < t → (q.G t).PosDef) (hc : ∀ t, 0 < t → t ≠ c → q.ConstraintAt t)
    (hs : 0 < s) : q.F 1 ≤ deriv (area ∘ q.G) s := by
  have ha : ContinuousOn (deriv (area ∘ q.G)) (Ioi 0) :=
    ((CutJet.speed_cont.comp_continuousOn hj).comp
      (fun _ ht => (compact_deriv ht).continuousAt.continuousWithinAt)
      (fun _ ht => Ioo_subset_Icc_self (compact_mem ht))).congr
      (fun _ ht => (h.area_deriv ht).deriv)
  have hm := decreasing_across ha (fun t ht he => h.decrease hp ht (hc _ ht he))
  apply le_of_tendsto (h.slopeAtTop hj)
  filter_upwards [eventually_ge_atTop s] with t ht using hm hs (hs.trans_le ht) ht

end Ray

variable {ι D : Type*} [TopologicalSpace D] [CompactSpace D] [Nonempty D]
    {l : Filter ι} {Q : ι → D → Ray} {q : D → Ray}

/-- A single compactness and convergence argument bounds the speed
uniformly across both regular sides and the moving cut itself. -/
theorem Convergence.lower_constraint (h : Convergence l Q q)
    (hp : ∀ ξ t, 0 < t → ((q ξ).G t).PosDef)
    (hc : ∀ ξ, ∃ b : ℝ, ∀ s, 0 < s → s ≠ b → (q ξ).ConstraintAt s) :
    ∃ m : ℝ, 0 < m ∧
      (∀ ξ, m ≤ (q ξ).F 1 ∧ ∀ s, 0 < s → m ≤ deriv (area ∘ (q ξ).G) s) ∧
      ∀ᶠ i in l, ∀ ξ, m ≤ (Q i ξ).F 1 ∧ ∀ s, 0 < s → m ≤ deriv (area ∘ (Q i ξ).G) s := by
  have ht : Continuous (fun ξ => (q ξ).F 1) := by
    have hF : Continuous (fun p : CutJet => p.2.1.1) := continuous_snd.fst.fst
    exact hF.comp (h.limit.continuous.comp_continuous
      (continuous_id.prodMk (continuous_const (y := (1:ℝ)))) (fun ξ => mem_cyl ξ (by simp)))
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty ht.continuousOn
  let m := (q x).F 1 / 2
  have hm : 0 < m := half_pos (h.limit.positive x 1 (by simp))
  have hl (ξ : D) : 2*m ≤ (q ξ).F 1 := by
    unfold m
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact hx (mem_univ ξ)
  have hs (ξ : D) (s : ℝ) (hpos : 0 < s) : 2*m ≤ deriv (area ∘ (q ξ).G) s := by
    obtain ⟨_,hc'⟩ := hc ξ
    exact (hl ξ).trans ((h.limit.regular ξ).lower_constraint (h.limit.cont ξ) (hp ξ) hc' hpos)
  refine ⟨m,hm,fun ξ => ⟨by linarith [hl ξ],fun s hpos => by linarith [hs ξ s hpos]⟩,?_⟩
  filter_upwards [h.physical hm,h.slopes.2.2 m hm] with i h1 h2 ξ
  refine ⟨by linarith [hl ξ,(abs_lt.mp (h2 ξ)).1],?_⟩
  intro s hpos
  have hh := (h1 (ξ,⟨s,hpos.le⟩)).2.2
  simp only [speedError,Ray.velocity,ite_eq_right hpos.ne'] at hh
  linarith [(abs_lt.mp hh).1, hs ξ s hpos]

end Vacuum.Optical
