module

public import Vacuum.Global.FlowBox
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Normed.Operator.Basic
import SpernerBrouwer.Convex

/-!
# Covering the candidate first exit

The finite-dimensional fixed-point input is Dingchuan Zheng's
SpernerBrouwer.Convex, used in the proof only. Its compact-convex
specialization is applied to a ball in the supremum norm.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace Vacuum.Global

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quantitative surjectivity at the centre of a perturbed linear map.
This is the only use of the fixed-point theorem. -/
theorem cube_covers (B : (ι → ℝ) ≃L[ℝ] E) {q : E} {s : ℝ} (hs : 0 < s)
    {f : (ι → ℝ) → E} (hf : ContinuousOn f (timeCube ι))
    (hb : ∀ z ∈ timeCube ι, ‖B.symm.toContinuousLinearMap‖ * ‖f z - q - s • B z‖ ≤ s * (1/4)) :
    ∃ z ∈ timeCube ι, f z = q := by
  let g (z : ι → ℝ) := (-s⁻¹) • B.symm (f z - q - s • B z)
  have hg : ContinuousOn g (timeCube ι) :=
    (B.symm.continuous.comp_continuousOn
      ((hf.sub (continuousOn_const (c := q))).sub (B.continuous.continuousOn.const_smul s))).const_smul (-s⁻¹)
  have hmaps : MapsTo g (timeCube ι) (timeCube ι) := by
    intro z hz
    change g z ∈ closedBall (0 : ι → ℝ) (1/4)
    rw [mem_closedBall, dist_zero_right]
    dsimp [g]
    rw [norm_smul, norm_neg, norm_inv, Real.norm_eq_abs, abs_of_pos hs]
    apply (inv_mul_le_iff₀ hs).mpr
    exact (B.symm.toContinuousLinearMap.le_opNorm _).trans (hb z hz)
  have hc : Convex ℝ (timeCube ι) := convex_closedBall _ _
  have hn : (timeCube ι).Nonempty := ⟨0, mem_closedBall_self (by norm_num)⟩
  have hk : IsCompact (timeCube ι) := isCompact_closedBall _ _
  obtain ⟨z, hz, hgfix⟩ := SpernerBrouwer.exists_fixedPoint_of_mapsTo_isCompact
    hc hn hk (Subset.refl _) hg hmaps
  refine ⟨z, hz, ?_⟩
  have he := congrArg (fun u => s • B u) hgfix
  change s • B ((-s⁻¹) • B.symm (f z - q - s • B z)) = s • B z at he
  rw [map_smul, B.apply_symm_apply, smul_smul, mul_neg, mul_inv_cancel₀ hs.ne',
      neg_one_smul] at he
  have hh : f z - q = 0 := by
    calc
      f z - q = s • B z - (-(f z - q - s • B z)) := by abel
      _ = 0 := sub_eq_zero.mpr he.symm
  exact sub_eq_zero.mp hh

/-- Sum of the linearized displacements for arbitrary column vectors
represented by a continuous linear equivalence. -/
theorem ChartFlows.model_all [DecidableEq ι] (B : (ι → ℝ) ≃L[ℝ] E)
    (s : ℝ) (z : ι → ℝ) :
    ChartFlows.model (fun i => B (Pi.single i 1)) s Finset.univ z =
      s • B 1 + s • B z := by
  have hrepr : ∑ i, (s * (1 + z i)) • (Pi.single i 1 : ι → ℝ) =
      s • (1 : ι → ℝ) + s • z := by
    ext j
    rw [Finset.sum_apply]
    simp [Pi.smul_apply, Pi.single_apply, mul_ite, mul_add]
  unfold ChartFlows.model
  simp only [← map_smul, ← map_sum, hrepr, map_add]


namespace ChartFlows
variable {X : Type*} [TopologicalSpace X] [T2Space X] [ProperSpace E] [DecidableEq ι]
  {e : OpenPartialHomeomorph X E} {q x₀ : X} {V : Set X} {R C ε δ M s : ℝ}
  {Z : ι → E → E} {F : ι → X → ℝ → X}

/-- A single sufficiently small launch already covers q. The hypothesis
on the launch error will follow from the tangent of the exiting curve. -/
theorem reaches (h : ChartFlows e q V R C Z F) (B : (ι → ℝ) ≃L[ℝ] E)
    (hq : q ∈ e.source) (hC : 0 ≤ C) (hR : closedBall (e q) R ⊆ e.target)
    (hM : 0 < M) (hs : 0 < s) (hδ : δ ≤ R) (hε : 0 < ε)
    (hW : ∀ i, ‖Z i (e q)‖ + 2 * ε < M)
    (hZ : ∀ y, ‖y - e q‖ < δ → ∀ i, ‖Z i y - Z i (e q)‖ ≤ ε)
    (h₀ : x₀ ∈ V) (hsrc : x₀ ∈ e.source)
    (hrange : ‖e x₀ - e q‖ + M * (2 * s) * ((Fintype.card ι : ℝ) + 1) < δ)
    (hacc : C * M ^ 2 * (2 * s) ≤ ε)
    (hcol : ∀ i, Z i (e q) = B (Pi.single i 1))
    (hlaunch : ‖e x₀ - e q + s • B 1‖ ≤ ε * s)
    (hsmall : ‖B.symm.toContinuousLinearMap‖ * (4 * (Fintype.card ι : ℝ) + 1) * ε ≤ 1/4) :
    q ∈ V := by
  obtain ⟨p, hp, hgood⟩ := h.concatenate hC hR hM hs hδ hε hW hZ h₀ hsrc
    hrange hacc Finset.univ
  have hpf := e.continuousOn.comp hp (fun z hz => (hgood z hz).2.1)
  have herr (z : ι → ℝ) (hz : z ∈ timeCube ι) :
      ‖B.symm.toContinuousLinearMap‖ * ‖(e ∘ p) z - e q - s • B z‖ ≤ s * (1/4) := by
    have happrox := (hgood z hz).2.2.2
    simp_rw [hcol, model_all, Finset.card_univ] at happrox
    have he : (e ∘ p) z - e q - s • B z =
        (e (p z) - (s • B 1 + s • B z) - e x₀) + (e x₀ - e q + s • B 1) := by
      rw [Function.comp_apply]
      abel
    rw [he]
    exact le_trans (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add happrox hlaunch)) (norm_nonneg _))
      (by linarith only [mul_le_mul_of_nonneg_left hsmall hs.le])
  obtain ⟨z,hz,hzq⟩ := cube_covers B hs hpf herr
  have hzp : p z = q := e.injOn (hgood z hz).2.1 hq hzq
  exact hzp ▸ (hgood z hz).1

/-- Choose all scale-independent constants, then take a sufficiently small
positive launch time. The curve is parametrized by its ordinary time, so
the starting point is γ(-s) and the tangent at time zero is the sum of
the prescribed velocities. -/
theorem no_first_exit (h : ChartFlows e q V R C Z F) (B : (ι → ℝ) ≃L[ℝ] E)
    (hq : q ∈ e.source) (hC : 0 ≤ C) (hR : 0 < R) (hball : closedBall (e q) R ⊆ e.target)
    (hc : ∀ i, ContinuousAt (Z i) (e q))
    (hcol : ∀ i, Z i (e q) = B (Pi.single i 1))
    (γ : ℝ → X) (hγ : γ 0 = q) (hct : ContinuousAt γ 0)
    (hprev : ∀ᶠ t in 𝓝[<] (0 : ℝ), γ t ∈ V)
    (hvel : HasDerivAt (e ∘ γ) (B 1) 0) :
    q ∈ V := by
  obtain ⟨ε, hε, hsmall⟩ : ∃ ε : ℝ, 0 < ε ∧
      ‖B.symm.toContinuousLinearMap‖ * (4 * (Fintype.card ι : ℝ) + 1) * ε ≤ 1/4 := by
    let A := ‖B.symm.toContinuousLinearMap‖ * (4 * (Fintype.card ι : ℝ) + 1)
    have hA : 0 ≤ A := by unfold A; positivity
    refine ⟨(1/4) / (A + 1), by positivity, ?_⟩
    change A * ((1/4) / (A + 1)) ≤ 1/4
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨M,hMmax⟩ := Finite.exists_le fun i => ‖Z i (e q)‖ + 2 * ε
  let L := |M| + 1
  have hL : 0 < L := by unfold L; positivity
  have hW : ∀ i, ‖Z i (e q)‖ + 2 * ε < L := by
    intro i
    unfold L
    linarith only [hMmax i, le_abs_self M]
  have hall : ∀ᶠ y in 𝓝 (e q), ‖y - e q‖ ≤ R ∧ ∀ i, ‖Z i y - Z i (e q)‖ ≤ ε := by
    apply Filter.Eventually.and
    · simpa [mem_closedBall, dist_eq_norm] using
        (show ∀ᶠ y in 𝓝 (e q), y ∈ closedBall (e q) R from closedBall_mem_nhds _ hR)
    apply eventually_all.mpr
    intro i
    simpa [mem_closedBall, dist_eq_norm] using
      ((hc i).tendsto.eventually (show ∀ᶠ u in 𝓝 (Z i (e q)), u ∈ closedBall (Z i (e q)) ε
        from closedBall_mem_nhds _ hε))
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hall
  let ρ := min R r
  have hρ : 0 < ρ := lt_min hR hr
  have hz : ∀ y, ‖y - e q‖ < ρ → ∀ i, ‖Z i y - Z i (e q)‖ ≤ ε := by
    intro y hy
    have hy' : y ∈ ball (e q) r := mem_ball.mpr
      (by rw [dist_eq_norm]; exact hy.trans_le (min_le_right _ _))
    exact (hb hy').2
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hs0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hneg : Tendsto (fun s : ℝ => -s) (𝓝[>] 0) (𝓝 0) := by simpa using hs0.neg
  have hneg' := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hneg
    (s := Iio (0 : ℝ)) (hpos.mono fun _ hs => neg_neg_of_pos hs)
  have hstart : ∀ᶠ s : ℝ in 𝓝[>] 0, γ (-s) ∈ e.source :=
    (hct.tendsto.comp hneg).eventually (e.open_source.mem_nhds (hγ.symm ▸ hq))
  have hlaunch : ∀ᶠ s : ℝ in 𝓝[>] 0, ‖e (γ (-s)) - e q + s • B 1‖ ≤ ε * s := by
    filter_upwards [hpos, hneg.eventually (hvel.isLittleO.bound hε)] with s hs hbound
    simpa [Function.comp_def, hγ, neg_smul, Real.norm_eq_abs, abs_of_pos hs] using hbound
  have hdist : Tendsto (fun s : ℝ =>
      ‖e (γ (-s)) - e q‖ + L * (2 * s) * ((Fintype.card ι : ℝ) + 1)) (𝓝[>] 0) (𝓝 0) := by
    have hm := (hvel.continuousAt.tendsto.comp hneg).sub (tendsto_const_nhds (x := e q))
    simpa [Function.comp_def, hγ] using hm.norm.add
      (((hs0.const_mul 2).const_mul L).mul_const ((Fintype.card ι : ℝ) + 1))
  have hac : Tendsto (fun s : ℝ => C * L ^ 2 * (2 * s)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hs0.const_mul 2).const_mul (C * L ^ 2)
  obtain ⟨s, hs, h₀, hs₀, hrange, hacc, hll⟩ := (hpos.and ((hneg'.eventually hprev).and
    (hstart.and ((hdist.eventually (eventually_lt_nhds hρ)).and
      ((hac.eventually (eventually_lt_nhds hε)).and hlaunch))))).exists
  exact h.reaches B hq hC hball hL hs (min_le_left _ _) hε hW hz h₀ hs₀ hrange
    hacc.le hcol hll hsmall

end ChartFlows
end Vacuum.Global
