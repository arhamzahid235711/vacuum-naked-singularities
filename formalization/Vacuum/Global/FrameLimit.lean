module

public import Vacuum.Global.FrameControl
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Exact parallel equation from vanishing defects (MS-R2)

The approximate maps may be defined separately at each small
positive scale. We use Cauchy convergence along the scale filter,
then differentiate the limit on the interior of the source ball.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace Vacuum.Global

/-- The coframe equation on a neighborhood of z with value I at z. -/
structure ParallelFrame (G : R4 → Symbol4) (z : R4) (Q : R4 → End4) : Prop where
  anchor : Q z = ContinuousLinearMap.id ℝ R4
  eqn : ∀ᶠ x in 𝓝 z, HasFDerivAt Q (parallelRhs (Q x) (G x)) x

namespace FrameBall

variable {ι : Type*} {l : Filter ι} [NeBot l]
  {G : R4 → Symbol4} {z x : R4} {r M : ℝ} {δ : ι → ℝ} {P : ι → R4 → End4}
  (h : FrameBall G z r M) (hd : Tendsto δ l (𝓝 0))
  (hp : ∀ᶠ t in l, ApproxFrame G z (closedBall z r) (P t) (δ t))
include h hd hp

theorem converges (hx : x ∈ closedBall z r) :
    Tendsto (fun t => P t x) l (𝓝 (limUnder l fun t => P t x)) := by
  apply tendsto_nhds_limUnder
  refine cauchy_map_iff_exists_tendsto.mp (cauchy_map_iff.mpr
    ⟨inferInstance,uniformity_basis_dist.tendsto_right_iff.mpr ?_⟩)
  intro ε hε
  have hl : Tendsto (fun uv : ι × ι => 2*r*(δ uv.1+δ uv.2)) (l ×ˢ l) (𝓝 0) := by
    simpa only [Function.comp_apply,add_zero,mul_zero] using
      ((hd.comp (tendsto_fst (f := l) (g := l))).add (hd.comp tendsto_snd)).const_mul (2*r)
  filter_upwards [hp.prod_mk hp,hl.eventually (eventually_lt_nhds hε)] with uv hc hδ
  change dist (P uv.1 x) (P uv.2 x) < ε
  rw [dist_eq_norm]
  exact (h.control hc.1 hc.2 hx).trans_lt hδ

theorem difference {s : ι} (hs : ApproxFrame G z (closedBall z r) (P s) (δ s))
    (hx : x ∈ closedBall z r) :
    ‖P s x - limUnder l (fun t => P t x)‖ ≤ 2*r*δ s := by
  have hl := h.converges hd hp hx
  have hr : Tendsto (fun t => 2*r*(δ s+δ t)) l (𝓝 (2*r*δ s)) := by
    simpa only [add_zero] using (hd.const_add (δ s)).const_mul (2*r)
  exact le_of_tendsto_of_tendsto (hl.const_sub (P s x)).norm hr
    (hp.mono fun _ ht => h.control hs ht hx)

theorem derivative_limit {y : R4} (hy : closedBall z r ∈ 𝓝 y) :
    let Q := fun x => limUnder l (fun t => P t x)
    TendstoUniformlyOnFilter (fun t => fderiv ℝ (P t))
      (fun x => parallelRhs (Q x) (G x)) l (𝓝 y) := by
  intro Q
  refine (Metric.tendstoUniformlyOnFilter_iff (α := Symbol4)).mpr ?_
  intro ε hε
  have hl : Tendsto (fun t => δ t + 2*r*δ t*M) l (𝓝 0) := by
    simpa only [mul_zero,zero_mul,add_zero] using hd.add ((hd.const_mul (2*r)).mul_const M)
  filter_upwards [(hp.and (hl.eventually (eventually_lt_nhds hε))).prod_mk
    (eventually_mem_set.mpr hy)] with tx htx
  obtain ⟨⟨ht,hδ⟩,hx⟩ := htx
  rw [dist_comm]
  refine lt_of_le_of_lt ((dist_eq_norm (fderiv ℝ (P tx.1) tx.2)
    (parallelRhs (Q tx.2) (G tx.2))).le.trans ?_) hδ
  have hb := h.difference hd hp ht hx
  have hc : 0 ≤ 2*r*δ tx.1 := (norm_nonneg _).trans hb
  refine (norm_sub_le_norm_sub_add_norm_sub _ (parallelRhs (P tx.1 tx.2) (G tx.2)) _).trans
    (add_le_add (ht.residual _ hx) ?_)
  exact (parallelRhs_diff _ _ _).trans
    (mul_le_mul hb (h.size _ hx) (norm_nonneg (G tx.2)) hc)

theorem exact_frame : ∃ Q, ParallelFrame G z Q := by
  let Q (x : R4) := limUnder l (fun t => P t x)
  have hz := closedBall_mem_nhds z h.radius
  refine ⟨Q,?_,?_⟩
  · have hl : Tendsto (fun t => P t z) l (𝓝 (ContinuousLinearMap.id ℝ R4)) :=
      tendsto_const_nhds.congr' (hp.mono fun _ ht => ht.anchor.symm)
    exact tendsto_nhds_unique (h.converges hd hp (mem_of_mem_nhds hz)) hl
  filter_upwards [eventually_eventually_nhds.mpr (eventually_mem_set.mpr hz)] with y hy
  exact hasFDerivAt_of_tendstoUniformlyOnFilter (f := P) (h.derivative_limit hd hp hy)
    ((hp.prod_mk hy).mono fun _ ht => ht.1.reg _ ht.2) (hy.mono fun _ hx => h.converges hd hp hx)

end FrameBall
end Vacuum.Global
