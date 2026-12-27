module

public import Vacuum.Fixed.Residual
public import Vacuum.Fixed.Cut
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parseval on the even axial subspace

The approximation argument uses all finite sets ordered by inclusion.
The odd coordinates are discarded only after proving that they vanish
for the given field.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Real
namespace Vacuum.Fixed.Zonal
variable {f : ℝ → ℝ}

theorem parseval (hf : ContinuousOn f heights) :
    HasSum (fun n => moment f n ^ 2) (pair f f) := by
  change Tendsto (fun s : Finset ℕ => ∑ n ∈ s, moment f n ^ 2) atTop (𝓝 (pair f f))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let d := Real.sqrt (ε / (8*π))
  have hd : 0 < d := by unfold d; positivity
  have hs : 4*π*d^2 < ε := by
    rw [show d^2 = ε / (8*π) from Real.sq_sqrt (by positivity)]
    have hh : 4*π*(ε/(8*π)) = ε/2 := by field_simp; ring
    rw [hh]
    linarith
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn _ _ f hf d hd
  obtain ⟨s,hs'⟩ := finite_support q
  filter_upwards [eventually_ge_atTop s] with t ht
  obtain ⟨r,hr⟩ := residual hf t
  have hz := hs' r hr.cont (fun n hn => by rw [hr.moments,ite_eq_left (ht hn)])
  have hB : pair r r < ε := by
    refine (hr.best hf q.continuous.continuousOn hz).trans_lt
      ((pair_small (show ContinuousOn (fun t => f t - q.eval t) heights from
        hf.sub q.continuous.continuousOn) ?_).trans_lt hs)
    intro x hx
    rw [abs_sub_comm]
    exact (hq x hx).le
  rw [Real.dist_eq, ← hr.dist,abs_sub_comm, add_sub_cancel_right,abs_of_nonneg (pair_nonneg _)]
  exact hB

theorem even_sum (hf : ContinuousOn f heights)
    (ho : ∀ n, moment f (2*n+1) = 0) :
    HasSum (fun n => moment f (2*n) ^ 2) (pair f f) := by
  have hi : Function.Injective (fun n : ℕ => 2*n) := fun _ _ h => by dsimp only at h; omega
  refine (hi.hasSum_iff (f := fun n => moment f n ^ 2) ?_).mpr (parseval hf)
  intro n hn
  have hodd : n = 2*(n/2)+1 := by
    have h : n ≠ 2*(n/2) := fun he => hn ⟨n/2,he.symm⟩
    omega
  rw [hodd,ho]
  norm_num

theorem bessel_even (hf : ContinuousOn f heights) :
    (∑' n, moment f (2*n) ^ 2) ≤ pair f f := by
  have hi : Function.Injective (fun n : ℕ => 2*n) := fun _ _ h => by dsimp only at h; omega
  have ha := (parseval hf).summable
  rw [← (parseval hf).tsum_eq]
  exact Summable.tsum_le_tsum_of_inj _ hi (fun _ _ => sq_nonneg _)
    (fun _ => le_rfl) (ha.comp_injective hi) ha

theorem norm_sum (u : Coeff) : HasSum (fun n => (u n)^2) (‖u‖^2) := by
  have h := lp.hasSum_norm (by norm_num) u
  simpa [Real.norm_eq_abs, sq_abs] using h

theorem even_norm (hf : ContinuousOn f heights) (ho : ∀ n, moment f (2*n+1) = 0)
    {u : Coeff} (hu : ∀ i, u i = moment f (2*i)) :
    ‖u‖^2 = pair f f := by
  have h := norm_sum u
  simp_rw [hu] at h
  exact h.unique (even_sum hf ho)

theorem norm_bound (hf : ContinuousOn f heights)
    {u : Coeff} (hu : ∀ i, u i = moment f (2*i)) :
    ‖u‖^2 ≤ pair f f := by
  have h := norm_sum u
  simp_rw [hu] at h
  rw [← h.tsum_eq]
  exact bessel_even hf

theorem even_unique (hf : ContinuousOn f heights) (hs : ∀ x, |x| ≤ 1 → f (-x) = f x)
    (hz : ∀ i, moment f (2*i) = 0) : ∀ x ∈ heights, f x = 0 := by
  have h := even_sum hf (moment_odd hs)
  simp_rw [hz] at h
  apply pair_eq_zero hf
  simpa using h.tsum_eq.symm

end Vacuum.Fixed.Zonal
