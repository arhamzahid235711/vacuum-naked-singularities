module

public import Vacuum.Fixed.LowPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# High frequencies of regular divided differences

Subtract the exact low polynomial before applying the unweighted
Hardy estimate. This gives control of every tail by the same tail
of the Laplacian, without treating the Legendre modes as a
pointwise unconditional basis.
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal.Change

def mass (f : ℝ → ℝ) (i : ℕ) := moment f (2*i)^2

structure Hardy (T : (ℝ → ℝ) → ℝ → ℝ) : Prop where
  smooth : ∀ {f}, Test f → Test (T f)
  sub : ∀ {f g}, Test f → Test g → T (fun t => f t-g t) = fun t => T f t-T g t
  triangle : ∀ {f n}, Test f → DegreeLE n f → DegreeLE n (T f)
  energy : ∀ {f}, Test f → pair (T f) (T f) ≤ 16*pair (radialLaplace f) (radialLaplace f)

variable {f : ℝ → ℝ} {T : (ℝ → ℝ) → ℝ → ℝ}

theorem D_hardy : Hardy D := by
  refine ⟨fun h => h.derivative,fun h j => h.D_sub j,
    fun h p => p.D_le h,fun {f} h => ?_⟩
  exact h.D_energy.trans (mul_le_mul_of_nonneg_right (by norm_num) (pair_nonneg _))

theorem equator_hardy : Hardy equator := by
  refine ⟨fun h => h.equator_test,fun h j => h.equator_sub j,
    fun _ p => p.equator_le,fun {f} h => ?_⟩
  linarith only [h.equator_energy,h.D_energy]

theorem pole_hardy : Hardy pole := by
  refine ⟨fun h => h.pole_test,fun h j => h.pole_sub j,
    fun _ p => p.pole_le,fun {f} h => ?_⟩
  linarith only [h.pole_energy,h.D_energy]

theorem Test.lap (h : Test f) : Test (radialLaplace f) :=
  ⟨(smooth_laplace h.smooth).1,(smooth_laplace h.smooth).2.invariant h.even⟩

theorem Test.mass_sum (h : Test f) : HasSum (mass f) (pair f f) :=
  even_sum h.smooth.continuous.continuousOn (moment_odd h.even)

theorem Test.mass_tail (h : Test f) (n : ℕ) :
    (∑ i ∈ Finset.range n, mass f i) + tail (mass f) n = pair f f :=
  (h.mass_sum.summable.sum_add_tsum_nat_add n).trans h.mass_sum.tsum_eq

theorem Test.subtracted (h : Test f) (n : ℕ) :
    pair (radialLaplace (fun t => f t-sumModes f (Finset.range n) t))
      (radialLaplace (fun t => f t-sumModes f (Finset.range n) t)) =
      tail (mass (radialLaplace f)) n := by
  let p := sumModes f (Finset.range n)
  have hp : Test p := smooth_modes _ _
  have hr := h.sub hp
  have hm (i) : mass (radialLaplace (fun t => f t-p t)) i =
      if i < n then 0 else mass (radialLaplace f) i := by
    rw [mass,mass,(smooth_laplace hr.smooth).2.moment_eq,
      (smooth_laplace h.smooth).2.moment_eq,moment_sub h.smooth.continuous.continuousOn
        hp.smooth.continuous.continuousOn]
    simp only [p,moment_modes,Finset.mem_range]
    split <;> simp
  rw [← hr.lap.mass_tail n,Finset.sum_eq_zero (fun i hi => (hm i).trans
    (ite_eq_left (Finset.mem_range.mp hi))),zero_add]
  exact tsum_congr fun i => (hm (i+n)).trans (ite_eq_right (by omega))

theorem Hardy.tail_bound (h : Hardy T) (hf : Test f) (n : ℕ) :
    tail (mass (T f)) n ≤ 16*tail (mass (radialLaplace f)) n := by
  cases n with
  | zero => simpa [tail, (h.smooth hf).mass_sum.tsum_eq,hf.lap.mass_sum.tsum_eq] using
      h.energy hf
  | succ n =>
    let p := sumModes f (Finset.range (n+1))
    have hp : Test p := smooth_modes _ _
    have hr := hf.sub hp
    have hs := h.smooth hr
    have he : tail (mass (T f)) (n+1) = tail (mass (T (fun t => f t-p t))) (n+1) := by
      rw [h.sub hf hp]
      apply tsum_congr
      intro i
      rw [mass,mass,moment_sub (h.smooth hf).smooth.continuous.continuousOn
        (h.smooth hp).smooth.continuous.continuousOn,
        (h.triangle hp (low_degree f n)).vanish (by omega),sub_zero]
    rw [he,← hf.subtracted (n+1)]
    exact le_trans ((le_add_of_nonneg_left (Finset.sum_nonneg
      (fun _ _ => sq_nonneg _))).trans_eq (hs.mass_tail (n+1))) (h.energy hr)

end Vacuum.Fixed.Zonal.Change
