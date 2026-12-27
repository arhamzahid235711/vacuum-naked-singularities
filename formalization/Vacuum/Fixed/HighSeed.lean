module

public import Vacuum.Fixed.Quadrupole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The axial target cannot have finite harmonic support

On a neighborhood of a pole the first curl is a linear polynomial
in height. A finite expansion matching that germ would vanish at
the equator, where the normalization gives value one. The high
part of the second curl is therefore nonzero beyond every cutoff.
-/

@[expose] public section
noncomputable section
open Set Polynomial Filter Topology
namespace Vacuum.Fixed.Zonal
open Meridian

theorem finite_series {v : Coeff} (m l : ℕ) (h : ∀ i, l < i → v i = 0) :
    ∃ p : ℝ[X], ∀ t, series m 0 v t = p.eval t := by
  let s := Finset.range (l+1)
  refine ⟨∑ i ∈ s, C (unweight m v i * (size (2*i))⁻¹) * leg (2*i),?_⟩
  intro t
  rw [series,tsum_eq_sum (s := s),eval_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [eval_C_mul,term,dmode_zero,mode,wave,mul_assoc]
  intro i hi
  have hn : l < i := by simp [s] at hi; omega
  rw [term,unweight_apply,h i hn,mul_zero,zero_mul]

namespace Cutoff
variable {a : ℝ → ℝ} (h : Cutoff a)
include h

theorem equatorial_curl : (seed a).A 0 = 1 := by
  rw [Twist.A,h.normalization,h.equator]
  ring

theorem pole_linear :
    ∃ b < 1, 0 ≤ b ∧ ∀ t ∈ Ioo b 1, (seed a).A t = (-2*beta a 1)*t := by
  have hz : ∀ᶠ t in 𝓝 (1:ℝ), a t = 0 := h.poles _ (by norm_num [R])
  obtain ⟨ε,hε,h₀⟩ := Metric.eventually_nhds_iff.mp hz
  let b := max (1-ε) 0
  have h₁ : ∀ t ∈ Ioo b 1, a t = 0 := by
    intro t ht
    apply h₀
    rw [Real.dist_eq,abs_lt]
    have hh : 1-ε < t := lt_of_le_of_lt (le_max_left _ _) ht.1
    constructor <;> linarith [ht.2]
  refine ⟨b,max_lt (by linarith) zero_lt_one,le_max_right _ _,?_⟩
  intro t ht
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (beta a) (integrand a) ht.2
    h.beta_smooth.continuous.continuousOn (fun s _ => h.derivative s)
  have ha := h₁ s ⟨ht.1.trans hs.1,hs.2⟩
  rw [integrand,ha,zero_div,eq_div_iff (sub_ne_zero.mpr ht.2.ne'),zero_mul] at he
  have he' := sub_eq_zero.mp he.symm
  rw [Twist.A,h.normalization,h₁ t ht]
  change 0 - 2*t*beta a t = _
  rw [he']
  ring

theorem not_polynomial (p : ℝ[X]) :
    ¬ EqOn (seed a).A (fun t => p.eval t) heights := by
  intro hp
  obtain ⟨b,hb,hb₀,hb₁⟩ := h.pole_linear
  have he : p = C (-2*beta a 1)*X := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Ioo_infinite hb).mono ?_
    intro t ht
    change p.eval t = _
    have hm : t ∈ heights := ⟨by linarith [ht.1],ht.2.le⟩
    exact (hp hm).symm.trans ((hb₁ t ht).trans (by rw [eval_C_mul,eval_X]))
  have hh := hp (show (0:ℝ) ∈ heights by norm_num [heights])
  rw [h.equatorial_curl,he] at hh
  norm_num at hh

theorem infinite_first (l : ℕ) :
    ∃ i, l < 2*i ∧ moment (seed a).A (2*i) ≠ 0 := by
  by_contra! hf
  obtain ⟨v,hv⟩ := h.target 7
  obtain ⟨p,hp⟩ := finite_series (v := addMeanZero v) (7+2) l (by
    intro i hi
    rw [hv.curl.coordinate,hf i (by omega),mul_zero])
  have he := hv.curl.recover (by decide) hv.regular.a_cont (hv.regular.even hv.odd).1
  exact h.not_polynomial p (fun t ht => (he ht).trans (hp t))

theorem infinite_second (l : ℕ) :
    ∃ i, l < 2*i ∧ moment (seed a).B (2*i) ≠ 0 := by
  obtain ⟨i,hi,ha⟩ := h.infinite_first l
  refine ⟨i,hi,?_⟩
  have hr : (seed a).Regular := smooth_regular h.beta_smooth
  rw [hr.multiplier,level_even]
  exact mul_ne_zero (shift_ne i) ha

theorem high_target {k : ℕ} {v : Coeff} (hv : Target k v (seed a)) (n : ℕ) :
    high (n+1) (roundB v) ≠ 0 := by
  intro he
  obtain ⟨i,hi,hb⟩ := h.infinite_second (2*n)
  have hc : high (n+1) (roundB v) i = 0 := by rw [he]; rfl
  rw [high_apply,ite_eq_right (by omega : ¬i < n+1),
    (hv.regular.roundB_represents hv.curl).coordinate] at hc
  exact (mul_ne_zero (pow_pos (freq_pos _) _).ne' hb) hc

end Cutoff
end Vacuum.Fixed.Zonal
