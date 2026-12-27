module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Scalar implications in the multiscale paper. No construction of a metric,
existence of null geodesics or estimate on a solution is assumed as an axiom.
Each analytic result below states its exact inputs separately.
-/
namespace Vacuum.OpticalEnd
open Set Filter MeasureTheory Topology

noncomputable section

/-- MS-5f and MS-5g. Let r measure *remaining unphysical affine time*.
The integral from r = δ up to r = R is the elapsed physical time up to
a fixed multiplicative constant. The factor need not have a simple zero. -/
theorem affine_lower_bound (Ω : ℝ → ℝ) (K R δ : ℝ)
    (hδ : 0 < δ) (hδR : δ ≤ R)
    (hc : ContinuousOn Ω (Ioc 0 R))
    (hΩ : ∀ r ∈ Ioc 0 R, 0 < Ω r ∧ Ω r ≤ K * r) :
    (K ^ 2)⁻¹ * (δ⁻¹ - R⁻¹) ≤ ∫ r in δ..R, ((Ω r)^2)⁻¹ := by
  have sub : uIcc δ R ⊆ Ioc (0 : ℝ) R := by
    rw [uIcc_of_le hδR]
    exact fun _ h => ⟨lt_of_lt_of_le hδ h.1, h.2⟩
  have nz : ∀ r ∈ uIcc δ R, r ≠ 0 :=
    fun _ h => (sub h).1.ne'
  have h1 : ContinuousOn (fun r : ℝ => (r ^ 2)⁻¹) (uIcc δ R) :=
    (continuousOn_id.pow 2).inv₀ fun r h => pow_ne_zero 2 (nz r h)
  have h2 : ContinuousOn (fun r : ℝ => ((Ω r)^2)⁻¹) (uIcc δ R) :=
    ((hc.mono sub).pow 2).inv₀ fun r h => pow_ne_zero 2 (hΩ r (sub h)).1.ne'
  have hi : (∫ r in δ..R, (r ^ 2)⁻¹) = δ⁻¹ - R⁻¹ := by
    have hi' := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := δ) (b := R) (f := fun r : ℝ => -r⁻¹)
      (f' := fun r : ℝ => (r ^ 2)⁻¹)
      (fun r hr => by simpa [Pi.neg_def] using (hasDerivAt_inv (nz r hr)).neg)
      h1.intervalIntegrable
    simpa [sub_eq_add_neg, add_comm] using hi'
  rw [← hi, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hδR
    (continuousOn_const.mul h1).intervalIntegrable h2.intervalIntegrable
  intro r hr
  have h := hΩ r ⟨lt_of_lt_of_le hδ hr.1, hr.2⟩
  rw [Pi.mul_apply, ← mul_inv, ← mul_pow]
  simpa only [one_div] using one_div_le_one_div_of_le (sq_pos_of_pos h.1)
    (pow_le_pow_left₀ h.1.le h.2 2)

/-- The lower bound tends to infinity for every fixed normalization. -/
theorem infinite_affine_length (Ω : ℝ → ℝ) (K R c : ℝ)
    (hK : 0 < K) (hR : 0 < R) (hscale : 0 < c)
    (hc : ContinuousOn Ω (Ioc 0 R))
    (hΩ : ∀ r ∈ Ioc 0 R, 0 < Ω r ∧ Ω r ≤ K * r) :
    Tendsto (fun δ => c * ∫ r in δ..R, ((Ω r)^2)⁻¹) (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun r : ℝ => r⁻¹ - R⁻¹) (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually
      (eventually_ge_atTop (b + R⁻¹))] with r hr
    exact le_sub_iff_add_le.mpr hr
  apply Tendsto.const_mul_atTop hscale
  apply tendsto_atTop_mono' _ _ (hinv.const_mul_atTop (show 0 < (K^2)⁻¹ by positivity))
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  filter_upwards [hpos, (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds]
    with δ hδ hδR
  exact affine_lower_bound Ω K R δ hδ hδR.le hc hΩ

/-- The screen components are unrestricted. In the null frame the speed
is A N + B L + X e₁ + Y e₂. The causal inequality gives
du ≥ B(a − |c|²), including the case B = 0. -/
theorem every_causal_direction (A B X Y a c₁ c₂ : ℝ)
    (hn : 0 ≤ A) (hl : 0 ≤ B) (h : X^2 + Y^2 ≤ 4*A*B) :
    B * (a - (c₁^2 + c₂^2)) ≤ A + a*B + c₁*X + c₂*Y := by
  rcases eq_or_lt_of_le hl with hB|hB
  · subst B
    have hx : X = 0 := by nlinarith [sq_nonneg X, sq_nonneg Y]
    have hy : Y = 0 := by nlinarith [sq_nonneg Y]
    simpa [hx, hy]
  apply le_of_mul_le_mul_left _ hB
  nlinarith [sq_nonneg (X + 2*B*c₁), sq_nonneg (Y + 2*B*c₂)]

/-- Differential inequality in GC-014a after multiplication by v^α,
also for generators with a constant optical label. -/
theorem optical_slope (A B X Y a c₁ c₂ u v α : ℝ)
    (hn : 0 ≤ A) (hl : 0 ≤ B) (h : X^2 + Y^2 ≤ 4*A*B)
    (hslope : α*u/v ≤ a - (c₁^2+c₂^2)) :
    0 ≤ (A + a*B + c₁*X + c₂*Y) - B*(α*u/v) := by
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hslope hl).trans
    (every_causal_direction A B X Y a c₁ c₂ hn hl h))

/-- GC-014a. The derivative identity for the optical barrier.
The previous lemma gives the sign of du − dv*(α*u/v). -/
theorem optical_barrier (u v : ℝ → ℝ) (t α du dv : ℝ)
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t)
    (hvpos : 0 < v t) (h : 0 ≤ du - dv*(α*u t/v t)) :
    0 ≤ deriv (fun s => u s * v s ^ (-α)) t := by
  change 0 ≤ deriv (u * fun s => v s ^ (-α)) t
  rw [(hu.mul (hv.rpow_const (p := -α) (Or.inl hvpos.ne'))).deriv,
      Real.rpow_sub_one hvpos.ne']
  convert mul_nonneg h (Real.rpow_nonneg hvpos.le (-α)) using 1
  ring

/-- GC-014a. On any collection of points with barrier at most −c < 0
and u ≥ −Bv, the optical label cannot tend to zero. The collection
can be taken along any one past causal curve. -/
theorem exclude_puncture (u v : ℕ → ℝ) (α B c : ℝ)
    (hα : α < 1) (hc : 0 < c)
    (hv : ∀ j, 0 < v j) (hu : ∀ j, -(B * v j) ≤ u j)
    (hbar : ∀ j, u j * (v j ^ (-α)) ≤ -c) :
    ¬ Tendsto v atTop (𝓝 0) := by
  intro hlim
  have hα' : 0 < 1 - α := sub_pos.mpr hα
  have hpow : Tendsto (fun j => (v j) ^ (1-α)) atTop (𝓝 0) := by
    have h0 := hlim.rpow_const (p := 1-α) (Or.inr hα'.le)
    simpa only [Real.zero_rpow hα'.ne'] using h0
  have hB : Tendsto (fun j => B * (v j) ^ (1-α)) atTop (𝓝 0) := by
    simpa using hpow.const_mul B
  obtain ⟨j,hj⟩ := (hB.eventually (eventually_lt_nhds hc)).exists
  have hj' := (mul_le_mul_of_nonneg_right (hu j)
      (Real.rpow_nonneg (hv j).le (-α))).trans (hbar j)
  rw [sub_eq_add_neg, add_comm, Real.rpow_add_one (hv j).ne'] at hj
  linarith

/-- MS-5f. Zero Cauchy values for Θ'' = −P Θ propagate identically
on a compact null segment in either choice of affine orientation.
K can be any common upper bound of 1 + (1−P)². -/
theorem zero_null_ODE (Θ V P : ℝ → ℝ) (a b K : ℝ) (hab : a ≤ b)
    (hΘ : ContinuousOn Θ (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (hz : Θ a = 0) (hv : V a = 0)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt Θ (V t) t)
    (hdv : ∀ t ∈ Ioo a b, HasDerivAt V (-P t * Θ t) t)
    (hK : ∀ t ∈ Ioo a b, 1 + (1 - P t)^2 ≤ K) :
    ∀ t ∈ Icc a b, Θ t = 0 ∧ V t = 0 := by
  let E := fun t => (Θ t ^ 2 + V t ^ 2) * Real.exp (-K * t)
  have hE : AntitoneOn E (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact ((hΘ.pow 2).add (hV.pow 2)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact ((((hd t ht).pow 2).add ((hdv t ht).pow 2)).mul
        ((hasDerivAt_id' t).const_mul (-K)).exp).differentiableAt.differentiableWithinAt
    intro t ht
    rw [interior_Icc] at ht
    have hder := (((hd t ht).pow 2).add ((hdv t ht).pow 2)).mul
      ((hasDerivAt_id' t).const_mul (-K)).exp
    change deriv ((Θ ^ 2 + V ^ 2) * fun x => Real.exp (-K * x)) t ≤ 0
    rw [hder.deriv]
    norm_num [Pi.pow_apply]
    have hle : 2 * Θ t * V t + 2 * V t * (-P t * Θ t)
                  - K * (Θ t ^ 2 + V t ^ 2) ≤ 0 := by
      nlinarith [sq_nonneg ((1 - P t)*Θ t - V t),
        mul_le_mul_of_nonneg_right (hK t ht) (sq_nonneg (Θ t)),
        mul_le_mul_of_nonneg_right (hK t ht) (sq_nonneg (V t)),
        sq_nonneg ((1 - P t)*V t), sq_nonneg (Θ t)]
    linarith [mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos (-(K*t))).le]
  intro t ht
  have hEt := hE (left_mem_Icc.mpr hab) ht ht.1
  simp only [E, hz, hv, zero_pow (show 2 ≠ 0 by decide),
    zero_add, zero_mul] at hEt
  have hh := nonpos_of_mul_nonpos_left hEt (Real.exp_pos (-K*t))
  exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (V t)]),
         sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (Θ t)])⟩

end
end Vacuum.OpticalEnd
