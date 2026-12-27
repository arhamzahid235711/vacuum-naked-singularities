module

public import Vacuum.Exterior.LapseSlope

/-!
The vacuum transport constraint on the incoming cut
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Incoming
open Vacuum.Instability

/-- We remove the bounded lapse error with the *limiting* expansion.
The error times the difference of expansions then tends to zero. -/
theorem logarithmic_limit {u e du de adv tr sq : ℝ → ℝ} {t m κ A B : ℝ}
    (hu : Tendsto u below (𝓝 t)) (ha : Tendsto adv below (𝓝 0))
    (ht : Tendsto tr below (𝓝 A)) (hq : Tendsto sq below (𝓝 B))
    (hd : ∀ᶠ v in below, HasDerivAt u (du v) v ∧ HasDerivAt e (de v) v)
    (hb : ∀ᶠ v in below, |e v| ≤ m ∧ |v*de v| ≤ m)
    (hr : ∀ᶠ v in below,
      u v + v*du v + tr v = 2*(v*de v - κ - adv v)*u v - sq v) :
    -2*κ*t - B - t - A = 0 := by
  apply bounded_slope (f := fun v => u v - 2*t*e v)
    (d := fun v => du v - 2*t*de v) (B := |t|+1+|2*t| * m)
  · exact hd.mono fun v hv => hv.1.sub (hv.2.const_mul _)
  · filter_upwards [hb,hu.abs.eventually_lt_const (lt_add_one _)] with v h h'
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add h'.le (mul_le_mul_of_nonneg_left h.1 (abs_nonneg _))
  have hz := vanish_product (show Tendsto (fun v => u v - t) below (𝓝 0) by
    simpa using hu.sub_const t) (b := fun v => v * de v) (hb.mono fun _ h => h.2)
  have hl := (((((hz.const_mul 2).sub (((ha.const_add κ).const_mul 2).mul hu)).sub hq).sub hu).sub ht)
  rw [add_zero,mul_zero,zero_sub,← neg_mul,← neg_mul] at hl
  refine hl.congr' ?_
  filter_upwards [hr] with v h
  linear_combination -h

variable {I : InteriorInput} {ε p m : ℝ} {j : Bool} {y : Label}

theorem adv_limit (hi : I.incoming 3 p ε m) (hy : y ∈ disk) (j : Bool) :
    Tendsto (fun v => I.advected (pole j) v y) below (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (weak_power (q := (1:ℝ)/4) (by norm_num) m)
  filter_upwards [loss hi j] with v hv
  simpa only [norm_iteratedFDeriv_zero] using (hv.2.1 y hy).2 0 (by decide)


theorem θ_act (g : Angular.Two) (b : Angular.One) (y : Label) :
    Angular.act b (θ g b) y = Angular.act b (Angular.divV g b) y := by
  unfold Angular.act D θ
  rw [fderiv_const_add]

theorem scalar_disk (ha : I.classicallyVacuum) (hs : I.split)
    (hi : I.incoming 3 p ε m) (hp : p + 2*I.κ < 1) (hm : m ≤ 1/72)
    (hy : y ∈ disk) (j : Bool) :
    Front.scalarEquation (I.trace.g (pole j)) (I.trace.b (pole j)) I.κ y := by
  obtain ⟨M,h⟩ := realize ha (pole j)
  let R := read (μ (I.A (pole j)) M)
  let θ₀ := θ (I.trace.g (pole j)) (I.trace.b (pole j))
  have he := expansion_limit ha h hi hp hm hy
  have ht : Tendsto (fun v => Angular.act (I.b (pole j) v) (R v) y) below
      (𝓝 (Angular.act (I.trace.b (pole j)) θ₀ y)) :=
    he.apply (shift_limit ha hi j y).val
  have hd : ∀ᶠ v in below,
      HasDerivAt (fun w => R w y) (dvAt R v y) v ∧
      HasDerivAt I.splitError (deriv I.splitError v) v := by
    filter_upwards [within] with v hv
    exact ⟨(v_deriv (h.mu_diff (point_mem hv y))).differentiableAt.hasDerivAt,
      (split_regular hs hv).differentiableAt.hasDerivAt⟩
  have hh := logarithmic_limit (κ := I.κ) he.val (adv_limit hi hy j) ht
    (square_limit ha h hi hp hm hy) hd ((loss hi j).mono fun _ hv => hv.2.2)
    (within.mono fun v hv => by
      rw [← lapse_term h hs hv y]
      exact h.section_ray hv y)
  dsimp only [θ₀,still] at hh
  rw [θ_act] at hh
  unfold θ Latitude.strain at hh
  unfold Front.scalarEquation
  dsimp only
  linear_combination hh

end Incoming
end Vacuum.Exterior
