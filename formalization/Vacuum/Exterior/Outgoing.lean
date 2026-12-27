module

public import Vacuum.Exterior.FrozenSolution
public import Vacuum.Exterior.RecoverAxis

/-!
# Constructing the positive auxiliary outgoing ray data

All inputs refer to the stationary cut. The terminal interval is chosen
before the damping constant and the fixed-seed trace bound.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Front
open Vacuum.Exterior.Angular Forward

open Sheet

def allowance (P B a : ℝ) :=
  let T := 2 * a^((1:ℝ)/2)
  (1 + P) * (T + 5 * (1000*P*B)^2 * T^((249:ℝ)/250))

theorem small_interval (P B : ℝ) :
    ∃ a₀ > (0:ℝ), ∀ a ∈ Ioc (0:ℝ) a₀, a ≤ 1 ∧ allowance P B a ≤ 1/8 := by
  have ht : Continuous (fun a : ℝ => 2 * a^((1:ℝ)/2)) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have hq : Continuous (allowance P B) :=
    continuous_const.mul (ht.add (continuous_const.mul
      ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 249/250)).comp ht)))
  have hz : allowance P B 0 = 0 := by
    simp only [allowance, Real.zero_rpow (by norm_num : (1:ℝ)/2 ≠ 0),mul_zero,
      Real.zero_rpow (by norm_num : (249:ℝ)/250 ≠ 0),add_zero]
  have he : ∀ᶠ a in 𝓝 (0:ℝ), a < 1 ∧ allowance P B a < 1/8 :=
    (gt_mem_nhds zero_lt_one).and (hq.continuousAt.eventually
      (gt_mem_nhds (by rw [hz];norm_num)))
  obtain ⟨r,hr,hR⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  refine ⟨r,hr,fun a ha => ?_⟩
  have hm := hR (show a ∈ Metric.closedBall (0:ℝ) r by
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_pos ha.1];exact ha.2)
  exact ⟨hm.1.le,hm.2.le⟩

theorem length_control (c : Clock) (ha : c.a ≤ 1) :
    c.length ≤ 2*c.a^((1:ℝ)/2) := by
  rw [Clock.length,Clock.y,div_eq_inv_mul]
  exact mul_le_mul ((inv_le_iff_one_le_mul₀ c.pos).mpr (by linarith [c.lower]))
    (Real.rpow_le_rpow_of_exponent_ge c.positive ha c.lower)
    (Real.rpow_nonneg c.positive.le _) (by norm_num)


variable {A : Front} {c : Clock} {P B : ℝ}

theorem short_budget (ha : c.a ≤ 1) (hP : 0 ≤ P)
    (hsmall : allowance P B c.a ≤ 1/8) (G : Screen)
    (hg : distortion G ≤ P) :
    c.length ≤ 1 ∧ (1+distortion G) * (c.length + c.integralBound (1000*P*B)) ≤ 1/8 := by
  have hl := c.length_pos
  have ht := length_control c ha
  have hu := hl.trans_le ht
  have hQ : (1 + distortion G) * (c.length + c.integralBound (1000*P*B)) ≤ 1/8 := by
    apply le_trans _ hsmall
    refine mul_le_mul (add_le_add le_rfl hg)
      (add_le_add ht (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hl.le ht (by norm_num : (0:ℝ) ≤ 249/250)) (by positivity)))
        ?_ (by positivity)
    unfold Clock.integralBound
    positivity
  refine ⟨?_,hQ⟩
  have hD : 0 ≤ distortion G := sq_nonneg _
  have hI : 0 ≤ c.integralBound (1000*P*B) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hl.le _)
  exact le_trans ((le_add_of_nonneg_right hI).trans
    (le_mul_of_one_le_left (add_nonneg hl.le hI) (by simp [hD]))) (hQ.trans (by norm_num))

theorem ray (S : A.Push c.κ) (R : A.Regular c.κ) (hc : A.compatible c.κ)
    (hh : ContDiff ℝ (1:ℕ) A.h) (hb : ContDiff ℝ (2:ℕ) A.b)
    (hl : ContDiff ℝ (2:ℕ) (A.spin c.κ)) {d K : ℝ}
    (hd : ∀ z, A.σ c.κ z ≤ -d) (hp : 0 < d)
    (hk : ∀ z, ‖(A.g z)⁻¹ * A.h z‖ ≤ K)
    (hB : ∀ z, ‖(A.g z)⁻¹ * A.shearSource z‖ ≤ B)
    (ha : c.a ≤ 1) (hsmall : allowance P B c.a ≤ 1/8) {x : Label}
    (hx : A.C x ∈ Icc (1:ℝ) 3) (hg : distortion (A.g x) ≤ P)
    (hP : price (A.g x) ≤ P) :
    c.SmallProfile A (terminal S c.a) x (1000*P*B) := by
  have hB' := (norm_nonneg _).trans (hB x)
  have hP' := (price_nonneg _).trans hP
  have he := short_budget ha hP' hsmall _ hg
  refine ⟨hc,solve_frozen S R hc hh hb hl hd hp hk c.positive,R.positive x,hx,he.1,
    by positivity,?_,he.2⟩
  intro v hv
  have hd' (z) := (hd z).trans (neg_nonpos.mpr hp.le)
  refine (terminal_power S R hc (hh.differentiable (by simp)) hd' hB ha hv x).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by norm_num)) hB')
    (Real.rpow_nonneg hv.1.le _)


/-- The angular chart and the affine solution are tied to the same
terminal field. In particular the smoothness is not asserted only
for some representative with the right trace. -/
def Solved (c : Clock) (A : Front) (n : ℕ) (P B : ℝ) (H : ℝ → Two) :=
    (∀ v ∈ Ioc 0 c.a, ContDiff ℝ n (H v)) ∧
      (∀ z : ℝ × Label, z.1 ∈ Ioo 0 c.a → ContDiffAt ℝ n (Function.uncurry H) z) ∧
      ∃ hf : A.frozen c.a c.κ H,
        ∀ x, c.SmallProfile A H x (1000*P*B) ∧
        Equations c.length_pos.le (c.M hf x) (A.g x) (A.C x)
          (cut c.length_pos.le (c.M hf x) (A.g x) (A.C x))
          (expansion c.length_pos.le (c.M hf x) (A.g x) (A.C x))

theorem outgoing_along (S : A.Push c.κ) (he : c.a ≤ 1 ∧ allowance P B c.a ≤ 1/8)
    {n : ℕ} (hn : 1 ≤ n) (hc : A.compatible c.κ) (R : A.Regular c.κ)
    (hh : ContDiff ℝ n A.h) (hb : ContDiff ℝ (n+1:ℕ) A.b)
    (hl : ContDiff ℝ (n+1:ℕ) (A.spin c.κ))
    {d K : ℝ} (hp : 0 < d) (hd : ∀ z, A.σ c.κ z ≤ -d)
    (hk : ∀ z, ‖(A.g z)⁻¹ * A.h z‖ ≤ K)
    (hB : ∀ z, ‖(A.g z)⁻¹ * A.shearSource z‖ ≤ B)
    (hx : ∀ x, A.C x ∈ Icc (1:ℝ) 3 ∧ distortion (A.g x) ≤ P ∧ price (A.g x) ≤ P) :
    Solved c A n P B (terminal S c.a) := by
  have hh' : ContDiff ℝ (1:ℕ) A.h := hh.of_le (by exact_mod_cast hn)
  have h₂ : ((2:ℕ) : WithTop ℕ∞) ≤ ↑(n+1:ℕ) := by exact_mod_cast Nat.succ_le_succ hn
  have hf := solve_frozen S R hc hh' (hb.of_le h₂) (hl.of_le h₂) hd hp hk c.positive
  refine ⟨fun _ hv => angular_regular S hh hb hl hv,
    fun _ hv => interior_regular S hh hb hl hv,hf,?_⟩
  intro x
  have h := ray S R hc hh' (hb.of_le h₂) (hl.of_le h₂) hd hp hk hB he.1 he.2
    (hx x).1 (hx x).2.1 (hx x).2.2
  exact ⟨h,h.regime.exists_cut⟩

/-- A single chart, with a pole at a fixed point of the angular motion.
All data on the right of the front in this assertion are outputs. -/
theorem outgoing (P B : ℝ) :
    ∃ a₀ > (0:ℝ), ∀ (c : Clock), c.a ≤ a₀ → ∀ (A : Front) (n : ℕ), 1 ≤ n →
    A.compatible c.κ →
    (∀ z, (A.g z).PosDef) → Differentiable ℝ A.g → Continuous (A.σ c.κ) →
    ContDiff ℝ n A.h → ContDiff ℝ (n+1:ℕ) A.b → ContDiff ℝ (n+1:ℕ) (A.spin c.κ) →
    (∃ L, LipschitzWith L A.b) →
    (∃ d > (0:ℝ), ∀ z, A.σ c.κ z ≤ -d) →
    (∃ K, ∀ z, ‖(A.g z)⁻¹ * A.h z‖ ≤ K) →
    (∀ z, ‖(A.g z)⁻¹ * A.shearSource z‖ ≤ B) →
    (∀ x, A.C x ∈ Icc (1:ℝ) 3 ∧ distortion (A.g x) ≤ P ∧ price (A.g x) ≤ P) →
    ∃ H : ℝ → Two, (∀ v ∈ Ioc 0 c.a, ContDiff ℝ n (H v)) ∧
      (∀ z : ℝ × Label, z.1 ∈ Ioo 0 c.a → ContDiffAt ℝ n (Function.uncurry H) z) ∧
      ∃ hf : A.frozen c.a c.κ H,
        ∀ x, c.SmallProfile A H x (1000*P*B) ∧
        Equations c.length_pos.le (c.M hf x) (A.g x) (A.C x)
          (cut c.length_pos.le (c.M hf x) (A.g x) (A.C x))
          (expansion c.length_pos.le (c.M hf x) (A.g x) (A.C x)) := by
  obtain ⟨a₀,ha₀,hw⟩ := small_interval P B
  refine ⟨a₀,ha₀,?_⟩
  rintro c ha A n hn hc hg hG hσ hh hb hl ⟨L,hL⟩ ⟨d,hp,hd⟩ ⟨K,hk⟩ hB hx
  have R : A.Regular c.κ := ⟨hg,hG,hσ,hl.continuous⟩
  obtain ⟨S⟩ := Travel.nonempty hL (A.regular_operator hl).continuous
  exact ⟨terminal S c.a,outgoing_along S (hw c.a ⟨c.positive,ha⟩) hn hc R hh hb hl
    hp hd hk hB hx⟩

end Front
end Vacuum.Exterior
