module

public import Vacuum.Exterior.TidalCost

/-!
# Raychaudhuri evolution up to the end of the prescribed sheet
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Sheet
open Vacuum.Exterior.ODE

abbrev State := ℝ × ℝ

def f₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
def f₂ := ContinuousLinearMap.snd ℝ ℝ ℝ

def oscillator (k : ℝ) : State →L[ℝ] State := f₂.prod ((-k/2) • f₁)

theorem osc_apply (k : ℝ) (p : State) : oscillator k p = (p.2,(-k/2)*p.1) := rfl

theorem osc_bound (k : ℝ) : ‖oscillator k‖ ≤ 1 + ‖k‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  rw [osc_apply,Prod.norm_def]
  refine max_le ?_ ?_
  · refine le_trans (show ‖p.2‖ ≤ ‖p‖ from le_max_right _ _) ?_
    exact le_mul_of_one_le_left (norm_nonneg _) (by simp)
  · change ‖(-k/2)*p.1‖ ≤ _
    rw [norm_mul,norm_div,norm_neg]
    apply mul_le_mul _ (show ‖p.1‖ ≤ ‖p‖ from le_max_left _ _) (norm_nonneg _)
      (by positivity)
    norm_num
    linarith [abs_nonneg k]

variable {Y : ℝ} (h : 0 ≤ Y) {M : ODE.Path Y Screen} {g : Screen}

def system (M : ODE.Path Y Screen) (g : Screen) : Coeff Y State :=
  ⟨fun t => oscillator (density h M g t), by
    have he : ∀ k, oscillator k = oscillator 0 + k • (f₂.prod ((-(1:ℝ)/2) • f₁) -
        oscillator 0) := by
      intro k
      ext <;> simp [oscillator,f₁,f₂]; ring
    rw [show (fun t => oscillator (density h M g t)) =
      fun t => oscillator 0 + (density h M g t) •
        (f₂.prod ((-(1:ℝ)/2) • f₁) - oscillator 0) from funext fun t => he _]
    exact continuous_const.add ((density h M g).continuous.smul continuous_const)⟩

def total (M : ODE.Path Y Screen) (g : Screen) := (1 + distortion g) * budget h M

theorem budget_le (g : Screen) : budget h M ≤ total h M g :=
  le_mul_of_one_le_left (nonnegative h M) (by simpa [distortion] using (sq_nonneg (16 * ‖g⁻¹‖ * ‖g‖)))

theorem system_bound (hg : g.PosDef) (hm : total h M g ≤ 1/8)
    (ht : ∀ t, (M t).trace = 0) : mass h (system h M g) ≤ total h M g := by
  have he : budget h M ≤ 1/4 := ((budget_le h g).trans hm).trans (by norm_num)
  rw [total,budget,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on h
    ((lift_cont h _).norm.intervalIntegrable _ _)
    ((continuous_const.mul (continuous_const.add
      ((lift_cont h M).norm.pow 2))).intervalIntegrable _ _) ?_
  intro t ht'
  let x : Icc (0:ℝ) Y := ⟨t,ht'⟩
  rw [lift_val h _ x,lift_val h _ x]
  refine (osc_bound (density h M g x)).trans ?_
  have hh := density_bound h hg he ht x
  have hn : 0 ≤ distortion g := sq_nonneg _
  nlinarith [sq_nonneg ‖M x‖]

def state (M : ODE.Path Y Screen) (g : Screen) (C : ℝ) : ODE.Path Y State :=
  solution h (system h M g) (1,C/2)


variable {C : ℝ}

structure Regime (h : 0 ≤ Y) (M : ODE.Path Y Screen) (g : Screen) (C : ℝ) : Prop where
  trace : ∀ x, (M x).trace = 0
  metric : g.PosDef
  initial : C ∈ Icc (1:ℝ) 3
  small : total h M g ≤ 1/8

namespace Regime
variable {h} (R : Regime h M g C)
include R

theorem bound : mass h (system h M g) ≤ total h M g :=
  system_bound h R.metric R.small R.trace

theorem short : mass h (system h M g) < 1 :=
  (R.bound.trans R.small).trans_lt (by norm_num)

theorem little : budget h M ≤ 1/4 :=
  (budget_le h g).trans (R.small.trans (by norm_num))

theorem short_shape : budget h M < 1 := R.little.trans_lt (by norm_num)

theorem start : state h M g C ⟨0,le_rfl,h⟩ = (1,C/2) := solution_initial h R.short _

theorem evolves {t : ℝ} (hx : t ∈ Icc 0 Y) :
    let w := lift h (state h M g C)
    HasDerivWithinAt w ((w t).2, (-lift h (density h M g) t/2) * (w t).1) (Icc 0 Y) t := by
  let x : Icc (0:ℝ) Y := ⟨t,hx⟩
  dsimp only
  rw [lift_val h _ x,lift_val h _ x]
  exact solution_deriv h R.short _ hx

theorem close (t : Icc (0:ℝ) Y) : ‖state h M g C t - (1,C/2)‖ ≤ 2 * total h M g := by
  have hi : ‖((1,C/2) : State)‖ ≤ 3/2 := by
    have h₁ := R.initial.1
    have h₂ := R.initial.2
    rw [Prod.norm_def]
    norm_num [abs_of_nonneg (show 0 ≤ C by linarith)]
    linarith
  have hb : ‖((1,C/2) : State)‖ / (1 - mass h (system h M g)) ≤ 2 := by
    rw [div_le_iff₀ (sub_pos.mpr R.short)]
    linarith [R.bound,R.small]
  rw [mul_comm]
  exact (deviation h R.short (1,C/2) t).trans
    (mul_le_mul R.bound hb (div_nonneg (norm_nonneg _) (sub_pos.mpr R.short).le)
      ((mass_nonneg h _).trans R.bound))

theorem point (t : ℝ) : let w := lift h (state h M g C) t
    (3/4 : ℝ) ≤ w.1 ∧ w.1 ≤ 5/4 ∧ (1/4 : ℝ) ≤ w.2 ∧ w.2 ≤ 7/4 := by
  have hc := (R.close (projIcc 0 Y h t)).trans
    (mul_le_mul_of_nonneg_left R.small (by norm_num))
  rw [Prod.norm_def,max_le_iff] at hc
  change ‖(lift h (state h M g C) t).1 - 1‖ ≤ _ ∧
    ‖(lift h (state h M g C) t).2 - C/2‖ ≤ _ at hc
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_le,abs_le] at hc
  dsimp only
  have hi := R.initial
  rw [mem_Icc] at hi
  constructor
  · linarith
  refine ⟨by linarith,by linarith,by linarith⟩

end Regime

def rad (M : ODE.Path Y Screen) (g : Screen) (C : ℝ) (t : ℝ) :=
  (lift h (state h M g C) t).1
def speed (M : ODE.Path Y Screen) (g : Screen) (C : ℝ) (t : ℝ) :=
  (lift h (state h M g C) t).2

def loss (M : ODE.Path Y Screen) (g : Screen) :=
  distortion g * ∫ t in (0:ℝ)..Y, ‖lift h M t‖^2

namespace Regime
variable {h} (R : Regime h M g C)
include R

theorem initial_r : rad h M g C 0 = 1 := by
  unfold rad
  rw [lift_val h _ (⟨0,le_rfl,h⟩ : Icc (0:ℝ) Y),R.start]

theorem initial_s : speed h M g C 0 = C/2 := by
  unfold speed
  rw [lift_val h _ (⟨0,le_rfl,h⟩ : Icc (0:ℝ) Y),R.start]

theorem dr {t : ℝ} (ht : t ∈ Icc 0 Y) :
    HasDerivWithinAt (rad h M g C) (speed h M g C t) (Icc 0 Y) t :=
  f₁.hasFDerivAt.comp_hasDerivWithinAt t (R.evolves ht)

theorem ds {t : ℝ} (ht : t ∈ Icc 0 Y) :
    HasDerivWithinAt (speed h M g C)
      ((-lift h (density h M g) t / 2) * rad h M g C t) (Icc 0 Y) t :=
  f₂.hasFDerivAt.comp_hasDerivWithinAt t (R.evolves ht)

theorem rad_pos (t : ℝ) : 0 < rad h M g C t :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/4) (R.point t).1

theorem speed_pos (t : ℝ) : 0 < speed h M g C t :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (R.point t).2.2.1

theorem speed_error {x : ℝ} (hx : x ∈ Icc 0 Y) :
    ‖speed h M g C x - C/2‖ ≤ loss h M g := by
  have hc : Continuous (rad h M g C) := (lift_cont h _).fst
  have hg := ((lift_cont h (density h M g)).neg.div_const 2).mul hc
  have hF := increment hx (fun _ ht => R.ds ht) hg.continuousOn
  rw [R.initial_s] at hF
  rw [← hF,loss,← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans ?_
  have he : Continuous (fun t : ℝ => distortion g * ‖lift h M t‖ ^ 2) :=
    continuous_const.mul ((lift_cont h M).norm.pow _)
  refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
    (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (he.intervalIntegrable _ _))
  refine intervalIntegral.integral_mono_on hx.1 (hg.norm.intervalIntegrable _ _)
    (he.intervalIntegrable _ _) ?_
  intro t _
  have hp : ‖rad h M g C t‖ ≤ 2 := by
    rw [Real.norm_of_nonneg (R.rad_pos t).le]
    exact (R.point t).2.1.trans (by norm_num)
  have hb : ‖lift h (density h M g) t‖ ≤ distortion g * ‖lift h M t‖ ^ 2 :=
    density_bound h R.metric R.little R.trace _
  rw [norm_mul,norm_div,norm_neg]
  refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ ‖lift h (density h M g) t‖ /
    ‖(2:ℝ)‖)).trans ?_
  simpa using hb


theorem rad_error {x : ℝ} (hx : x ∈ Icc 0 Y) :
    ‖rad h M g C x - (1 + x * (C/2))‖ ≤ x * loss h M g := by
  have hs : Continuous (speed h M g C) := (lift_cont h _).snd
  have he : (∫ t in (0:ℝ)..x, speed h M g C t - C/2) =
      rad h M g C x - (1 + x * (C/2)) := by
    rw [intervalIntegral.integral_sub (hs.intervalIntegrable _ _) intervalIntegrable_const,
      increment hx (fun _ ht => R.dr ht) hs.continuousOn, R.initial_r,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    ring
  rw [← he]
  refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans ?_
  calc
    _ ≤ ∫ _ in (0:ℝ)..x, loss h M g :=
      intervalIntegral.integral_mono_on hx.1
        ((hs.sub continuous_const).norm.intervalIntegrable _ _)
        intervalIntegrable_const (fun _ ht => R.speed_error (Icc_subset_Icc le_rfl hx.2 ht))
    _ = _ := by simp

end Regime
end Sheet
end Vacuum.Exterior
