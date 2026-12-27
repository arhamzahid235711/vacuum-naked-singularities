module

public import Vacuum.Repair.LocalExistence

/-!
# Keeping the top spatial energy at a smooth restart
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Cylinder
open Repair Repair.Wave Metric
open scoped ContDiff

/- The selected refinement is an ultrafilter. Pointwise convergence
by itself does not justify dominated convergence along this filter.
Use a finite net and the already proved Lipschitz bound for the
individual jet. No estimate for that Lipschitz constant survives
in the energy bound. -/
variable {R : ℝ}

theorem uniform_jet {f : ℕ → Scalar} {g : Scalar} {A : ℝ}
    (ha : 0 ≤ A) (hl : ∀ n x y, |f n x - f n y| ≤ A*‖x-y‖)
    (ht : ∀ x, Tendsto (fun n => f n x) (refining : Filter ℕ) (𝓝 (g x)))
    (R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in (refining : Filter ℕ), ∀ x : Space, ‖x‖ ≤ R → |f n x - g x| ≤ ε := by
  have hg (x y : Space) : |g x - g y| ≤ A*‖x-y‖ :=
    le_of_tendsto' ((ht x).sub (ht y)).abs fun n => hl n x y
  let r := ε/(3*(A+1))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨U,_,hu,hu'⟩ := (isCompact_closedBall (0 : Space) R).finite_cover_balls hr
  have hv : ∀ᶠ n in (refining : Filter ℕ), ∀ y ∈ U, |f n y - g y| < ε/3 :=
    (eventually_all_finite hu).mpr fun y _ => by
      simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (ht y)) (ε/3) (by positivity)
  filter_upwards [hv] with n hn
  intro x hx
  obtain ⟨y,hU,hy⟩ := mem_iUnion₂.mp (hu' (show x ∈ closedBall (0:Space) R by simpa using hx))
  rw [mem_ball,dist_eq_norm] at hy
  have hh := (lt_div_iff₀ (by positivity : 0 < 3*(A+1))).mp hy
  rw [abs_le]
  constructor <;> linarith [norm_nonneg (x-y),abs_le.mp (hl n x y),abs_le.mp (hg x y),
    abs_lt.mp (hn y hU)]


theorem square_limit {f : ℕ → Scalar} {g : Scalar} {A : ℝ}
    (hR : 0 < R) (hf : ∀ n, Test (f n)) (hg : Test g)
    (hf₀ : ∀ n, Vanishes R (f n)) (hg₀ : Vanishes R g)
    (ha : 0 ≤ A) (hl : ∀ n x y, |f n x - f n y| ≤ A*‖x-y‖)
    (ht : ∀ x, Tendsto (fun n => f n x) (refining : Filter ℕ) (𝓝 (g x))) :
    Tendsto (fun n => square (f n)) (refining : Filter ℕ) (𝓝 (square g)) := by
  have hw : Test (gate R) := ⟨gate_smooth R,gate_compact hR⟩
  let B := Real.sqrt (square (gate R))
  have hB : 0 ≤ B := by unfold B; positivity
  have hh : Tendsto (fun n => Real.sqrt (square (f n))) (refining : Filter ℕ)
      (𝓝 (Real.sqrt (square g))) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    let d := ε/(B+1)
    have hd : 0 < d := by unfold d; positivity
    have hd' : d*B < ε := by linarith [(div_mul_cancel₀ ε (by positivity : B+1 ≠ 0) :
      d*(B+1) = ε)]
    filter_upwards [uniform_jet ha hl ht R hd] with n hn
    have h : L2Bound (d*B) (f n - g) := by
      have hm := hw.bounded.smul d
      rw [abs_of_pos hd] at hm
      apply hm.majorize ((hf n).sub hg)
      intro x
      rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      rcases le_or_gt ‖x‖ R with hx|hx
      · rw [gate_inside hR hx,mul_one,abs_of_pos hd]
        exact hn x hx
      rw [hf₀ n x hx,hg₀ x hx,sub_self,abs_zero]
      exact abs_nonneg _
    have h₁ := h.add hg.bounded
    have h₂ := (hf n).bounded.sub h
    rw [sub_add_cancel] at h₁
    rw [sub_sub_cancel] at h₂
    rw [Real.dist_eq,abs_lt]
    have ha' := Real.sqrt_le_iff.mpr ⟨h₁.nonneg,h₁.bound⟩
    have hb' := Real.sqrt_le_iff.mpr ⟨h₂.nonneg,h₂.bound⟩
    constructor <;> linarith
  simpa only [Real.sq_sqrt (square_nonneg _)] using hh.pow 2

open Repair.Wave.Direction

variable {ι : Type} [Fintype ι] {r t T : ℝ} {m : ℕ}
  {L : Law ι r} {U : Wave.Field ι}

theorem profile_energy (H : Launch L m R T U) (ht : |t| ≤ T) :
    size m (L.profile R T U t) ≤ L.factor m R 1 T * size m U := by
  let W := fun n => L.state R U ((ofTime t).locate n ht)
  have hv (n : ℕ) := ((ofTime t).locate n ht).valid
  have ha (n) : Slice R (W n) := H.slice (hv n)
  have he (w : Word) (i : ι) :
      Tendsto (fun n => square (jet w (W n i))) (refining : Filter ℕ)
        (𝓝 (square (jet w (L.profile R T U t i)))) := by
    obtain ⟨A,hA,h⟩ := (H.sample_steady i).space_lip w
    exact square_limit H.space (fun n => ((ha n).test i).jets _)
      (((H.profile_slice ht).test i).jets _) (fun n => ((ha n).outside i).jet w)
      (((H.profile_slice ht).outside i).jet w) hA (fun n => h ((ofTime t).locate n ht))
      (H.profile_tends ht i w)
  have hlim : Tendsto (fun n => energy m (W n)) (refining : Filter ℕ)
      (𝓝 (energy m (L.profile R T U t))) := by
    unfold energy wordEnergy
    refine tendsto_finsetSum _ fun w _ => tendsto_finsetSum _ fun i _ => he w i
  exact le_of_tendsto' hlim.sqrt fun n => H.bounded (hv n)

end Vacuum.Cylinder
