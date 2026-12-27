module
public import Vacuum.Checks.AngleModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two different angular problems, even on the same full-domain family

For the nonzero seed the high marked row cannot hold if the twist
in conformal coordinates equals the target. This example is a check
of the exact conditional scalar theorem. It is not a vacuum spacetime.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Vacuum.Fixed.AngularAudit
open Meridian Zonal

variable {k l : ℕ} {d ε : ℝ} {v c : Coeff} {a : ℝ → ℝ}

theorem seed_B (a : ℝ → ℝ) (ε : ℝ) :
    ((seed a).scale ε).B = fun t => ε * (seed a).B t := by
  funext t
  dsimp only [Twist.B,Twist.scale]
  ring

theorem separate (hk : 8 ≤ k) (h : Cutoff a) (hd : 0 < d) (he : 0 < ε)
    (hm : (Y k d (inputs v c)).Marked l ((seed a).scale ε)) :
    ¬ EqOn (Y k d (inputs v c)).z.b ((seed a).scale ε).b heights := by
  intro heq
  let u := (Y k d (inputs v c)).z
  have ht : u.Regular := (recorded hk d v c).regular
  obtain ⟨z,hz⟩ := h.target k
  have hj := ht.jets (hz.scale ε).regular heq
  obtain ⟨f,g,hg,_,hh⟩ := hm
  have hr := hg.unique (chart_regular.curls (metric_regular d) ht drift_regular)
  have heq' : EqOn g (fun t => slope d * ((seed a).scale ε).B t) heights := by
    intro t ht'
    rw [hr.2 ht']
    change (metric d).B u t = _
    simp only [Profile.B,metric,neg_mul_neg,
      mul_zero,zero_mul,add_zero,slope,Twist.B,hj.1 ht',hj.2.1 ht',hj.2.2 ht']
  obtain ⟨i,hi,hn⟩ := h.infinite_second l
  have hc : slope d * moment ((seed a).scale ε).B (2*i) = moment ((seed a).scale ε).B (2*i) :=
    (moment_scale _ _ _).symm.trans
      ((pair_congr heq'.symm (fun _ _ => rfl)).trans (hh _ hi))
  rw [seed_B,moment_scale] at hc
  have hs : 1 < slope d := Real.one_lt_exp_iff.mpr (by linarith [le_max_left d 0])
  exact hs.ne' (mul_right_cancel₀ (mul_ne_zero he.ne' hn) (hc.trans (one_mul _).symm))

/-- Satisfy the exact hypotheses and invoke the exact conclusion on a
genuine nonzero two-row seed. In this example no projected witness may
also solve the conformal twist condition. -/
theorem distinct (hk : 8 ≤ k) (hl : 2 ≤ l) (s : ℕ) (h : Cutoff a) {r : ℝ} (hr : 0 < r) :
    ∃ z w : Coeff, ∃ D M : ℝ, Target k z (seed a) ∧ Target s w (seed a) ∧
      0 < D ∧ D ≤ 1 ∧ ‖seedLow l (D • w)‖ + ‖seedHigh l (D • w)‖ ≤ 1 ∧
      seedLow l (D • w) ≠ 0 ∧ seedHigh l (D • w) ≠ 0 ∧
      ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
        let ε := D * e
        Physical l (F k M d ε) (U k d) (G k d) (Y k d) ((seed a).scale ε) (ε • z) (r*ε) d ∧
        ∀ v c, (Y k d (inputs v c)).Marked l ((seed a).scale ε) →
          ¬ EqOn (Y k d (inputs v c)).z.b ((seed a).scale ε).b heights := by
  obtain ⟨z,w,D,hz,hw,hD,hs,hb,hlow,hhigh,_⟩ := h.normalized k s l hl
  obtain ⟨M,hM⟩ := solutions hk l hz hr
  refine ⟨z,w,D,M,hz,hw,hD,hs,hb,hlow,hhigh,?_⟩
  have ht : Tendsto (fun e => D*e) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hh : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_right nhdsWithin_le_nhds
    exact ⟨by simpa using hh.const_mul D,
      eventually_mem_nhdsWithin.mono fun _ he => mul_pos hD he⟩
  filter_upwards [hM,eventually_mem_nhdsWithin] with d hm hd
  filter_upwards [ht.eventually hm,eventually_mem_nhdsWithin] with e he he'
  exact ⟨he,fun _ _ => separate hk h hd (mul_pos hD he')⟩

theorem testcase : ∃ a : ℝ → ℝ, Cutoff a :=
  ⟨exampleCutoff (π/8),example_cutoff (by positivity) (by linarith [Real.pi_pos])⟩

end Vacuum.Fixed.AngularAudit
