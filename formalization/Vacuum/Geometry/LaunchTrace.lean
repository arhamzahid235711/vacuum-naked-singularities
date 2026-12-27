module

public import Vacuum.Geometry.LaunchOutgoing
import Mathlib.Tactic.Positivity

/-! Initial data for all three dyadic front recurrences. This uses the
actual first-v trace, and controls the mixed conormal words there,
not just the angular energies. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch.FrontData

open Calc Filter Set Complex Round MeasureTheory Shell
open scoped Topology ContDiff

variable {n m : ℕ}

def frontTable (n : ℕ) : Table {p : Trial n // p.x 0 = 0} :=
  ⟨fun p => p.val.x,fun p => p.val.e,fun p => p.val.near.nonneg,fun p => p.val.small⟩

theorem word_price (t : Front.Channel) (hm : m+2 ≤ n) (w : List Slot) (hw : w.length ≤ m) :
    Priced (frontTable n) (fun p => normSq (iter w (component t p.val.M p.val.E) p.val.x)) := by
  have hh := compare t hm
  obtain ⟨A,hA,ha⟩ := (hh.word Trial.compact_mem w (m:=0) (by simpa)).here
  refine ⟨A^2,by positivity,?_⟩
  intro p
  have hz : iter w (component t spacetime field) p.val.x = 0 :=
    iter_zero_trace p.property (hh.second p.val) hw
      ((region_open.eventually_mem p.val.inside).mono fun _ hx hu => vanish t hx hu)
  have ht := (ha p.val).2.2
  simp only [Trial.base,hz,sub_zero] at ht
  simp only [normSq_eq_norm_sq,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ht 2

theorem price (t : Front.Channel) (hm : m+2 ≤ n) :
    Priced (frontTable n) (fun p => sumSq m (component t p.val.M p.val.E) p.val.x) := by
  unfold sumSq
  apply Priced.sum
  exact fun w hw => word_price t hm w ((mem_bundle _ _).mp hw)

theorem start (n : ℕ) (t : Front.Channel) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {M E f z c e}, First n M E f z c e → e ≤ 1 →
      ∀ v ∈ doubled, slice 0 v (sumSq n (component t M E)) ≤ D*e^2 := by
  have hm : n+2 ≤ n+3 := by omega
  obtain ⟨D,hD,hd⟩ := price t hm
  refine ⟨volume.real disk * D,mul_nonneg measureReal_nonneg hD,?_⟩
  intro M E f z c e h he v hv
  have hc : IsCompact disk := isCompact_Icc
  let F := sumSq n (component t M E)
  have hr : ContinuousOn (F ∘ place 0 v) disk := by
    intro y hy
    let p := (h.sample he (h.band.front hv hy)).trial
    exact ((sumSq_cont ((compare t hm).first p)).comp (f:=place 0 v)
      (place_regular _ _ _ 1).continuousAt).continuousWithinAt
  have hh : IntegrableOn (fun _ : Point => D*e^2) disk :=
    integrableOn_const hc.measure_lt_top.ne
  apply (integral_mono_ae (hr.integrableOn_compact hc) hh ?_).trans
  · rw [setIntegral_const,smul_eq_mul,mul_assoc]
  filter_upwards [ae_restrict_mem hc.measurableSet] with y hy
  exact hd ⟨(h.sample he (h.band.front hv hy)).trial,rfl⟩

theorem first (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {q : Front.Piece n} {f z c e},
      First n q.M q.E f z c e → e ≤ 1 → ∀ t : Front.Channel,
      slice 0 1 (sumSq n (t.field q)) ≤ D*e^2 := by
  obtain ⟨A,hA,ha⟩ := start n .trace
  obtain ⟨B,hB,hb⟩ := start n .shear
  obtain ⟨C,hC,hc⟩ := start n .compensated
  refine ⟨A+B+C,by positivity,?_⟩
  intro q f z c e h he t
  have hv : (1:ℝ) ∈ doubled := by constructor <;> norm_num
  cases t
  · exact (ha h he _ hv).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg e))
  · exact (hb h he _ hv).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg e))
  exact (hc h he _ hv).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg e))

end Vacuum.Geometry.Spin.Spherical.Launch.FrontData
