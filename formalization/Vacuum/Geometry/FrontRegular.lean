module

public import Vacuum.Geometry.FrontPriced
public import Vacuum.Geometry.TraceControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact differentiability counts of the geometric front fields.
The extra derivative of the trace in H is taken on a finite regular
piece. No quantitative estimate at that order is used. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set Complex
open scoped Topology ComplexConjugate

variable {M : Lorentz} {E : Tetrad} {x : Vec} {n : ℕ} {a b e B : ℝ}

theorem trace_reg (h : Reserve M E n x) :
    ContDiffAt ℝ (↑(n+1:ℕ)) (trL M E) x :=
  (connection_regular h 2 1 2).add (connection_regular h 3 1 3)

theorem expansion_reg (h : Reserve M E n x) :
    ContDiffAt ℝ (↑(n+1:ℕ)) (expansion M E) x :=
  (ofRealCLM.contDiff.contDiffAt.comp _ ((trace_reg h).div_const 2)).sub
    ((reciprocal_coeff _ h.patch_mem).of_le (by simp))

theorem lapse_reg (h : Reserve M E n x) :
    ContDiffAt ℝ (↑(n+1:ℕ)) (lapse M E) x :=
  ofRealCLM.contDiff.contDiffAt.comp _ (((connection_regular h 1 0 1).neg.div_const 2).neg)

theorem turn_rate_reg (h : Reserve M E n x) :
    ContDiffAt ℝ (↑(n+1:ℕ)) (turnRate M E) x :=
  ofRealCLM.contDiff.contDiffAt.comp _ (connection_regular h 1 2 3)

theorem comp_reg (h : Reserve M E n x) (i : Slot) :
    ContDiffAt ℝ n (compensated M E i) x := by
  have ht := trace_reg h
  have hb : ContDiffAt ℝ (↑(n+1:ℕ)) (boost M E i) x :=
    (connection_regular h i 0 1).neg.div_const 2
  have he := (h.tetrad i).of_le (Nat.cast_le.mpr (show n ≤ n+2 by omega))
  exact ((ht.fderiv_right (by simp)).clm_apply he).add
    ((ht.mul hb).of_le (Nat.cast_le.mpr (Nat.le_succ n)))

theorem gradient_reg (h : Reserve M E n x) :
    ContDiffAt ℝ n (gradient M E) x :=
  mk_regular (comp_reg h 2) (comp_reg h 3)

theorem cbar_reg (h : Reserve M E n x) :
    ContDiffAt ℝ (↑(n+1:ℕ)) (Cbar M E) x := by
  have hh := regular_cnj (shape_regular h 1).1
  rw [shearL_eq] at hh
  simpa only [starRingEnd_apply,star_star] using hh

theorem Gauge.fields (h : Gauge n M E a b e B) :
    WordBand (n+1) (expansion M E) ∧ WordBand (n+1) (shear M E) ∧
    WordBand (n+1) (gradient M E) := by
  refine ⟨fun _ hv z => ?_,fun _ hv z => ?_,fun _ hv z => gradient_reg (h.regular _ hv z)⟩
  · exact (expansion_reg (h.regular _ hv z)).of_le (Nat.cast_le.mpr (Nat.le_succ _))
  · exact (shape_regular (h.regular _ hv z) 1).1.of_le (Nat.cast_le.mpr (Nat.le_succ _))

theorem WordBand.smooth {F : Scalar} (h : WordBand n F) :
    FrontSmooth n F := fun _ hv y _ => h _ hv y

theorem gauge_control {F : Lorentz → Tetrad → Scalar}
    (hr : ∀ {M E x}, Reserve M E n x → ContDiffAt ℝ n (F M E) x)
    (hc : Control n (fun s : Site n => F s.M s.E) (fun s => s.geom n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M E a b e B}, SignedBand a b →
      RayBudget n M E (RatioBand.strip a b) e B → amount n (F M E) ≤ C*B^2 := by
  obtain ⟨C,hC,he⟩ := hc.estimate (RatioBand.compact (-1) (1/3)) RatioBand.included
  refine ⟨C,hC,?_⟩
  intro M E a b e B h hq
  apply attained_cut h.strict h.zero
  · exact fun y hy => sumSq_cont (hr (hq.reserve hy))
  apply (hq.geom.scale hC).lower
  filter_upwards [hq.regular] with y hy
  exact he ⟨M,E,y,hy.2.1,hy.2.2.trans hq.small⟩ (h.full hy.1)

end Vacuum.Geometry.Spin.Spherical.Round.Front
