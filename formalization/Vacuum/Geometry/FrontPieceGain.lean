module

public import Vacuum.Geometry.FrontSources
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Closing the geometric front sources. The old shift costs no
more than cubic size, and the nonlinear commutators cost quartic
size. Only the two flux channels and the lapse enter linearly. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front.Piece

open Calc Shell Filter Set Complex
open scoped Topology ComplexConjugate

variable {n p : ℕ} {F G : Piece n → Scalar} {C : ℝ}

theorem bracket_new (hn : 6 ≤ n) (hf : Old F) (hg : Old G) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ q : Piece n,
      cutMass 0 (bracketRate n (F q,G q)) ≤ D*q.new := by
  obtain ⟨A,hA,ha⟩ := hf.bound
  obtain ⟨B,hB,hb⟩ := hg.bound
  have hh := slabCost_nonneg (low n)
  refine ⟨(2*slabCost (low n))*(A*B),by positivity,fun q => ?_⟩
  apply (bracket_mass hn (hf.reg q) (hg.reg q)).trans
  rw [mul_assoc _ (A*B)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul (ha _) (hb _) (amount_nonneg ..) (mul_nonneg hA q.old_nonneg)).trans
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left q.quartic (mul_nonneg hA hB)

theorem paid (hn : 6 ≤ n) (hC : 0 ≤ C) (hf : Old F)
    (hh : Small (fun q => reduced p q.E (F q))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ q : Piece n,
      cutMass 0 (fullRate n p (C*q.B) q.E (F q)) ≤ D*q.new := by
  obtain ⟨R,hR,hr⟩ := hh.bound
  obtain ⟨P,hP,hp⟩ := hf.bound
  have hs := shift_old n (i:=2) (.inl rfl)
  have ht := shift_old n (i:=3) (.inr rfl)
  obtain ⟨U,hU,hu⟩ := bracket_new hn hs hf
  obtain ⟨V,hV,hv⟩ := bracket_new hn ht hf
  refine ⟨R+U+V+C*P,by positivity,fun q => ?_⟩
  have hl := (hh.reg q).finite
  have h₂ := bracket_continuous (hs.reg q) (hf.reg q)
  have h₃ := bracket_continuous (ht.reg q) (hf.reg q)
  have ha := mul_nonneg hC q.pos
  unfold fullRate
  rw [add_cut ((hl.add h₂).add h₃) ((hf.reg q).finite.scale _),add_cut (hl.add h₂) h₃,
    add_cut hl h₂,scale_cut,add_mul,add_mul,add_mul]
  refine add_le_add (add_le_add (add_le_add (hr q) (hu q)) (hv q)) ?_
  apply (mul_le_mul_of_nonneg_left (hp q) ha).trans
  rw [mul_mul_mul_comm C q.B]
  exact mul_le_mul_of_nonneg_left q.cubic (mul_nonneg hC hP)

theorem complete (hn : 6 ≤ n) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ q : Piece n, FrameBand q.E (C*q.B) →
      Step n 1 (C*q.B) (D*q.new) q.E (expansion q.M q.E) ∧
      Step n 1 (C*q.B) (D*q.new) q.E (shear q.M q.E) ∧
      Step n 2 (C*q.B) (D*q.new) q.E (gradient q.M q.E) := by
  obtain ⟨U,hU,hu⟩ := paid hn hC (expansion_old n) (trace_gain hn)
  obtain ⟨V,hV,hv⟩ := paid hn hC (shear_old n) (shear_gain hn)
  obtain ⟨W,hW,hw⟩ := paid hn hC (gradient_old n) (gradient_gain hn)
  refine ⟨U+V+W,by positivity,fun q h => ?_⟩
  have hd := q.posA.trans q.new_ge
  have he : ∀ v ∈ doubled, ∀ z ∈ disk, ContDiffAt ℝ n (q.E 1) (place 0 v z) :=
    fun _ ht y _ => ((q.gauge.regular _ ht y).tetrad 1).of_le (Nat.cast_le.mpr (by omega))
  obtain ⟨hu',hv',hw'⟩ := q.gauge.fields
  exact ⟨⟨h,he,hu',(hu _).trans (mul_le_mul_of_nonneg_right (by linarith only [hV,hW]) hd)⟩,
    ⟨h,he,hv',(hv _).trans (mul_le_mul_of_nonneg_right (by linarith only [hU,hW]) hd)⟩,
    ⟨h,he,hw',(hw _).trans (mul_le_mul_of_nonneg_right (by linarith only [hU,hV]) hd)⟩⟩

end Vacuum.Geometry.Spin.Spherical.Round.Front.Piece
