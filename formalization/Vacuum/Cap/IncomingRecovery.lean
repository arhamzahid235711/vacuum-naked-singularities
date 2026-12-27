module

public import Vacuum.Cap.SheetControl

/-! Incoming trace-free shear recovery without a trace of that field.
All costs are the measured physical quantities in the two charts of
each metric and are integrated over the entire positive sheet. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison.Sheet

open Geometry Spin Shell Complex Spherical Calc Round Filter Set MeasureTheory

variable {S : Sheet} {P Q : Face} {n : ℕ} {ε : ℝ} {A B C D E F : Vec → ℝ}

theorem finite.pair_int (ha : S.finite A) (hb : S.finite B) :
    IntegrableOn (fun u => both u S.v A B) S.interval :=
  Integrable.add ha.cut_int hb.cut_int

theorem finite.pair_cuts (ha : S.finite A) (hb : S.finite B) :
    S.pair A B = ∫ u in S.interval, both u S.v A B := by
  rw [pair,ha.total_cuts,hb.total_cuts]
  exact (integral_add ha.cut_int hb.cut_int).symm

theorem by_cuts (ha : S.finite A) (hb : S.finite B)
    (hc : S.finite C) (hd : S.finite D) (he : S.finite E) (hf : S.finite F) {c : ℝ}
    (h : ∀ u ∈ S.interval, both u S.v A B ≤ c*(both u S.v C D + both u S.v E F)) :
    S.pair A B ≤ c * (S.pair C D + S.pair E F) := by
  rw [ha.pair_cuts hb,hc.pair_cuts hd,he.pair_cuts hf,
    ← integral_add (hc.pair_int hd) (he.pair_int hf),← integral_const_mul]
  exact setIntegral_mono_on (ha.pair_int hb)
    (((hc.pair_int hd).add (he.pair_int hf)).const_mul c) measurableSet_Ioc h

theorem incoming_gain :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ S P Q n ε, Double S P Q n ε →
      S.pair (P.activated ε) (Q.activated ε) ≤ c * S.pair (P.exposure ε) (Q.exposure ε) := by
  obtain ⟨C,hC,hh⟩ := Face.Cut.incoming
  refine ⟨1+C*(1+2*10^12),le_add_of_nonneg_right (by positivity),?_⟩
  intro S P Q n ε h
  have hm := by_cuts h.north.incoming h.south.incoming h.north.traceN h.south.traceN
    h.north.spend h.south.spend (fun u hu => hh P Q n u S.v ε (h.cut hu))
  have hn := h.north.initial
  have hs := h.south.initial
  unfold pair at hm ⊢
  unfold Face.activated
  rw [h.north.exposure.add h.north.incoming,h.south.exposure.add h.south.incoming]
  linarith only [hm,mul_le_mul_of_nonneg_left hn hC,mul_le_mul_of_nonneg_left hs hC]

end Vacuum.Cap.Comparison.Sheet
