module

public import Vacuum.Geometry.FrontCommuteCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Transport of every angular word between dyadic shells. Bounds
on transformed seam data are obtained from scalar matching of the
underlying fields and their ordinary initial conormal derivatives. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set MeasureTheory Complex
open scoped Topology

def base : Set Vec := atRatio 0 '' chartLabels

theorem compact : IsCompact base := labels_compact.image (atRatio_cont 0)

theorem inside : base ⊆ Calc.patch := by
  rintro _ ⟨w,hw,rfl⟩
  have hv := zero_lt_one.trans_le hw.1.1
  rw [atRatio_front]
  exact ⟨show 0 < w.1 - 0 by simpa,hv⟩

theorem valid {v : ℝ} (hv : v ∈ doubled) : onTile base 0 v := by
  intro z hz
  exact ⟨(v,z),⟨hv,hz⟩,atRatio_front _⟩

structure Step (n p : ℕ) (β A : ℝ) (E : Tetrad) (F : Scalar) : Prop where
  frame : FrameBand E β
  high : ∀ v ∈ doubled, ∀ z ∈ disk, ContDiffAt ℝ n (E 1) (place 0 v z)
  smooth : WordBand (n+1) F
  source : cutMass 0 (fullRate n p β E F) ≤ A

structure Steps (n p m N : ℕ) (β A : ℝ) (E L : ℕ → Tetrad) (F G : ℕ → Scalar) : Prop where
  small : 0 ≤ β
  size : 0 ≤ A
  left : ∀ i ≤ N, Step n p β A (E i) (F i)
  right : ∀ i ≤ N, Step n p β A (L i) (G i)
  clock : ∀ i ≤ N, Crosses (E i) (L i)
  shared : ∀ i ≤ N, Shared m (F i) (G i)
  seam : ∀ i < N, Seam p (F i) (F (i+1))
  leftInitial : slice 0 1 (sumSq n (F 0)) ≤ A
  rightInitial : slice 0 1 (sumSq n (G 0)) ≤ A

variable {n m N p : ℕ} {β A : ℝ} {e : Tetrad} {f : Scalar} {I : List Direction}
    {E L : ℕ → Tetrad} {F G : ℕ → Scalar}

theorem bracket_cont {e' : Scalar} {x : Vec} (h : pairTest n (e',f) x) :
    ContinuousAt (bracketRate n (e',f)) x := by
  have hf := h.2.of_le (Nat.cast_le.mpr (Nat.le_succ n))
  exact ((sumSq_cont h.1).mul (sumSq_cont (hf.of_le (Nat.cast_le.mpr (low_le _))))).add
    ((sumSq_cont (h.1.of_le (Nat.cast_le.mpr (low_le _)))).mul (sumSq_cont hf))

theorem Step.cont (h : Step n p β A e f) : FrontContinuous (fullRate n p β e f) := by
  intro v hv z hz
  have he := h.high v hv z hz
  have hf := h.smooth v hv z
  have hh (i : Slot) := bracket_cont (n:=n) (x:=place 0 v z) (e':=shift e i) (f:=f)
    ⟨shift_reg he i,hf⟩
  exact (((sumSq_cont (reduced_reg p (inside (valid hv z hz)) he hf)).add
    (hh 2)).add (hh 3)).add (continuousAt_const.mul (sumSq_cont
      (hf.of_le (Nat.cast_le.mpr (Nat.le_succ n)))))

theorem pay_word (p m : ℕ) (hi : I.length ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β A e f, 0 ≤ β → Step n p β A e f →
      cutMass 0 (bill p β e (turns I m f)) ≤ C * A := by
  obtain ⟨C,hC,hb⟩ := commuted_bill p m hi compact inside
  refine ⟨C,hC,fun β A e f hβ h => ?_⟩
  have hF := h.smooth.turn m (J:=I) (by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.source hC)
  unfold cutMass
  rw [← integral_const_mul]
  apply setIntegral_mono_on (bill_cont p h.frame hF).finite (h.cont.finite.const_mul _)
    labels_compact.measurableSet
  intro w hw
  simp only [Function.comp_apply,atRatio_front]
  exact hb _ _ _ _ hβ (valid hw.1 _ hw.2) (h.high _ hw.1 _ hw.2) (h.smooth _ hw.1 _)
    (h.frame.tangent _ hw.1 _ (inner hw.2)) (h.frame.clock _ hw.1 _ (inner hw.2))

theorem start_word (m : ℕ) (hi : I.length ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A f, WordBand (n+1) f → slice 0 1 (sumSq n f) ≤ A →
      slice 0 1 (plain (turns I m f)) ≤ C * A := by
  obtain ⟨C,hC,hb⟩ := turn_budget m hi compact inside
  refine ⟨C,hC,fun A f hf ha => ?_⟩
  have hv : (1:ℝ) ∈ doubled := by constructor <;> norm_num
  have hd : FrontSmooth n f := fun _ ht y _ => (hf _ ht y).of_le (Nat.cast_le.mpr (Nat.le_succ _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha hC)
  unfold slice
  rw [← integral_const_mul]
  apply setIntegral_mono_on ((hf.turn m (J:=I) (by omega)).plain_cont.slice_finite hv)
    ((hd.finite.slice_finite hv).const_mul _) disk_measurable
  exact fun y hy => hb _ _ (valid hv _ hy) (hd _ hv y hy)

end Vacuum.Geometry.Spin.Spherical.Round.Front
