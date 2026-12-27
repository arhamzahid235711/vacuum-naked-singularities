module

public import Vacuum.Geometry.ExtremeSobolev
import Mathlib.Tactic.NormNum

/-!
Recover the low mixed bound on W₀ and the w^(7/6) pointwise bound
directly from the high curvature volume. Give also the unweighted
mixed bounds on all four other slots needed in the transverse rows.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory Set Filter Round Shell

variable {S : Set Vec} {M : Lorentz} {E : Tetrad} {n k : ℕ} {a b A : ℝ} {x : Vec}

def lowPower (i : Fin 5) : ℝ := if i = 0 then 4/3 else 0

theorem lowPower_nonneg (i : Fin 5) : 0 ≤ lowPower i := by
  unfold lowPower
  split_ifs <;> norm_num

theorem lowPower_le (hx : Annular x) (i : Fin 5) :
    mag (lowPower i) x ≤ curvatureWeight (x 0/x 1) i.val := by
  by_cases hi : i = 0
  · subst i
    exact le_rfl
  have hn : i.val ≠ 0 := fun h₀ => hi (Fin.ext h₀)
  simp only [lowPower,hi,↓reduceIte,mag_zero,curvatureWeight,hn]
  split_ifs
  · exact le_rfl
  exact hx.band.strong

theorem SmoothPiece.slot_smooth (h : SmoothPiece M E n S) (i : Fin 5)
    (x : Vec) (hx : x ∈ S) : ContDiffAt ℝ n (fun y => W M E y i) x :=
  (contDiffAt_pi.mp (h.reserve hx).W_reg i).of_le (Nat.cast_le.mpr (Nat.le_succ _))

theorem SmoothPiece.curvature_finite (h : SmoothPiece M E n S) :
    IntegrableOn (curvatureSum n (W M E)) S := by
  have hk : S ⊆ patch := fun x hx => (h.reserve hx).patch_mem
  have hh (i : Fin 5) : IntegrableOn (fun x => curvatureWeight (x 0/x 1) i.val) S := by
    unfold curvatureWeight
    by_cases hi : i.val=0
    · simp only [hi,↓reduceIte]
      exact compact_mag h.compact hk (by norm_num : (-1:ℝ) < 4/3)
    by_cases hj : i.val=1
    · simp only [hj,one_ne_zero,↓reduceIte]
      exact integrableOn_const h.compact.measure_lt_top.ne
    simp only [hi,hj,↓reduceIte]
    exact singular_compact h.compact
  rw [show curvatureSum n (W M E) = _ from funext fun x => (curvature_total n (W M E) x).symm]
  exact integrable_finsetSum _ fun i _ => (hh i).mul_continuousOn
    (fun y hy => (sumSq_cont (h.slot_smooth i y hy)).continuousWithinAt) h.compact

theorem SmoothPiece.low_slot (h : SmoothPiece M E n (RatioBand.strip a b)) (i : Fin 5)
    (he : (∫ y in RatioBand.strip a b, curvatureSum n (W M E) y) ≤ A) :
    (∫ y in RatioBand.strip a b, weightedSum n (lowPower i) (fun x => W M E x i) y) ≤ A := by
  have hi := weighted_cont (h.slot_smooth i) (lowPower_nonneg i)
  apply le_trans _ he
  apply integral_mono_ae (hi.integrableOn_compact h.compact) h.curvature_finite
  filter_upwards [ae_restrict_mem h.compact.measurableSet,
    ae_restrict_of_ae (Wedge.away 0 0)] with y hy hn
  have ha := (h.entry_domain (fun _ ht => (RatioBand.strip_iff.mp ht).1.2) .Bm).annulus _ hy hn
  exact (mul_le_mul_of_nonneg_right (lowPower_le ha i) (sumSq_nonneg ..)).trans
    (curvatureSum_ge n (W M E) ha i)

theorem SmoothPiece.low_mixed (h : SmoothPiece M E n (RatioBand.strip a b)) (i : Fin 5)
    (hab : a ≤ b) (hk : k+3 ≤ n)
    (he : (∫ y in RatioBand.strip a b, curvatureSum n (W M E) y) ≤ A) :
    ∃ P, MixedLow P (2*(slabCost k*A)) ∧ ∀ x ∈ RatioBand.strip a b,
      weightedSum k (lowPower i) (fun y => W M E y i) x ≤ P (x 1) (x 0) :=
  weighted_envelope (h.slot_smooth i) (lowPower_nonneg i) hab hk (h.low_slot i he)

theorem SmoothPiece.extreme_mixed (h : SmoothPiece M E n (RatioBand.strip a b))
    (hab : a ≤ b) (hk : k+3 ≤ n)
    (he : (∫ y in RatioBand.strip a b, curvatureSum n (W M E) y) ≤ A) :
    ∃ P, MixedLow P (2*(slabCost k*A)) ∧ ∀ x ∈ RatioBand.strip a b,
      extreme k (W M E) x ≤ P (x 1) (x 0) :=
  h.low_mixed 0 hab hk he

theorem SmoothPiece.extreme_point (h : SmoothPiece M E n (RatioBand.strip a b))
    (ha : a ≤ 0) (hb : 0 ≤ b) (hk : k+4 ≤ n)
    (he : (∫ y in RatioBand.strip a b, curvatureSum n (W M E) y) ≤ A)
    (hx : x ∈ RatioBand.strip a b) (hn : x 0 ≠ 0) :
    weightedSum k (7/3) (fun y => W M E y 0) x ≤ fullCost k (4/3) * A := by
  obtain ⟨hv,hs,h₂,h₃⟩ := RatioBand.strip_iff.mp hx
  have ht := dyadic_estimate ha hb hs (div_ne_zero hn (zero_lt_one.trans_le hv.1).ne')
    hv (square_point h₂ h₃) (h.slot_smooth 0) (lowPower_nonneg 0) hk (h.low_slot 0 he)
  change |x 0/x 1|^(lowPower 0 + 1) * sumSq _ _ (Round.travel _ (angles x) _) ≤ _ at ht
  rw [travel_self hv,show lowPower 0 + 1 = 7/3 by norm_num [lowPower]] at ht
  exact ht

end Vacuum.Geometry.Spin.Spherical.Calc
