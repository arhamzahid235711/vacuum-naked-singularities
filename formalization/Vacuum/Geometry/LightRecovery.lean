module

public import Vacuum.Geometry.PointCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A uniform pointwise estimate for all corrected second slots, before
or after one passes through u=0. The high input consists only of the
mixed conormal geometry norm and the signed curvature volume.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory RatioBand Set Round Filter Shell

variable {a b A B : ℝ} {n k : ℕ} {M : Lorentz} {E : Tetrad} {x : Vec} {i : Slot}

theorem second_recovery (k : ℕ) (hi : i ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {M : Lorentz} {E : Tetrad} {a b A B : ℝ},
      SmoothPiece M E n (RatioBand.strip a b) →
      (∀ y ∈ RatioBand.strip a b, y 0 ≠ 0 → ClassicalAt M E n y) →
      -1 ≤ a → a ≤ -(1/2) → 0 ≤ b → b ≤ 1/3 → k+4 ≤ n →
      (∫ y in RatioBand.strip a b, curvatureSum n (W M E) y) ≤ A →
      Attains (RatioBand.strip a b) (geometrySum n M E) B →
      geometryCost (k+1)*B ≤ 1 →
      ∀ x ∈ RatioBand.strip a b,
      sumSq k (second M E i) x ≤ C*(A + (geometryCost (k+1)*B)^2) := by
  obtain ⟨C,hC,hc⟩ := second_estimate k hi
  obtain ⟨D,hD,hd⟩ := correction_point k
  let K := crossRate k*C
  have hK := mul_nonneg (crossRate_nonneg k) hC
  have hl := fullCost_nonneg k 0
  have hs := slabCost_nonneg (k+1)
  let L := 8*(fullCost k 0 + D) + K * (8*slabCost (k+1)+4)
  refine ⟨L,by unfold L K; positivity,?_⟩
  intro n M E a b A B h hr ha hu hv hb hk he hg hh x hx
  have h₀ : a < b := by linarith
  have hA : 0 ≤ A := by
    apply le_trans _ he
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem h.compact.measurableSet,
      ae_restrict_of_ae (Wedge.away 0 0)] with y hy hn
    exact curvatureSum_nonneg _ _ (hr _ hy hn).annulus
  have ge (y : Vec) (hy : y ∈ RatioBand.strip a b) (hn : y 0 ≠ 0) :=
    geometry_sobolev hr hg h₀ hk hy hn (k:=k+1)
  have hrf := RatioBand.subset ha hb
  have hm := entryPoint_mem hx
  have hn : entryPoint a x 0 ≠ 0 := by
    intro hz
    have hz' := entryPoint_ratio hx
    rw [hz,zero_div] at hz'
    linarith
  have hp := hd ((hr _ hm hn).weaken (by omega)) (hrf hm)
    ((geometrySum_mono (Nat.le_succ k) _ _ _).trans (ge _ hm hn)) hh
  have ht := h.corrected_entry hu hv hk he hx hp i
  have hj := h.transport_line ha h₀.le hb hk he hx hC (i:=i)
    (fun y hy hy' => hc ((hr y hy hy').weaken (by omega)) (hrf hy) (ge y hy hy') hh)
  apply hj.trans
  have hf := sq_nonneg (geometryCost (k+1)*B)
  unfold L K
  linarith only [ht,mul_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤8) hl)
      (mul_nonneg hK (mul_nonneg (by norm_num : (0:ℝ)≤8) hs))) hf,
    mul_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤8) hD)
      (mul_nonneg hK (by norm_num : (0:ℝ)≤4))) hA]

theorem raw_recover (h : Reserve M E k x) (hx : Annular x)
    (hw : sumSq k (second M E i) x ≤ A)
    (hp : weightedSum k (1/3) (correction M E) x ≤ B) :
    weightedSum k (1/3) (fun y => W M E y i.succ) x ≤ 2*A+2*B := by
  have hm : mag (1/3) x ≤ 1 := (mag_anti hx (by norm_num)).trans_eq (mag_zero _)
  have hh := mul_le_of_le_one_left (sumSq_nonneg k (second M E i) x) hm
  have hu := (weightedSum_nonneg ..).trans hp
  by_cases hi : i = 1
  · have he : (fun y => W M E y i.succ) = fun y => second M E i y + correction M E y := by
      funext y
      simp [second,right,hi]
    have hd : ContDiffAt ℝ k (second M E i) x := by
      have hl := ((contDiffAt_pi.mp h.W_reg i.succ).sub h.P_reg).of_le
        (Nat.cast_le.mpr (Nat.le_succ k))
      change ContDiffAt ℝ _ (fun y => W M E y i.succ - if i = 1 then correction M E y else 0) _
      simpa only [hi,↓reduceIte] using hl
    rw [weightedSum,he]
    apply (mul_le_mul_of_nonneg_left (sumSq_add hd
      (h.P_reg.of_le (Nat.cast_le.mpr (Nat.le_succ k)))) (mag_nonneg (1/3) x)).trans
    unfold weightedSum at hp
    linarith only [hp,hh,hw]
  have he : (fun y => W M E y i.succ) = second M E i := by
    funext y
    simp [second,right,hi]
  rw [he,weightedSum]
  linarith only [hh,hw,hu,sumSq_nonneg k (second M E i) x]

end Vacuum.Geometry.Spin.Spherical.Calc
