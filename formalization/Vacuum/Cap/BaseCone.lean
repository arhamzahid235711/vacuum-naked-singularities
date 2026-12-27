module

public import Vacuum.Cap.PhysicalRecovery
public import Vacuum.Geometry.WedgeFlux
public import Vacuum.Geometry.TiltedFlux

/-! One-sided estimate for the moving bottom s = u/v > 0.
The term −s Jᵛ dominates the entire contribution of the first
entry in each pair and the two frame tilts. Thus the positive
part has an upper bound with no W₀, even along exceptional levels. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Spherical Calc Round Filter Set MeasureTheory Complex

variable {M : Lorentz} {E : Tetrad} {x : Vec} {n : ℕ} {ε s : ℝ}

theorem small_normal (h : SmallFields M E n x ε) (he : ε ≤ 1/8)
    (hs : 0 < s) (hh : x 0/x 1 = s) {i : Slot} (hi : i ≠ 0) :
    |E i x 0| ≤ s/4 := by
  have hx := h.small.annular
  have hu := (div_eq_iff hx.inside.2.ne').mp hh
  have hv := mul_pos hs hx.inside.2
  have hf : field i x 0 = 0 := by
    fin_cases i
    exact (hi rfl).elim
    all_goals simp [field]
  have hg := h.small.drift i 0
  simp [velocity,hf,abs_div] at hg
  rw [hu,abs_of_pos hv,div_le_iff₀ hv] at hg
  exact hg.trans ((mul_le_mul_of_nonneg_right he hv.le).trans (by
    linarith only [mul_le_mul_of_nonneg_left hx.scale.2 hs.le]))

theorem normal_cone (h : SmallFields M E n x ε) (he : ε ≤ 1/8)
    (hs : 0 < s) (hh : x 0/x 1 = s) :
    0 ≤ s - E 1 x 0 ∧ (-E 2 x 0)^2 + (-E 3 x 0)^2 ≤ 1 * (s - E 1 x 0) := by
  have hv := small_normal h he hs hh (show (1:Slot) ≠ 0 by decide)
  have hb := h.small.annular.band.unit
  rw [hh,abs_of_pos hs] at hb
  have hd (i : Slot) (hi : i ≠ 0) : (-E i x 0)^2 ≤ s^2/16 := by
    have ha := pow_le_pow_left₀ (abs_nonneg _) (small_normal h he hs hh hi) 2
    rw [sq_abs] at ha
    linarith only [ha]
  constructor
  · linarith only [hs,(abs_le.mp hv).2]
  linarith only [hd 2 (by decide),hd 3 (by decide),
    (abs_le.mp hv).2,mul_le_mul_of_nonneg_left hb hs.le,hs]

theorem bottom_pair (h : SmallFields M E n x ε) (he : ε ≤ 1/8)
    (hs : 0 < s) (hh : x 0/x 1 = s) (f g : Scalar) :
    sloped s (pairCurrent E f g x) ≤ 2*normSq (g x) := by
  obtain ⟨ha,hb⟩ := normal_cone h he hs hh
  have hn := current_cone zero_le_one ha hb (f x) (g x)
  have hv := normalized_v h.chart.toNormalizedAt
  norm_num [pairCurrent,sloped_apply,hv,normalGram,h.chart.incoming]
  linarith only [hn]

theorem bottom_weight (h : Annular x) (C : Cutoff) (i : Slot) :
    C.weights (coord 0) (coord 1) x i ∈ Icc 0 (12*rowWeight (x 0/x 1) i) := by
  obtain ⟨hl,hu⟩ := F_bounds C h.band i
  have hr : 0 ≤ rowWeight (x 0/x 1) i := by
    unfold rowWeight
    split
    exact Band.pow_nonneg _
    exact zero_le_one
  have hp := (mul_nonneg (div_nonneg C.size.1.le (by norm_num)) hr).trans hl
  have ht := mul_le_mul h.scale.2 hu hp (by norm_num)
  exact ⟨mul_nonneg h.inside.2.le hp,ht.trans_eq (by ring)⟩

def incomingPower (s : ℝ) (Y : Pack) (R : ℂ) :=
  power s * normSq (Y 1) + normSq (Y 2-R) + normSq (Y 3) + normSq (Y 4)

theorem incoming_power_eq (s : ℝ) (Y : Vec → Pack) (R : Scalar) (x : Vec) :
    (∑ i : Slot, rowWeight s i * normSq (right Y R i x)) = incomingPower s (Y x) (R x) := by
  simp [incomingPower,rowWeight,right,Fin.sum_univ_four]

theorem bottom_current (h : SmallFields M E n x ε) (he : ε ≤ 1/8)
    (hs : 0 < s) (hh : x 0/x 1 = s) (C : Cutoff) (Y : Vec → Pack) (R : Scalar) :
    sloped s (Spin.weighted E (C.weights (coord 0) (coord 1)) Y R x) ≤
      24*incomingPower s (Y x) (R x) := by
  rw [Spin.weighted,map_sum,← incoming_power_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hw := bottom_weight h.small.annular C i
  rw [hh] at hw
  rw [map_smul,smul_eq_mul]
  apply (mul_le_mul_of_nonneg_left (bottom_pair h he hs hh _ _) hw.1).trans
  apply (mul_le_mul_of_nonneg_right hw.2 (mul_nonneg (by norm_num) (normSq_nonneg _))).trans
  exact le_of_eq (by ring)

theorem incomingPower_nonneg (s : ℝ) (Y : Pack) (R : ℂ) : 0 ≤ incomingPower s Y R :=
  add_nonneg (add_nonneg (add_nonneg (mul_nonneg (Band.pow_nonneg _) (normSq_nonneg _))
    (normSq_nonneg _)) (normSq_nonneg _)) (normSq_nonneg _)

namespace Face

def delta (P : Face) := W P.M P.E - W P.N P.F
def diffCorrection (P : Face) := correction P.M P.E - correction P.N P.F

def incomingFlux (P : Face) (x : Vec) :=
  incomingPower (x 0/x 1) (P.delta x) (P.diffCorrection x)

theorem incomingFlux_nonneg (P : Face) (x : Vec) : 0 ≤ P.incomingFlux x :=
  incomingPower_nonneg ..

theorem bottom_flux {P : Face} (h : SmallFields P.M P.E n x ε) (he : ε ≤ 1/8)
    (hs : 0 < s) (hh : x 0/x 1 = s) (C : Cutoff) (A : Multiplier) :
    sloped s (P.measured C A x) ≤ 48*P.incomingFlux x := by
  obtain ⟨hl,hu⟩ := A.range x h.small.annular
  rw [measured,map_smul,smul_eq_mul,incomingFlux,hh]
  apply (mul_le_mul_of_nonneg_left
    (bottom_current h he hs hh C P.delta P.diffCorrection) hl).trans
  have hv := mul_le_mul_of_nonneg_right hu (incomingPower_nonneg s (P.delta x) (P.diffCorrection x))
  linarith only [hv]

end Face

end Vacuum.Cap.Comparison
