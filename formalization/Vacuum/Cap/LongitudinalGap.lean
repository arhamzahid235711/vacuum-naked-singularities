module

public import Vacuum.Cap.LaterSheet
public import Vacuum.Geometry.FrameReserve

/-! The longitudinal connection and coordinate equations on the
normalized ray. The polar spin multiplies the improved boost rather
than the incoming shear. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison.Face

open Geometry Spin Shell Complex Spherical Calc Round Filter
open scoped Topology ComplexConjugate

variable {P : Face} {n : ℕ} {x : Vec} {ε : ℝ}

def spinProduct (P : Face) :=
  change (boostPair P.M P.E) (boostPair P.N P.F) (spinPart P.M P.E) (spinPart P.N P.F)

def boostProduct (P : Face) :=
  change (boostPair P.M P.E) (boostPair P.N P.F) (fun y => conj (boostPair P.M P.E y))
    (fun y => conj (boostPair P.N P.F y))

def coordProduct (P : Face) (i : Slot) :=
  change (fun y => conj (boostPair P.M P.E y)) (fun y => conj (boostPair P.N P.F y))
    (coordPart P.E i) (coordPart P.F i)

theorem Germ.long_law (h : P.Germ x) :
    normal P.long x =
      2*conj (P.wave 2 x) + 2*P.boostProduct x +
      imaginaryTwice (P.spinProduct x + P.boost x*polarSpin x) := by
  have ht : normal P.long x = D (P.E 0 x) (longitudinal P.M P.E) x -
      D (P.F 0 x) (longitudinal P.N P.F) x := by
    rw [h.N_left,h.N_right]
    exact D_sub _ (longitudinal_diff h.left) (longitudinal_diff h.right)
  rw [ht,N_longitudinal h.left h.vacuum_left,N_longitudinal h.right h.vacuum_right]
  simp only [longProduct,imaginaryTwice,boostProduct,spinProduct,spinPart,boost,wave,change,
    Pi.sub_apply,map_sub,map_mul,map_add]
  ring

theorem Sample.shift_law (h : P.Sample n x ε) (j : Slot) :
    normal (P.shift j) x =
      realTwice (P.coordProduct j x + conj (P.boost x)*screenCoord field j x) -
      (1/2:ℂ) * realTwice (P.long x) * ↑(axis 0 j) := by
  have ht : normal (P.shift j) x = D (axis 0) (longitudinalCoord P.E j) x -
      D (axis 0) (longitudinalCoord P.F j) x :=
    D_sub _ (longitudinalCoord_diff h.here.left j) (longitudinalCoord_diff h.here.right j)
  rw [ht,N_longitudinalCoord h.here.left h.left.chart.fixed,
    N_longitudinalCoord h.here.right h.right.chart.fixed]
  simp only [longVelocity,realTwice,coordProduct,coordPart,boost,long,change,
    Pi.sub_apply,map_sub,map_mul,map_add]
  ring

theorem imaginary_bound (z : ℂ) : normSq (imaginaryTwice z) ≤ 4*normSq z := by
  apply (norm_sub z (conj z)).trans
  rw [normSq_conj]
  ring_nf
  exact le_rfl

theorem double_bound (z : ℂ) : normSq (realTwice z) ≤ 4*normSq z := by
  apply (norm_add z (conj z)).trans
  rw [normSq_conj]
  ring_nf
  exact le_rfl

theorem Sample.long_rate (h : P.Sample n x ε) (hz : angles x ∈ disk) :
    normSq (normal P.long x) ≤ 1024 * (P.exposure ε x + normSq (P.boost x)) := by
  have ha : normSq (P.boostProduct x) ≤ 4*P.exposure ε x :=
    h.linear_boost.product h.linear_boost.conj h.region
  have hb : normSq (P.spinProduct x) ≤ 4*4*P.exposure ε x :=
    h.linear_boost.by_multiple h.spin_multiple h.region
  have hc : normSq (P.boost x*polarSpin x) ≤ normSq (P.boost x)*8 := by
    rw [normSq_mul]
    exact mul_le_mul_of_nonneg_left (flat_spin h.region hz) (normSq_nonneg _)
  have hd := (P.wave_late h.region (j:=2) (by decide)).trans (P.exposure_curvature ε x)
  rw [h.here.long_law]
  have hf := norm_add (2*conj (P.wave 2 x)) (2*P.boostProduct x)
  rw [norm_two_mul,norm_two_mul,normSq_conj] at hf
  apply (norm_add _ _).trans
  linarith only [ha,hb,hc,hd,hf,norm_add (P.spinProduct x) (P.boost x*polarSpin x),
    imaginary_bound (P.spinProduct x+P.boost x*polarSpin x),P.exposure_nonneg ε x,
    normSq_nonneg (P.boost x)]

theorem Sample.shift_zero_rate (h : P.Sample n x ε) :
    normSq (normal (P.shift 0) x) ≤
      64 * (normSq (P.long x) + x 0^2 * P.exposure ε x) := by
  have hc : normSq (P.coordProduct 0 x) ≤ 4*(2*componentWeight 0 x)*P.exposure ε x :=
    h.linear_boost.conj.by_multiple (h.coord_multiple 0) h.region
  rw [componentWeight,ite_eq_left rfl] at hc
  have hf : screenCoord field 0 x = 0 := by
    apply Complex.ext <;> simp [screenCoord,field]
  rw [h.shift_law,hf,mul_zero,add_zero,show axis 0 0 = 1 by simp,ofReal_one,mul_one]
  apply (norm_sub _ _).trans
  rw [normSq_mul,show normSq (1/2:ℂ) = 1/4 by simp; norm_num]
  linarith only [hc,double_bound (P.coordProduct 0 x),double_bound (P.long x),
    normSq_nonneg (P.long x)]

theorem Sample.shift_spatial_rate (h : P.Sample n x ε) (hz : angles x ∈ disk)
    {j : Slot} (hj : j ≠ 0) :
    normSq (normal (P.shift j) x) ≤
      128 * (P.exposure ε x + normSq (P.boost x)) := by
  have hc : normSq (P.coordProduct j x) ≤ 4*(2*componentWeight j x)*P.exposure ε x :=
    h.linear_boost.conj.by_multiple (h.coord_multiple j) h.region
  rw [componentWeight,ite_eq_right hj] at hc
  have hy : axis 0 j = 0 := by fin_cases j <;> simp_all only [ne_eq,axis] <;> simp_all
  rw [h.shift_law,hy,ofReal_zero,mul_zero,sub_zero]
  apply (double_bound _).trans
  have hh := norm_add (P.coordProduct j x) (conj (P.boost x)*screenCoord field j x)
  rw [normSq_mul,normSq_conj] at hh
  linarith only [hc,hh,P.exposure_nonneg ε x,
    mul_le_mul_of_nonneg_left (flat_screen h.region hz j) (normSq_nonneg (P.boost x))]

theorem shift_identity (P : Face) (hx : Annular x) (j : Slot) :
    normSq (P.shift j x) = componentWeight j x * P.drift 1 j x ^ 2 := by
  rw [shift,Pi.sub_apply,longitudinalCoord,longitudinalCoord,← ofReal_sub,normSq_ofReal,← sq]
  by_cases hj : j=0
  · subst j
    simp [componentWeight,drift,velocity,← sub_div,← mul_pow,mul_div_cancel₀ _ hx.off]
  · simp [componentWeight,drift,velocity,hj]

theorem Sample.long_regular (h : P.Sample n x ε) : ContDiffAt ℝ 1 P.long x := by
  have hg {M : Lorentz} {E : Tetrad} (hr : SmallFields M E n x ε) :
      ContDiffAt ℝ 1 (longitudinal M E) x :=
    (longitudinal_regular hr.reserve).of_le (by norm_num)
  exact (hg h.left).sub (hg h.right)

theorem Sample.shift_regular (h : P.Sample n x ε) (j : Slot) :
    ContDiffAt ℝ 1 (P.shift j) x := by
  have hh {M : Lorentz} {E : Tetrad} (hk : SmallFields M E n x ε) :
      ContDiffAt ℝ 1 (longitudinalCoord E j) x :=
    ofRealCLM.contDiff.contDiffAt.comp _
      ((contDiffAt_pi.mp (hk.chart.tetrad 1) j).of_le
        (by exact_mod_cast (show 1 ≤ n+2 by omega)))
  exact (hh h.left).sub (hh h.right)

theorem Sample.screen_regular (h : P.Sample n x ε) : ContDiffAt ℝ 1 P.screen x := by
  have hh {M : Lorentz} {E : Tetrad} (hk : SmallFields M E n x ε) :
      ContDiffAt ℝ 1 (screenSpin M E) x :=
    (mk_regular (connection_regular hk.reserve 3 2 3)
      (connection_regular hk.reserve 2 2 3)).of_le (by norm_num)
  exact (hh h.left).sub (hh h.right)

end Vacuum.Cap.Comparison.Face
