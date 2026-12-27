module

public import Vacuum.Geometry.CollarAmounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Initial graph hypotheses of the coupled incoming and frame
transport estimates, derived from the true shifted outer geodesic
collar. No initial integral bounds are supplied. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell

theorem firstGraph_mass {a b : ℝ} (hab : a ≤ b) (F : Vec → ℝ) :
    (RatioBand.firstGraph hab).mass F = cutMass a F := by
  unfold InitialGraph.mass cutMass
  have he : (RatioBand.firstGraph hab).initial = atRatio a := by
    funext w
    exact separate_symm ..
  rw [he]
  rfl

theorem outer_frame (n : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {M E f z a b e B η},
      StepBudget n M E f z (RatioBand.strip a b) e B →
      (hs : SignedBand a b) → Outer n M E f z a η →
      0 ≤ η → η ≤ 1 → K*η ≤ e →
      FrameMass n M E f z (RatioBand.firstGraph hs.strict.le) e := by
  obtain ⟨A,hA,ha⟩ := CollarPoint.charges n
  let V := volume.real chartLabels
  have hv : 0 ≤ V := measureReal_nonneg
  let K := 1 + A*(V+5)
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K,hK,?_⟩
  intro M E f z a b e B η h hs ho hη he hh
  have ht := left_mem_Icc.mpr hs.strict.le
  have hm := h.tilt_mixed hs.reaches (by norm_num)
  have hp : cutMass a (tiltSize n f z) ≤ 5 := by
    apply (attained_cut hs.strict ht (fun _ hx => (h.tilted _ hx).continuous) hm).trans
    rw [one_div,inv_inv]
    linarith [h.small]
  have hj := cut_finite ht (show ContinuousOn (tiltSize n f z) _ from
    fun _ hx => (h.tilted _ hx).continuous.continuousWithinAt)
  have hr : IntegrableOn (fun _ => (1:ℝ)) chartLabels :=
    integrableOn_const labels_compact.measure_lt_top.ne
  have hf (i : MassSlot) :
      (RatioBand.firstGraph hs.strict.le).mass (fee n M E f z i) ≤ e^2 := by
    rw [firstGraph_mass]
    have hi := cut_finite ht (fee_cont h i)
    have hx (w : RayLabels) (hw : w ∈ chartLabels) :
        fee n M E f z i (atRatio a w) ≤ A*(η^2*(1+tiltSize n f z (atRatio a w))) := by
      have hx := atRatio_mem ht hw
      obtain ⟨N,Y,δ,hN,hy,hq⟩ := ho w hw
      exact ha i ⟨M,E,N,Y,f,z,_,η,δ,he,hN,hs.full hx,hy,(h.chart _ hx).optical,hq,
        h.tilt_reserve _ hx,(h.tilt_point hs hx).trans h.small⟩
    apply (integral_mono_ae hi (((hr.fun_add hj).const_mul (η^2)).const_mul A)
      ((ae_restrict_mem labels_compact.measurableSet).mono hx)).trans
    rw [integral_const_mul,integral_const_mul,integral_add hr hj,setIntegral_const,smul_eq_mul,
      mul_one]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add_right hp V) (sq_nonneg η)) hA).trans
    have hk : A*(V+5) ≤ K^2 := by
      nlinarith [show A*(V+5) ≤ K from le_add_of_nonneg_left zero_le_one]
    apply le_trans _ (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hK) hη) hh 2)
    rw [mul_pow,mul_comm (η^2),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  exact ⟨hf .propagated,hf .spin,hf .long,fun j => hf (.coord j),fun j => hf (.shift j)⟩

end Vacuum.Geometry.Spin.Spherical.Launch
