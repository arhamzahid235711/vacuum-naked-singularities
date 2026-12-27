module

public import Vacuum.Cap.DividedEstimate
public import Vacuum.Geometry.MixedEnvelope

/-! Finiteness of the recovery norms follows from the two individual
geometry sums and curvature integrability, before any use of the
difference estimates. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison.Face

open Geometry Spin Shell Complex Spherical Calc Round

variable {P : Face} {n : ℕ} {ε : ℝ} {x : Vec}

theorem difference_size (P : Face) (x : Vec) (n : ℕ) :
    P.difference x ≤ 2*geometrySum n P.M P.E x + 2*geometrySum n P.N P.F x := by
  have hh (f g : Scalar) : normSq (f x-g x) ≤ 2*sumSq n f x + 2*sumSq n g x :=
    (norm_sub _ _).trans (add_le_add
      (mul_le_mul_of_nonneg_left (sumSq_ge (I:=[]) (n:=n) (Nat.zero_le _) f x) (by norm_num))
      (mul_le_mul_of_nonneg_left (sumSq_ge (I:=[]) (n:=n) (Nat.zero_le _) g x) (by norm_num)))
  unfold difference connectionGap frameGapSum geometrySum Defect.velocitySum
  rw [mul_add,mul_add,add_add_add_comm,add_comm (∑ i, normSq _)]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i _
    have he := hh (Defect.velocities.field i (velocity P.E)) (Defect.velocities.field i (velocity P.F))
    simpa only [Defect.velocities,← ofReal_sub,normSq_ofReal,sq] using he
  · exact Finset.sum_le_sum fun _ _ => hh _ _

theorem Sample.size (h : P.Sample n x ε) : P.difference x ≤ 4 * ε^2 := by
  linarith only [P.difference_size x n,h.left.small.bound,h.right.small.bound]

theorem Sample.angle_size (h : P.Sample n x ε) {j : Entry}
    (hj : j = .Bbar ∨ j = .Bm ∨ j = .Cm ∨ j = .Cbar) :
    angular (P.entry j) x ≤ 32 * bound x ε := by
  have ht := h.term _ hj
  have hh (i : Slot) (hi : Horizontal i) :
      normSq (D (axis i) (P.entry j) x) ≤ 16*bound x ε := by
    have he : D (axis i) (P.entry j) x =
        D (axis i) (connectionField P.M P.E j) x - D (axis i) (connectionField P.N P.F j) x :=
      D_sub _ ht.df ht.dg
    rw [he]
    apply (norm_sub _ _).trans
    linarith only [ht.p i hi,ht.q i hi]
  unfold angular
  linarith only [hh 2 (.inl rfl),hh 3 (.inr rfl)]

theorem Sample.gradient_size (h : P.Sample n x ε) : P.gradients x ≤ 128*bound x ε := by
  have hh : angular P.traceN x = angular (P.entry .Bbar) x := by
    simpa only [base_angular] using angularSum_congr h.traceN_germ 0
  rw [gradients,hh,Sample.traceL_entry]
  change angular (P.entry .Bm) x + angular (P.entry .Bbar) x + angular (P.entry .Cbar) x +
    angular (P.entry .Cm) x ≤ _
  linarith only [h.angle_size (j:=.Bm) (by simp),h.angle_size (j:=.Cbar) (by simp),
    h.angle_size (j:=.Bbar) (by simp),h.angle_size (j:=.Cm) (by simp)]

theorem Sample.incoming_size (h : P.Sample n x ε) : full P.incoming x ≤ 36*bound x ε := by
  have ht : normSq (P.incoming x) ≤ 4*bound x ε := by
    have he := mul_le_mul_of_nonneg_right h.size (loss_pos x)
    change normSq (P.entry .Bm x) ≤ _
    unfold bound
    linarith only [h.conn .Bm,he]
  have hs : angular P.incoming x ≤ 32*bound x ε := h.angle_size (j:=.Bm) (by simp)
  unfold full square
  linarith only [hs,ht]

theorem Sample.activation_size (h : P.Sample n x ε) :
    P.activated ε x ≤ P.curvature x + 336 * kernel (x 0) := by
  have he : envelope (x 0/x 1) ≤ 2*kernel (x 0) := h.region.kernel_le
  have hs : bound x ε ≤ 2*kernel (x 0) := h.clock.trans ((weak_env h.region.band).trans he)
  have hd : envelope (x 0/x 1)*P.difference x ≤ 2*kernel (x 0)*4 :=
    mul_le_mul he (h.size.trans (by linarith only [h.tiny])) (P.difference_nonneg _)
      (mul_nonneg (by norm_num) (kernel_nonneg _))
  have hv := mul_le_of_le_one_left
    (add_nonneg (mul_nonneg (Shell.envelope_nonneg (x 0/x 1)) (P.difference_nonneg x))
      (P.gradients_nonneg x)) h.tiny
  unfold activated exposure
  linarith only [hs,hd,hv,h.incoming_size,h.gradient_size]

theorem Sample.activated_cont (h : P.Sample n x ε) : ContinuousAt (P.activated ε) x := by
  have hf : ContDiffAt ℝ (↑(0+1:ℕ)) P.incoming x := by
    norm_num
    exact h.entry_reg .Bm
  have ha : ContinuousAt (angular P.incoming) x := by
    rw [← base_angular]
    exact (sumSq_cont (du_reg hf 2)).add (sumSq_cont (du_reg hf 3))
  exact h.exposure_cont.add (ha.add (continuous_normSq.continuousAt.comp hf.continuousAt))

end Vacuum.Cap.Comparison.Face
