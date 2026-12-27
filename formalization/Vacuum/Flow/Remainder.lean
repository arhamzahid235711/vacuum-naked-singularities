module

public import Vacuum.Flow.Fields

/-!
# Uniform differentiability along a tube

The linearization error is small on the intersection with a ball about
the reference state. Convexity keeps the comparison inside the domain.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {S : Set E} {a b r ε : ℝ} {K L : ℝ≥0} {u v : ℝ → E}
  {f g : ℝ → E → E}

theorem Field.remainder (h : Field a b S f) (hc : IsCompact S) (hs : Convex ℝ S)
    (he : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc a b, ∀ x ∈ S, ∀ y ∈ S, dist y x < δ →
      ‖f t y - f t x - D f t x (y-x)‖ ≤ ε * ‖y-x‖ := by
  obtain ⟨δ,hδ,hd⟩ := uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hc).uniformContinuousOn_of_continuous h.dcont) _ he
  refine ⟨δ,hδ,?_⟩
  intro t ht x hx y hy hxy
  have hm := (hs.inter (convex_ball x δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => f t z - D f t x z) (f' := fun z => D f t z - D f t x)
    (C := ε) (x := x) (y := y)
    (fun z (hz : z ∈ S ∩ ball x δ) => ((h.diff t ht z hz.1).hasFDerivAt.sub
      (D f t x).hasFDerivAt).hasFDerivWithinAt) (fun z (hz : z ∈ S ∩ ball x δ) => by
        rw [← dist_eq_norm]
        apply (hd (t,z) ⟨ht,hz.1⟩ (t,x) ⟨ht,hx⟩ ?_).le
        rw [Prod.dist_eq,dist_self]
        exact max_lt hδ hz.2)
    ⟨hx,mem_ball_self hδ⟩ ⟨hy,hxy⟩
  rw [map_sub,sub_sub_sub_comm]
  exact hm

/-- Error equation for a first angular variation applied to a
specific increment. -/
theorem remainder_estimate (hu : Solves f a b u) (hv : Solves f a b v)
    {w : ℝ → E}
    (hw : ∀ t ∈ Icc a b, HasDerivWithinAt w (D f t (u t) (w t)) (Icc a b) t)
    (hk : ∀ t ∈ Icc a b, ‖D f t (u t)‖ ≤ K) (he : 0 ≤ ε)
    (hi : ‖v a - u a - w a‖ ≤ ε)
    (hd : ∀ t ∈ Icc a b, ‖f t (v t) - f t (u t) - D f t (u t) (v t-u t)‖ ≤ ε)
    (t : ℝ) (ht : t ∈ Icc a b) :
    ‖v t-u t-w t‖ ≤ factor K (b-a) * ε := by
  let R s := v s - u s - w s
  let B s := f s (v s) - f s (u s) - D f s (u s) (w s)
  have hR (s : ℝ) (hs : s ∈ Icc a b) : HasDerivWithinAt R (B s) (Icc a b) s :=
    ((hv _ hs).sub (hu _ hs)).sub (hw _ hs)
  have hB (s : ℝ) (hs : s ∈ Ico a b) : ‖B s‖ ≤ K * ‖R s‖ + ε := by
    have hl := Ico_subset_Icc_self hs
    have hL := (D f s (u s)).le_of_opNorm_le (hk _ hl) (R s)
    have heq : B s = D f s (u s) (R s) +
        (f s (v s) - f s (u s) - D f s (u s) (v s-u s)) := by
      unfold B R
      rw [map_sub]
      abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add hL (hd s hl))
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun _ h => (hR _ h).continuousWithinAt) (right hR) hi hB _ ht
  exact (h.trans (gronwallBound_mono he he K.coe_nonneg (sub_le_sub ht.2 le_rfl)
    )).trans_eq (factor_eq _ _ _)

end Vacuum.Flow
