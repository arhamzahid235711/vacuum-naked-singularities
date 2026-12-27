module

public import Vacuum.Global.ScaleFrame

/-!
# Stability from a single prescribed value for the coframe equation

On a sufficiently small closed ball, the supremum of the difference
of two approximate parallel coframes is controlled just by their
two errors. The proof uses a maximum point and a straight segment.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace Vacuum.Global

theorem parallelRhs_diff (P Q : End4) (G : Symbol4) :
    ‖parallelRhs P G - parallelRhs Q G‖ ≤ ‖P-Q‖ * ‖G‖ := by
  rw [show parallelRhs P G - parallelRhs Q G = parallelRhs (P-Q) G by ext; rfl]
  exact parallelRhs_bound _ _

theorem approx_diff {P Q : End4} {G A B : Symbol4} {δ η : ℝ}
    (ha : ‖A - parallelRhs P G‖ ≤ δ) (hb : ‖B - parallelRhs Q G‖ ≤ η) :
    ‖A - B‖ ≤ δ + η + ‖P-Q‖ * ‖G‖ := by
  have h₁ := norm_sub_le_norm_sub_add_norm_sub A (parallelRhs P G) B
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (parallelRhs P G) (parallelRhs Q G) B
  have h₄ := norm_sub_rev (parallelRhs Q G) B
  linarith only [ha,hb,h₁,h₂,h₄,parallelRhs_diff P Q G]

/-- A short enough ball to absorb the first-order term. -/
structure FrameBall (G : R4 → Symbol4) (z : R4) (r M : ℝ) : Prop where
  radius : 0 < r
  bound : 0 ≤ M
  size : ∀ x ∈ closedBall z r, ‖G x‖ ≤ M
  short : r * M ≤ 1/2

namespace FrameBall
variable {G : R4 → Symbol4} {z x : R4} {r M δ η : ℝ} {P Q : R4 → End4}
  (h : FrameBall G z r M)
include h

theorem control (hp : ApproxFrame G z (closedBall z r) P δ)
    (hq : ApproxFrame G z (closedBall z r) Q η) (hx : x ∈ closedBall z r) :
    ‖P x-Q x‖ ≤ 2 * r * (δ+η) := by
  have hz := mem_closedBall_self (x := z) h.radius.le
  have hd (y : R4) (hy : y ∈ closedBall z r) := (hp.reg y hy).sub (hq.reg y hy)
  have hc : ContinuousOn (fun y => ‖(P - Q) y‖) (closedBall z r) :=
    fun y hy => ((hd y hy).continuousAt.norm).continuousWithinAt
  obtain ⟨y,hy,hmax⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨_,hz⟩ hc
  let K := ‖(P-Q) y‖
  have hk : 0 ≤ K := norm_nonneg _
  have hm (w : R4) (hw : w ∈ closedBall z r) : ‖P w - Q w‖ ≤ K := hmax hw
  have hb (w : R4) (hw : w ∈ closedBall z r) :
      ‖fderiv ℝ P w - fderiv ℝ Q w‖ ≤ δ + η + K*M :=
    (approx_diff (hp.residual w hw) (hq.residual w hw)).trans
      (add_le_add_right (mul_le_mul (hm _ hw) (h.size _ hw) (norm_nonneg (G w)) hk) _)
  have hs := (convex_closedBall z r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := P-Q) (f' := fun w => fderiv ℝ P w - fderiv ℝ Q w)
    (fun w hw => (hd w hw).hasFDerivWithinAt) hb hz hy
  have hz₀ : (P-Q) z = 0 := by rw [Pi.sub_apply,hp.anchor,hq.anchor,sub_self]
  rw [hz₀,sub_zero] at hs
  have hb' : ‖y-z‖ ≤ r := by rwa [← dist_eq_norm,← mem_closedBall]
  have hfin : K ≤ (δ+η+K*M) * r := hs.trans
    (mul_le_mul_of_nonneg_left hb' (add_nonneg (add_nonneg hp.nonneg hq.nonneg)
      (mul_nonneg hk h.bound)))
  exact (hm _ hx).trans (by linarith only [hfin,mul_le_mul_of_nonneg_right h.short hk])

end FrameBall
end Vacuum.Global
