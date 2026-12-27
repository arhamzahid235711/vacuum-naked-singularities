module

public import Vacuum.Global.NormalizedFrame

/-!
# Vanishing defect on the full source patch (MS-R2)

The metric transpose bound is applied at only one point. The target
Christoffels need only be bounded, and the error in the parallel
equation has the order t (1+‖J‖)³ from the centre estimate.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace Vacuum.Global

theorem make_approx_frame {A D : CoordinateData} {Φ : R4 → R4} {S : Set R4}
    {z : R4} {t C B M L : ℝ} (ht : 0 < t) (hc : 0 < C) (hb : 0 < B)
    (hm : 0 ≤ M) (hl : 0 < L) (hz : z ∈ S)
    (hg : ∀ v, ‖v‖ ≤ C * ‖A.g z v‖) (hD : ‖D.g (Φ z)‖ ≤ B)
    (hJ : ‖scaledJet t Φ z‖ ≤ L)
    (h : ∀ x ∈ S, IsometryJet (A.scaled t) D Φ x ∧
      ‖D.Γ (Φ x)‖ ≤ M ∧ ‖scaledJet t Φ x‖ ≤ 2 * L) :
    ApproxFrame A.Γ z S (normalizedFrame t Φ z) ((4*C*B*M)*(t*L^3)) := by
  have h₀ := (h z hz).1
  have hi := h₀.scaled_invertible ht
  have hinv := (metric_inverse_bound hg hc hi (h₀.scaled_metric ht)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hD hc.le) hJ (norm_nonneg _) (by positivity))
  refine ⟨by positivity,?_,fun x hx => (h x hx).1.normalized_derivative.differentiableAt.hasFDerivAt,?_⟩
  · ext u : 1
    exact hi.inverse_apply_eq.mpr rfl
  intro x hx
  obtain ⟨hj,hΓ,hscale⟩ := h x hx
  refine (hj.normalized_residual ht).trans ?_
  exact (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_right hinv ht.le) hΓ (norm_nonneg (D.Γ (Φ x))) (by positivity))
    (pow_le_pow_left₀ (norm_nonneg (scaledJet t Φ x)) hscale 2) (sq_nonneg _) (by positivity)).trans
    (le_of_eq (by ring))

namespace ScalingPatch
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {A D : CoordinateData}
  {e : OpenPartialHomeomorph Y R4} {S : Set R4} {z q : R4} {R d M : ℝ}
  {F : ℝ → R4 → Y} (P : ScalingPatch A D e S q R d M)

include P

theorem approx (H : ∀ᶠ t in 𝓝[>] (0 : ℝ), ScaleMap A D e S (F t) t)
    (hz : z ∈ S) (h : ScaleLimit e q F z) (ha : A.RegularAt z) (hd : D.RegularAt q) :
    ∃ δ : ℝ → ℝ, Tendsto δ (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ApproxFrame A.Γ z S (normalizedFrame t (e ∘ F t) z) (δ t) := by
  obtain ⟨C,hc,hg⟩ := ha.signature.dual_bound
  obtain ⟨B,hb⟩ := exists_gt ‖D.g q‖
  let L := fun t => 1 + ‖scaledJet t (e ∘ F t) z‖
  have hsmall : SmallScale L := h.matrix.one_add (Eventually.of_forall fun _ => norm_nonneg _)
  have hbd : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖D.g (e (F t z))‖ < B :=
    ((ContinuousAt.norm (f := D.g) hd.metric).tendsto.comp h.point).eventually (eventually_lt_nhds hb)
  refine ⟨fun t => (4*C*B*M)*(t*L t^3),?_,?_⟩
  · simpa only [mul_zero] using (show Tendsto _ _ _ from hsmall).const_mul (4*C*B*M)
  filter_upwards [scale_pos,H,hbd,P.uniform H hz h] with t ht hs hB hp
  refine make_approx_frame (D := D) ht hc (lt_of_le_of_lt (norm_nonneg (D.g q)) hb)
    P.bound (by dsimp [L]; positivity) hz hg hB.le (le_add_of_nonneg_left zero_le_one) ?_
  intro x hx
  obtain ⟨he,hr,hJ,-⟩ := hp _ hx
  exact ⟨hs.jet _ hx he,P.target _ (mem_closedBall.mpr
    (by rw [dist_eq_norm]; exact hr.le)),hJ.le⟩

end ScalingPatch
end Vacuum.Global
