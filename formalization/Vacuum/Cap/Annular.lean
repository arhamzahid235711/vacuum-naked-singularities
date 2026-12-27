module

public import Vacuum.Cap.MeasuredGap

/-!
Positive-side signed estimate of UE-004 on a normalized annulus.
The two physical vacuum charts are comparable using only their individual
first-order shell sums. In particular no bound on their difference or
on W₀ is taken as input here.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc

def bulk (M N : Lorentz) (E F : Tetrad) (x : Vec) :=
  density (x 0/x 1) (W M E x-W N F x)

def cost (M N : Lorentz) (E F : Tetrad) (ε : ℝ) (x : Vec) :=
  ε^2*bulk M N E F x + ε^2*shapeCost M N E F x (x 0/x 1) +
    (connectionGap M N E F x + frameGapSum E F x) *
      (ε^2*envelope (x 0/x 1) + Calc.extreme 1 (W N F) x)

theorem cost_nonneg (M N : Lorentz) (E F : Tetrad) (ε : ℝ) (x : Vec) :
    0 ≤ cost M N E F ε x := by
  have he : 0 ≤ Calc.extreme 1 (W N F) x :=
    mul_nonneg (Band.pow_nonneg _) (sumSq_nonneg ..)
  exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (density_nonnegative ..))
    (mul_nonneg (sq_nonneg _) (shapeCost_nonneg ..)))
    (mul_nonneg (add_nonneg (connectionGap_nonneg ..) (frameGapSum_nonneg ..))
      (add_nonneg (mul_nonneg (sq_nonneg _) (envelope_nonneg _)) he))

theorem total (M N : Lorentz) (E F : Tetrad) (ε : ℝ) (x : Vec) :
    price M N E F x (x 0/x 1) (2*ε) (connectionGap M N E F x) (frameGap E F x) ≤
      16*cost M N E F ε x := by
  have ha := connectionGap_nonneg M N E F x
  have hb := frameGapSum_nonneg E F x
  have h₀ := mul_nonneg (sq_nonneg ε) (density_nonnegative (x 0/x 1) (W M E x-W N F x))
  have h₁ := mul_nonneg (sq_nonneg ε) (shapeCost_nonneg M N E F x (x 0/x 1))
  have h₃ := extreme_sum (n := 1) (by decide) (W N F) x
  have h₄ := mul_le_mul (show connectionGap M N E F x + 4*frameGapSum E F x ≤
      4*(connectionGap M N E F x + frameGapSum E F x) by linarith only [ha])
    (add_le_add (le_refl ((2*ε)^2*envelope (x 0/x 1))) h₃)
    (add_nonneg (mul_nonneg (sq_nonneg _) (envelope_nonneg _)) (extreme_nonneg ..))
    (by positivity)
  unfold price cost bulk
  rw [frameGap_sq]
  linarith only [h₀,h₁,h₄]

private theorem classical_metric {M : Lorentz} {E : Tetrad} {x : Vec} {n : ℕ}
    (h : ClassicalAt M E n x) : ContDiffAt ℝ 3 M.g x :=
  h.metric.of_le (by exact_mod_cast (show 3 ≤ n+3 by omega))

/-- The source cost uses the actual mixed extreme of solution two,
and the measured norms of the frame and shape differences. -/
theorem annular {M N : Lorentz} {E F : Tetrad} {x : Vec} {n : ℕ} {ε K : ℝ}
    (hn : 1 ≤ n) (h : ClassicalAt M E n x) (g : ClassicalAt N F n x)
    (he : 0 ≤ ε) (hs : ε ≤ 1/32768) (hk : |speed x| ≤ K)
    (he₁ : geometrySum n M E x ≤ ε^2) (he₂ : geometrySum n N F x ≤ ε^2)
    (hW : weightedLow n (W N F) x ≤ ε^2) (C : Cutoff) :
    M.divergence (current M N E F (coord 0) (coord 1) C) x + (C.μ / 256)*bulk M N E F x ≤
      16 * (10^11 * (1+(2*(1+K))^2)) * cost M N E F ε x := by
  have hp : Two M N E F x :=
    ⟨h.optical,g.optical,h.vacuum,g.vacuum,classical_metric h,classical_metric g,
      h.incoming.trans g.incoming.symm⟩
  have hm : GeometrySmall n M E x ε := ⟨h.annulus,he,he₁⟩
  have hg : GeometrySmall n N F x ε := ⟨g.annulus,he,he₂⟩
  have h₀ := (abs_nonneg _).trans hk
  have hc := hp.scaled h.incoming (h.chart h.off) (g.chart g.off)
    h.scale h.annulus.scale.2 h.annulus.radius_id (shell_shapes hm) (shell_shapes hg)
    (by linarith only [hs]) (by linarith only [hs,h₀])
    (hm.angular (by linarith only [hs]) hk) (tangent_inputs h hn hm) (tangent_inputs g hn hg)
    (light_inputs h.annulus hn hW) (measured_gap M N E F h.annulus)
    (measured_frame E F h.annulus) C
  refine hc.trans ?_
  rw [mul_comm (16 : ℝ),mul_assoc (10^11 * _)]
  exact mul_le_mul_of_nonneg_left (total M N E F ε x) (by positivity)

end Vacuum.Cap.Comparison
