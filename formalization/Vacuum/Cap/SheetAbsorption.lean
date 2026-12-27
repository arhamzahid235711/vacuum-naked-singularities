module

public import Vacuum.Cap.ConnectionReconstruction
public import Vacuum.Cap.LaterSheet

/-! Recover the weak metric and angular part of the bulk norm
by the signed curvature gap, without a prior estimate of that norm. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc Round Filter Set MeasureTheory

namespace Line

theorem powered {L : Line} {U : Vec → ℝ} {b : ℝ} {K : ℝ → ℝ}
    (hu : L.finite U) (hk : Integrable K) (hp : ∀ s, 0 ≤ K s) (hb : 0 ≤ b)
    (he : ∀ t ∈ L.ray, U (L.point t) ≤ K t * b) :
    L.integrate U ≤ (∫ t, K t) * b := by
  apply (integral_mono_ae hu (hk.integrableOn.mul_const b) (L.positive_ae.mono he)).trans
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right
    (setIntegral_le_integral hk (Eventually.of_forall hp)) hb

end Line

namespace Face

variable {P : Face} {n : ℕ} {x : Vec} {ε : ℝ} {L : Line}

def penalty (P : Face) (x : Vec) := envelope (x 0/x 1)*P.difference x

theorem penalty_nonneg (P : Face) (x : Vec) : 0 ≤ P.penalty x :=
  mul_nonneg (Shell.envelope_nonneg _) (P.difference_nonneg _)

theorem Sample.penalty_cont (h : P.Sample n x ε) : ContinuousAt P.penalty x :=
  (mag_reg (n:=0) (-(5/6)) h.left.chart.inside h.left.chart.off).continuousAt.mul h.gap_cont

theorem Sample.penalty_size (h : P.Sample n x ε) :
    P.penalty x ≤ P.curvature x + 8 * kernel (x 0) := by
  have hd := mul_le_mul h.region.kernel_le (h.size.trans (by linarith only [h.tiny] :
    4*ε^2 ≤ 4)) (P.difference_nonneg _) (mul_nonneg (by norm_num) (kernel_nonneg _))
  unfold Face.penalty
  change envelope (x 0/x 1) * P.difference x ≤ 2 * kernel (x 0) * 4 at hd
  linarith only [hd,P.curvature_nonneg x]

def kernelRate := kernelMass * (2*10^16)

theorem kernelRate_nonneg : 0 ≤ kernelRate :=
  mul_nonneg kernelMass_nonneg (by norm_num)

theorem Along.penalty (h : P.Along n ε L) (hu : L.finite P.penalty) :
    L.integrate P.penalty ≤ kernelRate * L.integrate (P.activated ε) := by
  rw [kernelRate, mul_assoc]
  apply Line.powered hu kernel_finite kernel_nonneg
    (mul_nonneg (by norm_num) h.activated_cost.total)
  intro t ht
  have hd := mul_le_mul (L.annular ht).kernel_le (h.recovered ht) (P.difference_nonneg _)
    (mul_nonneg (by norm_num) (kernel_nonneg _))
  change _ ≤ 2*kernel t*(10^16*L.integrate (P.activated ε)) at hd
  unfold Face.penalty
  change envelope ((L.point t) 0/(L.point t) 1) * P.difference (L.point t) ≤ 2 * kernel t * (10^16*L.integrate (P.activated ε)) at hd
  linarith only [hd]

end Face

namespace Sheet

open Face
variable {P Q : Face} {S : Sheet} {n : ℕ} {ε : ℝ}

theorem Rows.penalty (h : S.Rows P n ε) : S.finite P.penalty :=
  h.dominated (fun _ hs => hs.penalty_cont) P.penalty_nonneg
    (fun _ hs => hs.penalty_size)

theorem Rows.penalty_budget (h : S.Rows P n ε) :
    S.total P.penalty ≤ kernelRate * S.total (P.activated ε) :=
  h.by_rays h.penalty h.activated (fun _ _ hl hu _ => hl.penalty hu)

theorem Rows.splitting (h : S.Rows P n ε) :
    S.total (P.exposure ε) =
      S.total P.curvature + ε^2*(S.total P.penalty + S.total P.gradients) := by
  rw [← h.penalty.add h.gradients]
  apply (integral_add h.finite (Integrable.const_mul (h.penalty.plus h.gradients) (ε^2))).trans
  rw [integral_const_mul]
  rfl

theorem Double.exposure_balance (h : S.Double P Q n ε) :
    S.pair (P.exposure ε) (Q.exposure ε) =
      S.pair P.curvature Q.curvature + ε^2*(S.pair P.penalty Q.penalty +
        S.pair P.gradients Q.gradients) := by
  unfold pair
  rw [h.north.splitting,h.south.splitting]
  ring

theorem Double.penalty_budget (h : S.Double P Q n ε) :
    S.pair P.penalty Q.penalty ≤
      kernelRate * S.pair (P.activated ε) (Q.activated ε) := by
  unfold pair
  rw [mul_add]
  exact add_le_add h.north.penalty_budget h.south.penalty_budget

end Sheet

namespace Sheet

open Face

private theorem cross_absorb {a p g c K ε : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g)
    (hp : 0 ≤ p) (hj : p ≤ kernelRate * a)
    (hs : 2 * ((1+kernelRate)*K) * ε^2 ≤ 1)
    (hb : a + g ≤ K * (c + ε^2 * (p + g))) :
    a + g + p ≤ 2 * ((1+kernelRate)*K) * c := by
  have h1 := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 1+kernelRate by linarith only [kernelRate_nonneg])
  have h2 := mul_le_mul_of_nonneg_right hs (add_nonneg hp hg)
  linarith only [h1,h2,mul_nonneg kernelRate_nonneg hg,hj,ha]

theorem sheet_recovery :
    ∃ C : ℝ, 0 < C ∧ ∀ S P Q n ε, Double S P Q n ε → C*ε^2 ≤ 1 →
      S.pair (P.activated ε) (Q.activated ε) + S.pair P.gradients Q.gradients +
        S.pair P.penalty Q.penalty ≤ C * S.pair P.curvature Q.curvature := by
  obtain ⟨K,hK,hk⟩ := angular_recovery
  have hr := kernelRate_nonneg
  refine ⟨2*((1+kernelRate)*K),by positivity,?_⟩
  intro S P Q n ε h hs
  have hb := hk S P Q n ε h
  rw [h.exposure_balance] at hb
  exact cross_absorb
    (add_nonneg (S.total_nonneg _ (P.activated_nonneg ε))
      (S.total_nonneg _ (Q.activated_nonneg ε)))
    (add_nonneg (S.total_nonneg _ P.gradients_nonneg) (S.total_nonneg _ Q.gradients_nonneg))
    (add_nonneg (S.total_nonneg _ P.penalty_nonneg) (S.total_nonneg _ Q.penalty_nonneg))
    h.penalty_budget hs hb

end Sheet

end Vacuum.Cap.Comparison
