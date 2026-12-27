module

public import Vacuum.Global.TimelikeBarrier
public import Vacuum.Global.Conformal

/-!
# The timelike trace part of the conformal connection (MS-R3)

The Hessian estimate is derived from oriented metric germs. We keep the
full conformal trace, including its sign, and use a one-sided cone test
on the acceleration. This suffices for the upper logarithmic estimate.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

theorem Lorentzian.timelike_pair {g : Bilinear4} {T u v : R4} (hg : Lorentzian g)
    (hT : g T T < 0) (hu : FutureTimelike g T u) (hv : FutureTimelike g T v) :
    g u v < 0 := by
  obtain ⟨A,k,hk,ht,hA⟩ := hg.adapt hT
  obtain ⟨x,rfl⟩ := A.surjective u
  obtain ⟨y,rfl⟩ := A.surjective v
  obtain ⟨hxx,hx⟩ := hu
  obtain ⟨hyy,hy⟩ := hv
  rw [← ht, hA, mink_time_left] at hx hy
  rw [hA] at hxx hyy ⊢
  exact mul_neg_of_pos_of_neg hk (mink_strict_pair (neg_of_mul_neg_right hxx hk.le)
    (nonpos_of_mul_nonpos_right hyy.le hk) (neg_neg_iff_pos.mp (neg_of_mul_neg_right hx hk.le))
    (neg_neg_iff_pos.mp (neg_of_mul_neg_right hy hk.le)))

theorem IsometryJet.timelike_pull {A D : CoordinateData} {Φ : R4 → R4} {x v : R4}
    (h : IsometryJet A D Φ x) (hv : D.timelike (Φ x) (fderiv ℝ Φ x v)) :
    A.timelike x v := by
  have ht : D.timelike (Φ x) (fderiv ℝ Φ x (A.T x)) :=
    ⟨by rw [← h.metric_at]; exact h.src.orient, h.future⟩
  exact ⟨(h.metric_at _ _).trans_lt hv.1, (h.metric_at _ _).trans_lt
    (h.tgt.signature.timelike_pair h.tgt.orient ht hv)⟩

namespace ConformalJet
variable {A D : CoordinateData} {x v : R4} {Ω : R4 → ℝ}
  (h : ConformalJet A D Ω x)
include h

theorem timelike (hv : A.timelike x v) : D.timelike x v := by
  have ht : FutureTimelike (D.g x) (A.T x) (D.T x) :=
    ⟨h.tgt.orient, (h.tgt.signature.symm _ _).trans_lt h.future⟩
  have hsq := sq_pos_of_pos h.positive
  have hA : D.g x (A.T x) (A.T x) < 0 := by
    rw [h.metric_at]
    exact mul_neg_of_pos_of_neg hsq h.src.orient
  have hN : FutureTimelike (D.g x) (A.T x) v :=
    ⟨by rw [h.metric_at]; exact mul_neg_of_pos_of_neg hsq hv.1,
     by rw [h.metric_at]; exact mul_neg_of_pos_of_neg hsq hv.2⟩
  exact ⟨hN.1,h.tgt.signature.timelike_pair hA ht hN⟩

/-- The full Levi-Civita transformation, with G = grad_D Ω. -/
theorem full_connection {G : R4} (hG : ∀ z, D.g x G z = fderiv ℝ Ω x z) (v : R4) :
    D.Γ x v v - A.Γ x v v = (2 * fderiv ℝ Ω x v / Ω x) • v - (Ω x * A.g x v v) • G := by
  apply sub_eq_zero.mp
  apply h.tgt.signature.nondegenerate
  intro z
  have hz := h.pair_identity z v v
  rw [h.pair_symmetric z v,h.metric_at v v] at hz
  have he : 2 * fderiv ℝ Ω x z / Ω x * (Ω x ^ 2 * A.g x v v) =
      2 * (Ω x * A.g x v v) * D.g x G z := by rw [hG]; field_simp [h.positive.ne']
  rw [he] at hz
  have hp : pair A D x v v z = 2 * fderiv ℝ Ω x v / Ω x * D.g x v z -
      Ω x * A.g x v v * D.g x G z := by linarith only [hz,h.pair_identity v v z]
  rw [map_sub, map_sub (D.g x) (_ • v),map_smul,map_smul]
  exact sub_eq_zero.mpr hp

theorem full_hessian (T : R4 → ℝ) {G : R4} (hG : ∀ z, D.g x G z = fderiv ℝ Ω x z)
    (v : R4) :
    hessian A T x v - 2 * fderiv ℝ Ω x v * fderiv ℝ T x v / Ω x =
      hessian D T x v - Ω x * A.g x v v * fderiv ℝ T x G := by
  have he := congrArg (fderiv ℝ T x) (h.full_connection hG v)
  rw [map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  unfold hessian
  rw [show 2 * fderiv ℝ Ω x v * fderiv ℝ T x v / Ω x =
    (2 * fderiv ℝ Ω x v / Ω x) * fderiv ℝ T x v by ring]
  linarith only [he]

end ConformalJet

/-- Coordinate formula for the second derivative of a scalar along an
arbitrary twice differentiable curve with acceleration A = v' + Γ(v,v). -/
theorem temporal_acceleration {z v : ℝ → R4} {T : R4 → ℝ} {t : ℝ} {a : R4}
    (D : CoordinateData) (ht : ContDiffAt ℝ 2 T (z t))
    (hz : ∀ᶠ u in 𝓝 t, HasDerivAt z (v u) u) (hv : HasDerivAt v a t) :
    HasDerivAt (T ∘ z) (fderiv ℝ T (z t) (v t)) t ∧
    HasDerivAt (deriv (T ∘ z)) (hessian D T (z t) (v t) +
      fderiv ℝ T (z t) (a + D.Γ (z t) (v t) (v t))) t := by
  have hd := hz.self_of_nhds
  have hgrad := (ht.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hD := (hgrad.hasFDerivAt.comp_hasDerivAt t hd).clm_apply hv
  have hcompat : deriv (T ∘ z) =ᶠ[𝓝 t] fun u => fderiv ℝ T (z u) (v u) := by
    filter_upwards [hz, hd.continuousAt.tendsto.eventually
      (ht.eventually (by norm_num))] with u hu hu'
    exact ((hu'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt u hu).deriv
  refine ⟨(ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hd, ?_⟩
  rw [hessian,map_add,← add_assoc,sub_add_eq_add_sub,sub_add_cancel]
  exact hD.congr_of_eventuallyEq hcompat

end Vacuum.Global
