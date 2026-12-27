module

public import Vacuum.Cap.PhysicalSheets

/-! Absorbed physical comparison costs and the full weak metric
estimate in a normalized dyadic slab. Both measurements are made
before the positive truncation is taken to zero. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Spherical Calc Round Filter Set MeasureTheory

variable {P Q : Face} {n : ℕ} {x : Vec} {ε a b : ℝ}

namespace Face

def allTerms (P : Face) (ε : ℝ) (x : Vec) :=
  P.activated ε x + P.gradients x + P.penalty x

theorem terms_nonneg (P : Face) (ε : ℝ) (x : Vec) : 0 ≤ P.allTerms ε x :=
  add_nonneg (add_nonneg (P.activated_nonneg ε x) (P.gradients_nonneg x)) (P.penalty_nonneg x)

theorem Whole.terms_cont (h : P.Whole n ε) (hx : x ∈ working) (hu : x 0 ≠ 0) :
    ContinuousAt (P.allTerms ε) x := by
  have ht := h.sample x hx hu
  exact (ht.activated_cont.add ht.gradients_cont).add ht.penalty_cont

end Face

namespace Sheet

variable {S : Sheet}

theorem Rows.terms (h : S.Rows P n ε) : S.finite (P.allTerms ε) :=
  (h.activated.plus h.gradients).plus h.penalty

theorem Rows.terms_eq (h : S.Rows P n ε) :
    S.total (P.allTerms ε) =
      S.total (P.activated ε) + S.total P.gradients + S.total P.penalty := by
  rw [← h.activated.add h.gradients,← (h.activated.plus h.gradients).add h.penalty]
  rfl

theorem Double.terms_eq (h : S.Double P Q n ε) :
    S.pair (P.allTerms ε) (Q.allTerms ε) =
      S.pair (P.activated ε) (Q.activated ε) + S.pair P.gradients Q.gradients +
        S.pair P.penalty Q.penalty := by
  unfold pair
  rw [h.north.terms_eq,h.south.terms_eq]
  ring

end Sheet

structure Recovered (P Q : Face) (ε K : ℝ) : Prop where
  northCharge : IntegrableOn (P.charge ε) working
  southCharge : IntegrableOn (Q.charge ε) working
  charge : pairIntegral 0 (1/5) (P.charge ε) (Q.charge ε) ≤
    K * ε^2 * pairIntegral 0 (1/5) P.curvature Q.curvature
  northTerms : IntegrableOn (P.allTerms ε) working
  southTerms : IntegrableOn (Q.allTerms ε) working
  terms : pairIntegral 0 (1/5) (P.allTerms ε) (Q.allTerms ε) ≤
    K * pairIntegral 0 (1/5) P.curvature Q.curvature

theorem physical_recovery :
    ∃ K : ℝ, 0 < K ∧ ∀ P Q n ε, Physical P Q n ε → K*ε^2 ≤ 1 → Recovered P Q ε K := by
  obtain ⟨K,hK,hk⟩ := Sheet.signed_recovery
  refine ⟨K,hK,?_⟩
  intro P Q n ε h hs
  have hn := h.north
  have hh := h.south
  have hc := pair_bound (show 0 ≤ K*ε^2 by positivity)
    (fun _ => hn.charge_cont) (fun _ => hh.charge_cont)
    (P.charge_nonneg ε) (Q.charge_nonneg ε)
    hn.curvature hh.curvature P.curvature_nonneg Q.curvature_nonneg
  have ht := pair_bound hK.le
    (fun _ => hn.terms_cont) (fun _ => hh.terms_cont)
    (P.terms_nonneg ε) (Q.terms_nonneg ε)
    hn.curvature hh.curvature P.curvature_nonneg Q.curvature_nonneg
  suffices he : (IntegrableOn (P.charge ε) working ∧ IntegrableOn (Q.charge ε) working ∧
      pairIntegral 0 (1/5) (P.charge ε) (Q.charge ε) ≤
        K * ε^2 * pairIntegral 0 (1/5) P.curvature Q.curvature) ∧
      (IntegrableOn (P.allTerms ε) working ∧ IntegrableOn (Q.allTerms ε) working ∧
      pairIntegral 0 (1/5) (P.allTerms ε) (Q.allTerms ε) ≤
        K * pairIntegral 0 (1/5) P.curvature Q.curvature) from
    ⟨he.1.1,he.1.2.1,he.1.2.2,he.2.1,he.2.2.1,he.2.2.2⟩
  constructor
  · apply hc
    filter_upwards [h.double,hn.extreme,hh.extreme] with v hd ha hb
    intro hv S
    exact ⟨(hd hv).north.charge (ha hv),(hd hv).south.charge (hb hv),
      (hk S P Q n ε (hd hv) hs (ha hv) (hb hv)).1⟩
  apply ht
  filter_upwards [h.double,hn.extreme,hh.extreme] with v hd ha hb
  intro hv S
  exact ⟨(hd hv).north.terms,(hd hv).south.terms,(hd hv).terms_eq.trans_le
    (hk S P Q n ε (hd hv) hs (ha hv) (hb hv)).2⟩

theorem working_subset (ha : 0 ≤ a) (hb : b ≤ 1/5) :
    RatioBand.strip a b ⊆ working := by
  intro x hx
  obtain ⟨hv,hs,hz⟩ := RatioBand.strip_iff.mp hx
  exact RatioBand.strip_iff.mpr ⟨hv,⟨ha.trans hs.1,hs.2.trans hb⟩,hz⟩

theorem subintegral {f : Vec → ℝ} (ha : 0 ≤ a) (hb : b ≤ 1/5)
    (hi : IntegrableOn f working) (hn : ∀ x, 0 ≤ f x) :
    boxIntegral a b f ≤ boxIntegral 0 (1/5) f :=
  integral_mono_measure (Measure.restrict_mono (working_subset ha hb) le_rfl)
    (Eventually.of_forall hn) hi

theorem Recovered.substrip {K : ℝ} (h : Recovered P Q ε K)
    (ha : 0 ≤ a) (hb : b ≤ 1/5) :
    pairIntegral a b (P.charge ε) (Q.charge ε) ≤
      K * ε^2 * pairIntegral 0 (1/5) P.curvature Q.curvature :=
  (add_le_add (subintegral ha hb h.northCharge (P.charge_nonneg ε))
    (subintegral ha hb h.southCharge (Q.charge_nonneg ε))).trans h.charge

theorem signed_window {K : ℝ} (h : Recovered P Q ε K)
    (w : Windows P Q a b) (hb : b ≤ 1/5)
    (hp : P.Control a b n ε) (hq : Q.Control a b n ε) (C : Cutoff) (A : Multiplier) :
    timeChange P C A a b + timeChange Q C A a b +
      constant C * pairIntegral a b (P.weightedMass A) (Q.weightedMass A) ≤
      512*coefficient * (K * ε^2 * pairIntegral 0 (1/5) P.curvature Q.curvature) +
        remainder P C A a b + remainder Q C A a b := by
  apply (windows_integral w hp hq C A).trans
  exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left
    (h.substrip w.positive.le hb) (mul_nonneg (by norm_num) coefficient_nonneg)) _) _

end Vacuum.Cap.Comparison
