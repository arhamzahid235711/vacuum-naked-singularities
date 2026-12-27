module

public import Vacuum.Analysis.TimeSlot

/-!
# Uniform conormal estimates on the late strip

All constants are chosen from the axial profile, the regularity order,
the damping gap and the uniform bounds on the other fields. In particular
no lower jet estimate is assumed as an input to the final induction.
-/

@[expose] public section
noncomputable section
open Set Real

namespace Vacuum.Axial
open Variation Angular Commutator

abbrev Chart := ℝ × Cylinder

structure Constants (n : ℕ) (K L Λ δ κ T C ν : ℝ) : Prop where
  length : 0 < T
  majorant : C = 2 * (3 * prefactor L Λ * exp (4*δ*T))
  time_pos : 0 < ν
  time_error : response K T * ν ≤ 1
  contraction : ∀ j : ℕ, j ≤ n → exp (-κ*T) * C^j ≤ 1/4

variable {n j : ℕ} {K L Λ z δ κ T C ν : ℝ}

theorem choose_constants (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (hk : 0 < K) (hgap : (n:ℝ)*(4*δ) < κ) :
    ∃ T C ν : ℝ, Constants n K L Λ δ κ T C ν := by
  have he : 1 ≤ 3 * prefactor L Λ := by linarith [prefactor_ge hL hΛ]
  obtain ⟨T,hT,hc⟩ := choose_length he (by positivity) hgap
  have hr := response_nonneg hk hT.le
  refine ⟨T,2 * (3 * prefactor L Λ * exp (4*δ*T)),1/(1+response K T),
    hT,rfl,by positivity,?_,fun j hj => ?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  · rw [← mul_assoc 2]
    exact (hc j hj).le

variable {Y U : ℝ → Space} {A : ℝ → Cylinder →L[ℝ] Cylinder}
    {D : ℝ → Chart →L[ℝ] Chart} {P : ℝ → Jet} {a b H M : ℝ}

structure Late (Y U : ℝ → Space) (A : ℝ → Cylinder →L[ℝ] Cylinder)
    (D : ℝ → Chart →L[ℝ] Chart) (P : ℝ → Jet) (a b K L Λ z δ ν : ℝ) : Prop where
  drift : Band Y U A P a b (tolerance L Λ δ)
  lifted : Lift D A a b K ν
  jets : ∀ t ∈ Icc a b, Admissible (P t) δ L Λ z (height (Y t))

theorem Constants.large (hc : Constants n K L Λ δ κ T C ν)
    (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) : 1 ≤ C := by
  rw [hc.majorant]
  have ht := hc.length
  exact one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le (by linarith [prefactor_ge hL hΛ])
      (one_le_exp_iff.mpr (by positivity)))

theorem Late.propagator (h : Late Y U A D P a b K L Λ z δ ν)
    (hc : Constants n K L Λ δ κ T C ν) (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (hz : |z| ≤ 1)
    (hδ : 0 < δ) (hk : 0 < K) {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y)
    (hy : y ≤ b) (ht : y-x ≤ T) : Propagator D x y C C := by
  have hs : Icc x y ⊆ Icc a b := Icc_subset_Icc hx hy
  rw [hc.majorant]
  apply (h.lifted.restrict hs).propagator hxy hk hc.time_pos.le ht hc.time_error
  · have ht' := hc.length
    exact one_le_mul_of_one_le_of_one_le (by linarith [prefactor_ge hL hΛ])
      (one_le_exp_iff.mpr (by positivity))
  exact (h.drift.restrict hs).propagator hxy ht hL hΛ hz hδ
    (fun t hm => h.jets t (hs hm)) le_rfl

/-- Data for the weighted transport PDE in a chart. The only bound on
the unknown is at the starting face. All jets are evaluated at the path,
which lies in an open smooth region of the punctured half. -/
structure Inputs (n : ℕ) (Z : ℝ → Chart) (X : Chart → Chart) (c G f : Chart → ℂ)
    (a b κ H : ℝ) : Prop where
  positive : 0 ≤ H
  path : ∀ t ∈ Icc a b, HasDerivAt Z (X (Z t)) t
  row : ∀ t ∈ Icc a b, Row n X c G f (Z t)
  damp : ∀ t ∈ Icc a b, (c (Z t)).re ≤ -κ
  velocity : ∀ t ∈ Icc a b, Bounds n X (Z t) H
  coefficient : ∀ t ∈ Icc a b, Bounds n c (Z t) H
  forcing : ∀ t ∈ Icc a b, Bounds n G (Z t) H
  initial : Bounds n f (Z a) H

variable {Z : ℝ → Chart} {X : Chart → Chart} {c G f : Chart → ℂ}

theorem Inputs.lower_order (h : Inputs n Z X c G f a b κ H) (hj : j ≤ n)
    (t : ℝ) (ht : t ∈ Icc a b) : Row j X c G f (Z t) := by
  have r := h.row t ht
  have h₁ : (j : WithTop ℕ∞) ≤ n := by exact_mod_cast hj
  have h₂ : ((j+1 : ℕ) : WithTop ℕ∞) ≤ ↑(n+1 : ℕ) :=
    by exact_mod_cast Nat.succ_le_succ hj
  exact ⟨r.velocity.of_le h₁,r.coefficient.of_le h₁,r.source.of_le h₁,
    r.field.of_le h₂,r.equation⟩

def majorant (C κ H : ℝ) : ℕ → ℝ
  | 0 => H + 2*H/κ
  | j+1 =>
    let B := majorant C κ H j
    max B (C^(j+1)*H + 2*(sourceBound (j+1) H B * C^(j+1)/κ))

theorem nonnegative (hH : 0 ≤ H) (hκ : 0 < κ) (C : ℝ) (j : ℕ) :
    0 ≤ majorant C κ H j := by
  induction j with
  | zero => rw [majorant]; positivity
  | succ j ih => rw [majorant]; exact le_max_of_le_left ih

theorem Inputs.step (h : Inputs n Z X c G f a b κ H)
    (late : Late Y U A (fun t => fderiv ℝ X (Z t)) P a b K L Λ z δ ν)
    (hc : Constants n K L Λ δ κ T C ν) (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (hz : |z| ≤ 1)
    (hδ : 0 < δ) (hk : 0 < K) (hκ : 0 < κ)
    (hj : j ≤ n) (hM : 0 ≤ M)
    (lower : ∀ t ∈ Icc a b, ∀ i < j, ‖iteratedFDeriv ℝ i f (Z t)‖ ≤ M)
    {s : ℝ} (hs : s ∈ Icc a b) :
    ‖iteratedFDeriv ℝ j f (Z s)‖ ≤
      C^j*H + 2*(sourceBound j H M * C^j/κ) := by
  let Q := iteratedFDeriv ℝ j f ∘ Z
  have hC : 0 ≤ C := le_trans zero_le_one (hc.large hL hΛ hδ)
  have eq : Equation Q (fun t => fderiv ℝ X (Z t)) a b κ (sourceBound j H M) :=
    jet_equation h.positive hM h.path (h.lower_order hj) h.damp
      (fun t ht i hi => h.velocity t ht i (hi.trans hj))
      (fun t ht i hi => h.coefficient t ht i (hi.trans hj))
      (fun t ht => h.forcing t ht _ hj) lower
  have eq' : Equation Q (fun t => fderiv ℝ X (Z t)) a s κ (sourceBound j H M) :=
    fun t ht => eq t ⟨ht.1, ht.2.trans hs.2⟩
  have estimate := iterate hs.1 hκ (sourceBound_nonneg _ h.positive hM) hC hC hc.length
    (hc.contraction j hj) eq' (fun x y hx hxy hy ht => by
      rw [ite_self]
      exact late.propagator hc hL hΛ hz hδ hk hx hxy (hy.trans hs.2) ht)
  exact estimate.trans (add_le_add (mul_le_mul_of_nonneg_left (h.initial _ hj)
    (pow_nonneg hC _)) le_rfl)

/-- Simultaneous mixed derivative estimate up to order n, on an interval
of arbitrary length, for the actual scalar equation in coordinates. -/
theorem Inputs.uniform (h : Inputs n Z X c G f a b κ H)
    (late : Late Y U A (fun t => fderiv ℝ X (Z t)) P a b K L Λ z δ ν)
    (hc : Constants n K L Λ δ κ T C ν) (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (hz : |z| ≤ 1)
    (hδ : 0 < δ) (hk : 0 < K) (hgap : (n:ℝ)*(4*δ) < κ) :
    ∀ s ∈ Icc a b, Bounds n f (Z s) (majorant C κ H n) := by
  have hκ : 0 < κ := lt_of_le_of_lt (by positivity) hgap
  have all (j : ℕ) (hj : j ≤ n) :
      ∀ s ∈ Icc a b, Bounds j f (Z s) (majorant C κ H j) := by
    induction j with
    | zero =>
      intro s hs i hi
      have e := Nat.eq_zero_of_le_zero hi
      subst i
      have h₀ := h.step late hc hL hΛ hz hδ hk hκ hj (le_refl (0:ℝ))
        (fun _ _ i hi' => (Nat.not_lt_zero i hi').elim) hs
      simpa [majorant,sourceBound,mul_div_assoc] using h₀
    | succ j ih =>
      have last := ih (Nat.le_of_succ_le hj)
      intro s hs i hi
      rw [majorant]
      rcases hi.eq_or_lt with rfl|hlt
      · exact le_max_of_le_right (h.step late hc hL hΛ hz hδ hk hκ hj
          (nonnegative h.positive hκ C j) (fun t ht r hr => last t ht r
            (Nat.le_of_lt_succ hr)) hs)
      exact le_max_of_le_left (last s hs i (Nat.le_of_lt_succ hlt))
  exact all n le_rfl

end Vacuum.Axial
