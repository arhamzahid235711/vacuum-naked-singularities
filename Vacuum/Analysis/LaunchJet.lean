module

public import Vacuum.Analysis.UniformJet

/-!
# Jets on the initial segment

The starting face may be the edge of the narrow strip. We never
differentiate a hitting time. The undamped part has bounded duration.
-/

@[expose] public section
noncomputable section

open Set Real

namespace Vacuum.Angular
open Damping

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}
    {P : ℝ → Tensor j E} {a b H M D T : ℝ} {A : ℝ → E →L[ℝ] E}

theorem launch (hab : a ≤ b) (ht : b-a ≤ T) (hH : 0 < H)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hp : Equation P A a b (-H) M)
    (hv : Propagator A a b D D) (hi : ‖P a‖ ≤ H) :
    ‖P b‖ ≤ (H + M/H) * exp (H*T) * D^j := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro z
  choose V hVb hVa hV using fun i => hv (z i)
  let N := ∏ i, ‖z i‖
  have hn : 0 ≤ N := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  let Y := fun t => P t (V · t)
  have rows : ∀ t ∈ Icc a b, ∃ c w : ℂ,
      HasDerivAt Y (c * Y t + w) t ∧ c.re ≤ H ∧ ‖w‖ ≤ M * D^j * N := by
    intro t ht
    obtain ⟨c,Q,F,hc,hF,hQ,eq⟩ := hp t ht
    rw [neg_neg] at hc
    refine ⟨c, F (V · t), slots hQ eq (fun i => (hV i t ht).1), hc, ?_⟩
    refine (test_bound (z := z) (fun i => (hV i t ht).2)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF (by positivity)) hn

  have tr : Transport Y a b H (M * D^j * N) := by
    refine ⟨?_, fun t ht => rows t (Ico_subset_Icc_self ht)⟩
    intro t ht
    obtain ⟨_,_,h,_,_⟩ := rows t ht
    exact h.continuousAt.continuousWithinAt
  have eb : Y b = P b z := congrArg (P b) (funext hVb)
  rw [← eb]
  apply ((tr.estimate hab).trans (gronwallBound_mono (norm_nonneg _) (by positivity)
    hH.le ht)).trans
  rw [gronwallBound_of_K_ne_0 hH.ne']
  have ha : ‖Y a‖ ≤ H * D^j * N :=
    (test_bound (fun i => hVa i)).trans (by gcongr)
  have h₁ := mul_le_mul_of_nonneg_right ha (exp_pos (H*T)).le
  have h₂ : 0 ≤ M * D^j * N / H := by positivity
  change _ ≤ _ * N
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [h₁,h₂]

end Vacuum.Angular

namespace Vacuum.Axial
open Commutator Angular Variation

variable {Z : ℝ → Chart} {X : Chart → Chart} {c G f : Chart → ℂ}
    {H M a b S : ℝ} {n j : ℕ}

def growth (j : ℕ) (S H M : ℝ) :=
  (H + sourceBound j H M / H) * exp (H*S) * exp (H*S)^j

def firstBound (S H : ℝ) : ℕ → ℝ
  | 0 => growth 0 S H 0
  | j+1 =>
    let B := firstBound S H j
    max B (growth (j+1) S H B)

theorem first_nonneg (S : ℝ) (hH : 0 < H) (j : ℕ) : 0 ≤ firstBound S H j := by
  induction j with
  | zero => rw [firstBound,growth,sourceBound]; positivity
  | succ j ih => rw [firstBound]; exact le_max_of_le_left ih

theorem Inputs.rough_step (h : Inputs n Z X c G f a b (-H) H)
    (hn : 1 ≤ n) (hH : 0 < H) (ht : b-a ≤ S)
    (hj : j ≤ n) (hM : 0 ≤ M)
    (lower : ∀ t ∈ Icc a b, ∀ i < j, ‖iteratedFDeriv ℝ i f (Z t)‖ ≤ M)
    {s : ℝ} (hs : s ∈ Icc a b) :
    ‖iteratedFDeriv ℝ j f (Z s)‖ ≤ growth j S H M := by
  let Q := iteratedFDeriv ℝ j f ∘ Z
  let A := fun t => fderiv ℝ X (Z t)
  have sub : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hs.2
  have eq : Equation Q A a b (-H) (sourceBound j H M) :=
    jet_equation h.positive hM h.path (h.lower_order hj) h.damp
      (fun t ht i hi => h.velocity t ht i (hi.trans hj))
      (fun t ht i hi => h.coefficient t ht i (hi.trans hj))
      (fun t ht => h.forcing t ht _ hj) lower
  have eq' : Equation Q A a s (-H) (sourceBound j H M) := fun t ht => eq t (sub ht)
  have hc : ContinuousOn A (Icc a s) := by
    intro t ht
    have hvel := (h.lower_order hn t (sub ht)).velocity
    have hD : ContDiffAt ℝ 0 (fderiv ℝ X) (Z t) := hvel.fderiv_right (by simp)
    exact (hD.continuousAt.comp (h.path t (sub ht)).continuousAt).continuousWithinAt
  have hb : ∀ t ∈ Icc a s, ‖A t‖ ≤ H := by
    intro t ht
    simpa only [A,norm_iteratedFDeriv_one] using h.velocity t (sub ht) _ hn
  have hh : s-a ≤ S := by linarith [hs.2]
  exact launch hs.1 hh hH (sourceBound_nonneg _ h.positive hM) (exp_pos _).le
    eq' (rough hs.1 hc hH hb hh) (h.initial j hj)

theorem Inputs.launch_uniform (h : Inputs n Z X c G f a b (-H) H)
    (hn : 1 ≤ n) (hH : 0 < H) (ht : b-a ≤ S) :
    ∀ s ∈ Icc a b, Bounds n f (Z s) (firstBound S H n) := by
  have all (j : ℕ) (hj : j ≤ n) :
      ∀ s ∈ Icc a b, Bounds j f (Z s) (firstBound S H j) := by
    induction j with
    | zero =>
      intro s hs i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact h.rough_step hn hH ht hj (le_refl (0:ℝ))
        (fun _ _ i hi' => (Nat.not_lt_zero i hi').elim) hs
    | succ j ih =>
      have last := ih (Nat.le_of_succ_le hj)
      intro s hs i hi
      rw [firstBound]
      rcases hi.eq_or_lt with rfl|hlt
      · exact le_max_of_le_right (h.rough_step hn hH ht hj
          (first_nonneg S hH j) (fun t h' r hr => last t h' r
            (Nat.le_of_lt_succ hr)) hs)
      exact le_max_of_le_left (last s hs i (Nat.le_of_lt_succ hlt))
  exact all n le_rfl

/-- Both parts use the very same row. There is no change of frame
and no infinite iteration at the joining radius. -/
theorem Inputs.stitch {t κ K L Λ z δ T C ν : ℝ}
    {Y U : ℝ → Space} {A : ℝ → Cylinder →L[ℝ] Cylinder} {P : ℝ → Jet}
    (h : Inputs n Z X c G f a b (-H) H)
    (hn : 1 ≤ n) (hH : 0 < H) (ha : a ≤ t) (ht : t-a ≤ S)
    (damp : ∀ r ∈ Icc t b, (c (Z r)).re ≤ -κ)
    (late : Late Y U A (fun r => fderiv ℝ X (Z r)) P t b K L Λ z δ ν)
    (hc : Constants n K L Λ δ κ T C ν) (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (hz : |z| ≤ 1)
    (hδ : 0 < δ) (hk : 0 < K) (hgap : (n:ℝ)*(4*δ) < κ) :
    ∀ s ∈ Icc a b, Bounds n f (Z s) (max (firstBound S H n)
      (majorant C κ (max H (firstBound S H n)) n)) := by
  let u := min t b
  have sub : Icc a u ⊆ Icc a b := Icc_subset_Icc le_rfl (min_le_right ..)
  have early : Inputs n Z X c G f a u (-H) H :=
    ⟨h.positive,fun r hr => h.path r (sub hr), fun r hr => h.row r (sub hr),
      fun r hr => h.damp r (sub hr), fun r hr => h.velocity r (sub hr),
      fun r hr => h.coefficient r (sub hr), fun r hr => h.forcing r (sub hr), h.initial⟩
  have bound := early.launch_uniform hn hH (S := S) (by unfold u; linarith [min_le_left t b])
  intro s hs i hi
  rcases le_total s t with hst|hts
  · exact le_max_of_le_left (bound s ⟨hs.1,le_min hst hs.2⟩ i hi)
  have sub' : Icc t b ⊆ Icc a b := Icc_subset_Icc ha le_rfl
  have second : Inputs n Z X c G f t b κ (max H (firstBound S H n)) :=
    ⟨le_max_of_le_left h.positive,fun r hr => h.path r (sub' hr),
      fun r hr => h.row r (sub' hr),damp,
      fun r hr j hj => le_max_of_le_left (h.velocity r (sub' hr) j hj),
      fun r hr j hj => le_max_of_le_left (h.coefficient r (sub' hr) j hj),
      fun r hr j hj => le_max_of_le_left (h.forcing r (sub' hr) j hj),
      fun j hj => le_max_of_le_right (bound t ⟨ha,le_min le_rfl (hts.trans hs.2)⟩ j hj)⟩
  exact le_max_of_le_right (second.uniform late hc hL hΛ hz hδ hk hgap s ⟨hts,hs.2⟩ i hi)

end Vacuum.Axial
