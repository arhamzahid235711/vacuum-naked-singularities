module

public import Vacuum.Geometry.ShiftInitial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Exact scale costs for the displacement and the slope of the
moving origin. The only term left in the additional derivative of f
is the actual highest slope integral on that same front. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch.Evolved

open Calc Set Round Shell

variable {n N : ℕ} {c B η : ℝ} {H J : ℕ → Side}

def slopeCharge (n : ℕ) (h : Side) := cutMass 0 (sumSq n (Round.slope h.z))

theorem slope_pos (n : ℕ) (h : Side) : 0 ≤ slopeCharge n h :=
  MeasureTheory.setIntegral_nonneg labels_compact.measurableSet (fun _ _ => sumSq_nonneg ..)

theorem fourth (g : Evolved n N c B η H J) : B^4 ≤ cost n N c η B H J :=
  (le_add_of_nonneg_left (sq_nonneg _)).trans (g.base_cost charge)

theorem low_slope (hn : 8 ≤ n+1) (C : Cutoff) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ {N c B η H J}, Evolved (n+1) N c B η H J →
      Positioned N H → B ≤ δ → η ≤ δ → ∀ i ≤ N,
      slopeCharge n (H i) ≤ K*cost (n+1) N c η B H J := by
  obtain ⟨δ,A,hδ,hA,ha⟩ := satisfied hn C
  obtain ⟨ρ,D,hρ,hD,hd⟩ := shifted hn C
  obtain ⟨τ,L,hτ,hL,hl⟩ := slope_low n
  refine ⟨min (min δ ρ) (min 1 τ),L*(A+5+2*(bundle n).card*D),
    lt_min (lt_min hδ hρ) (lt_min one_pos hτ),by positivity,?_⟩
  intro N c B η H J g hj hb he i hi
  obtain ⟨⟨hb₁,hb₂⟩,hb₃,hb₄⟩ := (by simpa only [le_min_iff] using hb)
  have ht := (ha g hb₁ (he.trans ((min_le_left ..).trans (min_le_left ..))) charge).2 i hi
  have hs := hd g hj hb₂ (he.trans ((min_le_left ..).trans (min_le_right ..))) i hi
  have hm := g.step i hi
  have hb' : B^2 ≤ τ := by nlinarith [hm.pos]
  apply (hl hm.band hm.left.moving.toStepBudget ht.clock hs hb').trans
  rw [mul_assoc L,add_mul,add_mul,mul_assoc _ D]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left g.fourth (by norm_num))) le_rfl) hL

theorem high_origin (hn : 8 ≤ n) (C : Cutoff) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ {N c B η H J}, Evolved n N c B η H J →
      Positioned N H → B ≤ δ → η ≤ δ → ∀ i ≤ N,
      let U := K*(cost n N c η B H J + slopeCharge n (H i))
      Attains (RatioBand.strip (-c) (1/5)) (sumSq (n+1) (liftReal (H i).f)) U ∧
      Attains (RatioBand.strip (-c) (1/5)) (tiltSize n (H i).f (H i).z) U := by
  obtain ⟨δ,A,hδ,hA,ha⟩ := satisfied hn C
  obtain ⟨ρ,D,hρ,hD,hd⟩ := shifted hn C
  obtain ⟨τ,L,hτ,hL,hl⟩ := origin_reserve n
  let T := L*(A+5+1)
  let K := (bundle (n+1)).card*(D+A+T) + (D+(T+T)+1)
  have hT : 0 ≤ T := by unfold T; positivity
  refine ⟨min (min δ ρ) (min 1 τ),K,lt_min (lt_min hδ hρ) (lt_min one_pos hτ),
    by unfold K; positivity,?_⟩
  intro N c B η H J g hj hb he i hi
  obtain ⟨⟨hb₁,hb₂⟩,hb₃,hb₄⟩ := (by simpa only [le_min_iff] using hb)
  have ht := (ha g hb₁ (he.trans ((min_le_left ..).trans (min_le_left ..))) charge).2 i hi
  have hs := hd g hj hb₂ (he.trans ((min_le_left ..).trans (min_le_right ..))) i hi
  have hm := g.step i hi
  have hb' : B^2 ≤ τ := by nlinarith [hm.pos]
  let X := cost n N c η B H J
  let P := slopeCharge n (H i)
  have hP : 0 ≤ P := slope_pos ..
  have hX : 0 ≤ X := (show 0 ≤ B^4 by positivity).trans g.fourth
  have hv := show X ≤ X+P from le_add_of_nonneg_right hP
  have hw := show P ≤ X+P from le_add_of_nonneg_left hX
  have hh : L*(A*X+5*B^4+P) ≤ T*(X+P) := by
    unfold T
    rw [mul_assoc,add_mul,add_mul,one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hv hA)
      (mul_le_mul_of_nonneg_left (g.fourth.trans hv) (by norm_num))) hw) hL
  obtain ⟨hf,hz⟩ := hl hm.band hm.left.moving.toStepBudget ht.clock hs (le_refl P) hb'
  have hm' := mul_le_mul_of_nonneg_left hv hD
  constructor
  · apply hf.mono
    apply le_trans _ (mul_le_mul_of_nonneg_right (show (bundle (n+1)).card*(D+A+T) ≤ K from
      le_add_of_nonneg_right (by positivity)) (add_nonneg hX hP))
    rw [mul_assoc,add_mul,add_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hm' (mul_le_mul_of_nonneg_left hv hA)) hh) (by positivity)
  apply hz.mono
  apply le_trans _ (mul_le_mul_of_nonneg_right (show D+(T+T)+1 ≤ K from
    le_add_of_nonneg_left (by positivity)) (add_nonneg hX hP))
  rw [add_mul,add_mul,add_mul,one_mul]
  exact add_le_add (add_le_add hm' (add_le_add hh hh)) hw

end Vacuum.Geometry.Spin.Spherical.Launch.Evolved
