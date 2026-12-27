module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Variation on a generator at a rough cut

The derivative can be singular at the crossing. The comparison uses a
norming functional of the endpoint difference. In particular it never
takes a derivative at the crossing or assumes a bounded derivative there.
-/

@[expose] public section
noncomputable section

open Set

namespace Vacuum.Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b c A σ : ℝ} {F : ℝ → E}

/-- Barrier with potentially infinite one-sided slopes at the endpoints. -/
theorem variation (hab : a ≤ b) (hf : ContinuousOn F (Icc a b))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ F t ∧
      DifferentiableAt ℝ g t ∧ ‖deriv F t‖ ≤ deriv g t) :
    ‖F b - F a‖ ≤ g b - g a := by
  have aux (l : E →L[ℝ] ℝ) (hl : ‖l‖ ≤ 1) : l (F b - F a) ≤ g b - g a := by
    have step (t : ℝ) (ht : t ∈ interior (Icc a b)) :
        HasDerivAt (fun u => g u - l (F u)) (deriv g t - l (deriv F t)) t ∧
        0 ≤ deriv g t - l (deriv F t) := by
      rw [interior_Icc] at ht
      obtain ⟨hF, hG, h⟩ := hd t ht
      refine ⟨hG.hasDerivAt.fun_sub (l.hasFDerivAt.comp_hasDerivAt t hF.hasDerivAt), ?_⟩
      exact sub_nonneg.mpr ((le_abs_self _).trans ((l.le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hl).trans h)))
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (hg.sub (l.continuous.comp_continuousOn hf))
      (fun t ht => (step t ht).1.differentiableAt.differentiableWithinAt)
      (fun t ht => (step t ht).1.deriv.symm ▸ (step t ht).2)
    have h := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    change g a - l (F a) ≤ g b - l (F b) at h
    rw [map_sub]
    linarith
  by_cases h : ‖F b - F a‖ = 0
  · simpa [h] using aux 0 (by simp)
  obtain ⟨l,hl,he⟩ := exists_dual_vector ℝ (F b - F a) h
  simpa [he] using aux l hl.le


/-- A single side, including a trace taken exactly at either endpoint. -/
theorem side (hab : a ≤ b) (hA : 0 ≤ A) (hs : 0 < σ) (hs' : σ ≤ 1)
    (hf : ContinuousOn F (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ≠ c →
      DifferentiableAt ℝ F t ∧ ‖deriv F t‖ ≤ A * |t - c| ^ (σ - 1))
    (hc : c ≤ a ∨ b ≤ c) :
    ‖F b - F a‖ ≤ A / σ * (b - a) ^ σ := by
  rcases hc with hc | hc
  · let g := fun u : ℝ => A / σ * (u - a) ^ σ
    have hg : ContinuousOn g (Icc a b) := by unfold g; fun_prop (disch := grind)
    have he : A / σ * (b - a) ^ σ = g b - g a := by simp [g, Real.zero_rpow hs.ne']
    rw [he]
    apply variation hab hf hg
    intro t ht
    have h := sub_pos.mpr ht.1
    have h' : c < t := hc.trans_lt ht.1
    obtain ⟨hf', hb⟩ := hd t ht h'.ne'
    have hg' : HasDerivAt g (A * (t - a) ^ (σ - 1)) t := by
      convert ((((hasDerivAt_id' t).sub_const a).rpow_const (.inl h.ne')).const_mul
        (A / σ)) using 1
      field_simp
    refine ⟨hf',hg'.differentiableAt,hb.trans ?_⟩
    rw [hg'.deriv, abs_of_pos (sub_pos.mpr h')]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos h (by linarith) (by linarith)) hA
  · let g := fun u : ℝ => -(A / σ) * (b - u) ^ σ
    have hg : ContinuousOn g (Icc a b) := by unfold g; fun_prop (disch := grind)
    have he : A / σ * (b - a) ^ σ = g b - g a := by simp [g, Real.zero_rpow hs.ne']
    rw [he]
    apply variation hab hf hg
    intro t ht
    have h := sub_pos.mpr ht.2
    have h' : t < c := ht.2.trans_le hc
    obtain ⟨hf', hb⟩ := hd t ht h'.ne
    have hg' : HasDerivAt g (A * (b - t) ^ (σ - 1)) t := by
      convert ((((hasDerivAt_id' t).const_sub b).rpow_const (.inl h.ne')).const_mul
        (-(A / σ))) using 1
      field_simp
    refine ⟨hf',hg'.differentiableAt,hb.trans ?_⟩
    rw [hg'.deriv, abs_of_neg (sub_neg.mpr h')]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos h (by linarith) (by linarith)) hA

/-- Variation across the graph from the off-graph bound and continuity. -/
theorem vertical (hab : a ≤ b) (hA : 0 ≤ A) (hs : 0 < σ) (hs' : σ ≤ 1)
    (hf : ContinuousOn F (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ≠ c →
      DifferentiableAt ℝ F t ∧ ‖deriv F t‖ ≤ A * |t - c| ^ (σ - 1)) :
    ‖F b - F a‖ ≤ 2 * (A / σ) * (b - a) ^ σ := by
  rw [mul_assoc,two_mul]
  by_cases h : c ≤ a ∨ b ≤ c
  · exact (side hab hA hs hs' hf hd h).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr hab) _)))
  push Not at h
  obtain ⟨ha,hb⟩ := h
  have ha' := side ha.le hA hs hs' (hf.mono (Icc_subset_Icc_right hb.le))
    (fun t ht => hd t (Ioo_subset_Ioo le_rfl hb.le ht)) (.inr le_rfl)
  have hb' := side hb.le hA hs hs' (hf.mono (Icc_subset_Icc_left ha.le))
    (fun t ht => hd t (Ioo_subset_Ioo ha.le le_rfl ht)) (.inl le_rfl)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (F c) _).trans
  exact add_le_add (hb'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by linarith) (by linarith) hs.le) (by positivity)))
    (ha'.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) (by linarith) hs.le) (by positivity)))

end Vacuum.Band
