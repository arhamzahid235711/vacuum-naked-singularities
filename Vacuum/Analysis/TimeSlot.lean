module

public import Vacuum.Analysis.SlotFlow
public import Vacuum.Analysis.Commute

/-!
# Commuting time as well as space

For the autonomous extension (1,U) the time variation is constant.
The time derivative of U is an additive error in the space variation.
It suffices to make it small on one fixed block, regardless of the
total lifetime.
-/

@[expose] public section
noncomputable section
open Real Set

namespace Vacuum.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Lift (D : ℝ → (ℝ × E) →L[ℝ] (ℝ × E)) (A : ℝ → E →L[ℝ] E)
    (a b K ν : ℝ) : Prop where
  continuous : ContinuousOn D (Icc a b)
  bounded : ∀ t ∈ Icc a b, ‖A t‖ ≤ K
  fixed : ∀ t ∈ Icc a b, ∀ p, (D t p).1 = 0
  drift : ∀ t ∈ Icc a b, ∀ p, ‖(D t p).2 - A t p.2‖ ≤ ν * |p.1|

variable {D : ℝ → (ℝ × E) →L[ℝ] (ℝ × E)} {A : ℝ → E →L[ℝ] E}
    {a b K ν T : ℝ}

theorem Lift.restrict {c d : ℝ} (h : Lift D A a b K ν) (hs : Icc c d ⊆ Icc a b) :
    Lift D A c d K ν :=
  ⟨h.continuous.mono hs,fun t ht => h.bounded t (hs ht),
    fun t ht => h.fixed t (hs ht),fun t ht => h.drift t (hs ht)⟩

theorem Lift.clock {W : ℝ → ℝ × E} (h : Lift D A a b K ν)
    (hw : ∀ t ∈ Icc a b, HasDerivAt W (D t (W t)) t)
    {t : ℝ} (ht : t ∈ Icc a b) : (W t).1 = (W b).1 := by
  have he := backward (X := fun s => (W s).1 - (W b).1) zero_lt_one
    (le_rfl : (0:ℝ) ≤ 0) ht le_rfl (fun s hs => by
      have hd : HasDerivAt (fun x => (W x).1) (D s (W s)).1 s :=
        (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt s (hw s hs)
      rw [h.fixed s hs] at hd
      exact ⟨_, hd.sub_const _, by simp⟩)
  simpa [sub_eq_zero] using he

theorem Lift.compare {W : ℝ → ℝ × E} {X : ℝ → E} (h : Lift D A a b K ν)
    (hk : 0 < K) (hn : 0 ≤ ν) (hl : b-a ≤ T) (hsmall : response K T * ν ≤ 1)
    (hw : ∀ t ∈ Icc a b, HasDerivAt W (D t (W t)) t)
    (hx : ∀ t ∈ Icc a b, HasDerivAt X (A t (X t)) t) (he : X b = (W b).2)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖(W t).2 - X t‖ ≤ ‖W b‖ := by
  have h' := backward (X := fun s => (W s).2 - X s) hk
    (show 0 ≤ ν * ‖W b‖ by positivity) ht (by linarith [ht.1] : b-t ≤ T)
  simp only [he,sub_self,norm_zero,mul_zero,zero_add] at h'
  apply le_trans _ ((mul_le_mul_of_nonneg_right hsmall (norm_nonneg (W b))).trans_eq
    (one_mul _))
  rw [mul_assoc]
  apply h'
  intro s hs
  have hd : HasDerivAt (fun x => (W x).2) (D s (W s)).2 s :=
    (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt s (hw s hs)
  refine ⟨_, hd.fun_sub (hx s hs),?_⟩
  have ht' := h.drift s hs (W s)
  rw [h.clock hw hs] at ht'
  rw [show (D s (W s)).2 - A s (X s) = A s ((W s).2 - X s) +
    ((D s (W s)).2 - A s (W s).2) by rw [map_sub]; abel]
  exact (norm_add_le ..).trans (add_le_add ((A s).le_of_opNorm_le (h.bounded s hs) _)
    (ht'.trans (mul_le_mul_of_nonneg_left (norm_fst_le (W b)) hn)))

theorem Lift.propagator [CompleteSpace E] {C : ℝ}
    (h : Lift D A a b K ν) (hab : a ≤ b)
    (hk : 0 < K) (hn : 0 ≤ ν) (hl : b-a ≤ T) (hsmall : response K T * ν ≤ 1)
    (hc : 1 ≤ C) (hv : Angular.Propagator A a b C C) :
    Angular.Propagator D a b (2*C) (2*C) := by
  intro z
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image h.continuous.norm
  have hb : ∀ t ∈ Icc a b, ‖D t‖ ≤ max M 1 :=
    fun t ht => (hM (mem_image_of_mem _ ht)).trans (le_max_left ..)
  obtain ⟨W,hw,hW⟩ := variational hab h.continuous (lt_max_of_lt_right zero_lt_one) hb z
  obtain ⟨X,hx,_,hX⟩ := hv z.2
  have aux (t : ℝ) (ht : t ∈ Icc a b) : ‖W t‖ ≤ 2*C * ‖z‖ := by
    have h₁ := h.compare hk hn hl hsmall hW (fun s hs => (hX s hs).1)
      (hx.trans (congrArg Prod.snd hw.symm)) ht
    rw [hw] at h₁
    have h₂ := mul_le_mul_of_nonneg_right hc (norm_nonneg z)
    rw [Prod.norm_def,h.clock hW ht,hw]
    apply max_le
    · linarith [norm_fst_le z,norm_nonneg z]
    · have h₃ := (hX t ht).2.trans
        (mul_le_mul_of_nonneg_left (norm_snd_le z) (by linarith))
      linarith [norm_le_norm_sub_add (W t).2 (X t)]
  exact ⟨W,hw, aux a (left_mem_Icc.mpr hab),fun t ht => ⟨hW t ht,aux t ht⟩⟩

end Vacuum.Variation
