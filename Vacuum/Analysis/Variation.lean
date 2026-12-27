module

public import Vacuum.Analysis.Angular
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Backward variational equations on finite segments

There is no uniform-in-time flow theorem hidden in the argument. Local
existence on a slab of length 1/(2K) is independent of the initial vector.
We join slabs in the direction of decreasing t.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric Real

namespace Vacuum.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : ℝ → E →L[ℝ] E} {a b c t K T : ℝ}

def Integrates (A : ℝ → E →L[ℝ] E) (a b : ℝ) (X : ℝ → E) :=
  ∀ t ∈ Icc a b, HasDerivWithinAt X (A t (X t)) (Icc a b) t

theorem join {X Y : ℝ → E} (hab : a ≤ b) (hbc : b ≤ c) (hx : Integrates A a b X)
    (hy : Integrates A b c Y) (eq : X b = Y b) :
    ∃ Z : ℝ → E, Integrates A a c Z ∧ EqOn Z Y (Icc b c) := by
  let Z (t : ℝ) := if t ≤ b then X t else Y t
  have h₁ : EqOn Z X (Icc a b) := fun x h => ite_eq_left h.2
  have h₂ : EqOn Z Y (Icc b c) := by
    intro x h
    rcases h.1.eq_or_lt with rfl|hl
    · simp [Z,eq]
    exact ite_eq_right (not_le.mpr hl)
  have h₃ : Integrates A a b Z := by
    intro x h
    rw [h₁ h]
    exact (hx x h).congr_of_mem (fun _ hu => h₁ hu) h
  have h₄ : Integrates A b c Z := by
    intro x h
    rw [h₂ h]
    exact (hy x h).congr_of_mem (fun _ hu => h₂ hu) h
  refine ⟨Z, ?_, h₂⟩
  intro x h
  rcases lt_trichotomy x b with hl|rfl|hr
  · apply (h₃ x ⟨h.1, hl.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl)] with y hy h'
    exact ⟨hy.1, le_of_lt h'⟩
  · rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact (h₃ _ (right_mem_Icc.mpr hab)).union (h₄ _ (left_mem_Icc.mpr hbc))
  · apply (h₄ x ⟨hr.le, h.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr)] with y hy h'
    exact ⟨le_of_lt h', hy.2⟩

variable [CompleteSpace E]

theorem slab (hA : ContinuousOn A (Icc a b)) (hK : 0 < K)
    (hB : ∀ s ∈ Icc a b, ‖A s‖ ≤ K) (ht : t ∈ Icc a b)
    (hp : t-a ≤ 1/(2*K)) (hf : b-t ≤ 1/(2*K)) (z : E) :
    ∃ X : ℝ → E, X t = z ∧ Integrates A a b X := by
  let κ : NNReal := ⟨K,hK.le⟩
  let L : NNReal := ⟨2*K*‖z‖,by positivity⟩
  suffices IsPicardLindelof (fun s x => A s x) ⟨t,ht⟩ z ‖z‖₊ 0 L κ from
    this.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  constructor
  · intro s hs
    exact ((A s).lipschitzWith.weaken (show ‖A s‖₊ ≤ κ from hB s hs)).lipschitzOnWith
  · exact fun _ _ => hA.clm_apply continuousOn_const
  · intro s hs x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    change ‖x-z‖ ≤ ‖z‖ at hx
    apply ((A s).le_of_opNorm_le (hB s hs) x).trans
    have he : ‖x‖ ≤ 2*‖z‖ := by linarith [norm_le_norm_sub_add x z]
    change _ ≤ 2 * K * ‖z‖
    linarith [mul_le_mul_of_nonneg_left he hK.le]
  · change 2*K*‖z‖ * max (b-t) (t-a) ≤ ‖z‖ - (0:ℝ)
    have h := (le_div_iff₀ (by positivity : 0 < 2*K)).mp (max_le hf hp)
    linarith [mul_le_mul_of_nonneg_right h (norm_nonneg z)]

theorem variational (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) (hK : 0 < K)
    (hB : ∀ s ∈ Icc a b, ‖A s‖ ≤ K) (z : E) :
    ∃ X : ℝ → E, X b = z ∧ ∀ t ∈ Icc a b, HasDerivAt X (A t (X t)) t := by
  let P := projIcc a b hab
  let B := fun x => A (P x)
  have hc : Continuous B := hA.domRestrict.comp continuous_projIcc
  have hd (s : ℝ) : ‖B s‖ ≤ K := hB _ (P s).property
  let h := 1/(2*K)
  have hh : 0 < h := by unfold h; positivity
  have extend (n : ℕ) :
      ∃ X : ℝ → E, X b = z ∧ Integrates B (b-n*h) (b+h) X := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      exact slab hc.continuousOn hK (fun s _ => hd s) (left_mem_Icc.mpr (by linarith))
        (by rw [sub_self]; exact hh.le) (by rw [add_sub_cancel_left]) z
    | succ n ih =>
      obtain ⟨Y,hy,hY⟩ := ih
      have hl : b-(↑n+1)*h ≤ b-n*h := by linarith
      have hn : b-n*h ≤ b := sub_le_self _ (by positivity)
      obtain ⟨X,hx,hX⟩ := slab hc.continuousOn hK (fun s _ => hd s) (right_mem_Icc.mpr hl)
        (by change _ ≤ h; linarith) (by rw [sub_self]; exact hh.le) (Y (b-n*h))
      obtain ⟨Z,hZ,he⟩ := join hl (by linarith) hX hY hx
      exact ⟨Z,(he (show b ∈ Icc (b-n*h) (b+h) from ⟨hn,by linarith⟩)).trans hy,
        by push_cast; exact hZ⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/h)
  obtain ⟨X,hx,hX⟩ := extend n
  refine ⟨X,hx,fun t ht => ?_⟩
  have ht' : t ∈ Ioo (b-n*h) (b+h) :=
    ⟨by linarith [(div_lt_iff₀ hh).mp hn, ht.1], by linarith [ht.2]⟩
  have h' := (hX t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
  simpa [B, P, projIcc_of_mem hab ht] using h'

/-- Response to a unit additive error over one block. -/
def response (K T : ℝ) : ℝ := (exp (K*T) - 1)/K

theorem response_nonneg (hk : 0 < K) (hT : 0 ≤ T) : 0 ≤ response K T :=
  div_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg hk.le hT))) hk.le

omit [CompleteSpace E] in
theorem backward {X : ℝ → E} {η : ℝ} (hk : 0 < K) (hη : 0 ≤ η)
    (ht : t ∈ Icc a b) (hl : b-t ≤ T)
    (hd : ∀ x ∈ Icc a b, ∃ w : E, HasDerivAt X w x ∧ ‖w‖ ≤ K*‖X x‖ + η) :
    ‖X t‖ ≤ exp (K*T) * ‖X b‖ + response K T * η := by
  let Y := fun x => X (b-x)
  have hder (x) (hx : x ∈ Icc 0 (b-t)) :
      HasDerivAt Y (deriv Y x) x ∧ ‖deriv Y x‖ ≤ K*‖Y x‖ + η := by
    have e : b-x ∈ Icc a b :=
      ⟨by linarith [hx.2,ht.1], by linarith [hx.1]⟩
    obtain ⟨w,hx',hw⟩ := hd (b-x) e
    have h : HasDerivAt Y (-w) x := by
      have hh := hx'.scomp x ((hasDerivAt_id' x).const_sub b)
      rw [neg_smul, one_smul] at hh
      exact hh
    rw [h.deriv]
    exact ⟨h, by rw [norm_neg]; exact hw⟩
  have hc : ContinuousOn Y (Icc 0 (b-t)) :=
    fun x hx => (hder x hx).1.continuousAt.continuousWithinAt
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc
    (fun x hx => (hder x (Ico_subset_Icc_self hx)).1.hasDerivWithinAt) le_rfl
    (fun x hx => (hder x (Ico_subset_Icc_self hx)).2) (b-t)
      (right_mem_Icc.mpr (sub_nonneg.mpr ht.2))
  simp only [Y,sub_zero,sub_sub_cancel] at h
  apply (h.trans (gronwallBound_mono (norm_nonneg _) hη hk.le hl)).trans_eq
  rw [gronwallBound_of_K_ne_0 hk.ne', response]
  ring

omit [CompleteSpace E] in
theorem linear_bound {X : ℝ → E} (hk : 0 < K) (hl : b-a ≤ T)
    (hb : ∀ s ∈ Icc a b, ‖A s‖ ≤ K)
    (hx : ∀ s ∈ Icc a b, HasDerivAt X (A s (X s)) s)
    (ht : t ∈ Icc a b) :
    ‖X t‖ ≤ exp (K*T) * ‖X b‖ := by
  have h := backward (X := X) hk le_rfl ht (by linarith [ht.1] : b-t ≤ T)
    (fun s hs => ⟨_,hx s hs,by rw [add_zero]; exact (A s).le_of_opNorm_le (hb s hs) (X s)⟩)
  simpa using h

theorem rough (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) (hk : 0 < K)
    (hb : ∀ s ∈ Icc a b, ‖A s‖ ≤ K) (hl : b-a ≤ T) :
    Angular.Propagator A a b (exp (K*T)) (exp (K*T)) := by
  intro z
  obtain ⟨X,hx,hX⟩ := variational hab hA hk hb z
  have h (s : ℝ) (hs : s ∈ Icc a b) := linear_bound hk hl hb hX hs
  simp only [hx] at h
  exact ⟨X,hx,h _ (left_mem_Icc.mpr hab),fun s hs => ⟨hX s hs,h _ hs⟩⟩

variable {η L : ℝ} {B : ℝ → E →L[ℝ] E}

omit [CompleteSpace E] in
theorem linear_difference {X Y : ℝ → E} (hab : a ≤ b) (hk : 0 < K)
    (hη : 0 ≤ η) (hl : b-a ≤ T)
    (hb : ∀ s ∈ Icc a b, ‖A s‖ ≤ K) (hb' : ∀ s ∈ Icc a b, ‖B s‖ ≤ K)
    (hd : ∀ s ∈ Icc a b, ‖A s - B s‖ ≤ η)
    (hx : ∀ s ∈ Icc a b, HasDerivAt X (A s (X s)) s)
    (hy : ∀ s ∈ Icc a b, HasDerivAt Y (B s (Y s)) s)
    (he : X b = Y b) :
    ‖X a - Y a‖ ≤ response K T * (η * (exp (K*T) * ‖Y b‖)) := by
  have h := backward (X := fun s => X s - Y s) (η := η * (exp (K*T) * ‖Y b‖))
    hk (by positivity) (left_mem_Icc.mpr hab) hl
  simp only [he, sub_self, norm_zero, mul_zero, zero_add] at h
  apply h
  intro s hs
  refine ⟨_,(hx s hs).fun_sub (hy s hs),?_⟩
  rw [show A s (X s) - B s (Y s) = A s (X s - Y s) + (A s - B s) (Y s) by
    simp [map_sub]]
  exact (norm_add_le ..).trans (add_le_add ((A s).le_of_opNorm_le (hb s hs) _)
    (((A s - B s).le_of_opNorm_le (hd s hs) _).trans
      (mul_le_mul_of_nonneg_left (linear_bound hk hl hb' hy hs) hη)))

/-- Actual and model path, compared in the same Euclidean space.
The error is measured only along the actual path. The model needs a
Lipschitz estimate for the velocity and its first derivative. -/
structure Close {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X Y : ℝ → F) (A B : ℝ → E →L[ℝ] E) (a b η K L : ℝ) : Prop where
  same : X b = Y b
  paths : ∀ t ∈ Icc a b, ∃ u v : F, HasDerivAt X u t ∧ HasDerivAt Y v t ∧
    ‖u-v‖ ≤ K * ‖X t - Y t‖ + η
  coefficients : ∀ t ∈ Icc a b, ‖A t - B t‖ ≤ η + L * ‖X t - Y t‖

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {X Y : ℝ → F}

omit [CompleteSpace E] in
theorem Close.diff (h : Close X Y A B a b η K L) (hk : 0 < K)
    (hη : 0 ≤ η) (hL : 0 ≤ L) (hl : b-a ≤ T) (ht : t ∈ Icc a b) :
    ‖A t - B t‖ ≤ η * (1 + L * response K T) := by
  have hp : ‖X t - Y t‖ ≤ response K T * η := by
    have h' := backward (X := fun s => X s - Y s) hk hη ht
      (by linarith [ht.1] : b-t ≤ T) (fun s hs => by
        obtain ⟨u,v,hu,hv,he⟩ := h.paths s hs
        exact ⟨_,hu.fun_sub hv,he⟩)
    simpa only [h.same,sub_self,norm_zero,mul_zero,zero_add] using h'
  apply (h.coefficients t ht).trans
  linarith [mul_le_mul_of_nonneg_left hp hL]

def loss (K L T : ℝ) : ℝ := response K T * (1 + L * response K T) * exp (K*T)

theorem tolerance (hk : 0 < K) (hL : 0 ≤ L) (hT : 0 ≤ T) :
    ∃ η : ℝ, 0 < η ∧ η * loss K L T ≤ 1 := by
  have ht := response_nonneg hk hT
  have hl : 0 ≤ loss K L T := by unfold loss; positivity
  refine ⟨1/(1+loss K L T), by positivity,?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- Transfer the differential estimate of the model flow. The variation
of a model vector is taken with final condition, the sign appropriate for
the pullback in the commuted transport equation. -/
theorem transfer {d : ℝ} (hab : a ≤ b) (hA : ContinuousOn A (Icc a b))
    (h : Close X Y A B a b η K L) (hk : 0 < K) (hL : 0 ≤ L)
    (hη : 0 ≤ η) (hl : b-a ≤ T) (hd : 1 ≤ d)
    (hsmall : η * loss K L T ≤ 1)
    (hb : ∀ s ∈ Icc a b, ‖A s‖ ≤ K) (hb' : ∀ s ∈ Icc a b, ‖B s‖ ≤ K)
    (model : ∀ z : E, ∃ V : ℝ → E, V b = z ∧ ‖V a‖ ≤ d * ‖z‖ ∧
      ∀ t ∈ Icc a b, HasDerivAt V (B t (V t)) t) :
    Angular.Propagator A a b (2*d) (exp (K*T)) := by
  intro z
  obtain ⟨U,hu,hU⟩ := variational hab hA hk hb z
  obtain ⟨V,hv,hs,hV⟩ := model z
  refine ⟨U,hu,?_,fun t ht => ⟨hU t ht,by rw [← hu]; exact linear_bound hk hl hb hU ht⟩⟩
  have hr := response_nonneg hk ((sub_nonneg.mpr hab).trans hl)
  have hdif := linear_difference hab hk (by positivity) hl hb hb'
    (fun _ ht => h.diff hk hη hL hl ht) hU hV (hu.trans hv.symm)
  rw [hv] at hdif
  have h1 := mul_le_mul_of_nonneg_right hsmall (norm_nonneg z)
  unfold loss at h1
  linarith [norm_le_norm_sub_add (U a) (V a), mul_le_mul_of_nonneg_right hd (norm_nonneg z)]

end Vacuum.Variation
