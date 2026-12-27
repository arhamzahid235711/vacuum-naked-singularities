module

public import Vacuum.Exterior.PullbackOrder

/-!
Uniform angular bounds from the signed principal term
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Metric
open scoped NNReal

namespace Forward
open Vacuum.Flow

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem slice_norm {F : ℝ × X → E} (hF : ContDiff ℝ n F) :
    Continuous (fun p : ℝ × X => ‖iteratedFDeriv ℝ n (fun y => F (p.1,y)) p.2‖) := by
  induction n generalizing E with
  | zero =>
    simp only [norm_iteratedFDeriv_zero,Prod.mk.eta]
    exact hF.continuous.norm
  | succ n ih =>
    let I := ContinuousLinearMap.inr ℝ ℝ X
    let V := fun p => (fderiv ℝ F p).comp I
    have hd : ContDiff ℝ n (fderiv ℝ F) := hF.fderiv_right (by simp)
    have hv : ContDiff ℝ n V := hd.clm_comp contDiff_const
    have he (s : ℝ) : fderiv ℝ (fun y => F (s,y)) = fun y => V (s,y) := by
      ext y v
      have ha : HasFDerivAt (fun z : X => (s,z)) I y :=
        (hasFDerivAt_const s y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)
      have h := ((hF.differentiable (by simp) _).hasFDerivAt.comp y ha).fderiv
      rw [show (fun y => F (s,y)) = F ∘ (fun y => (s,y)) from rfl,h]
    simp only [← norm_iteratedFDeriv_fderiv,he]
    exact ih hv

theorem bounded_interval {F : ℝ → X → E} {K : Set X} {T : ℝ}
    (hF : ContDiff ℝ n (fun z : ℝ × X => F (z.1^2) z.2)) (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j ≤ n, ∀ t ∈ Icc 0 T, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (F t) x‖ ≤ C := by
  have h : ∀ᶠ C : ℝ in atTop, ∀ j ∈ Iic n, ∀ t ∈ Icc 0 T,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ j (F t) x‖ ≤ C := by
    apply (eventually_all_finite (finite_Iic n)).mpr
    intro j hj
    have hc := (slice_norm (n := j) (hF.of_le (by exact_mod_cast (show j ≤ n from hj)))).comp
      (continuous_fst.sqrt.prodMk continuous_snd)
    obtain ⟨B,hB⟩ := ((isCompact_Icc (a := 0) (b := T)).prod hK).exists_bound_of_continuousOn
      hc.continuousOn
    filter_upwards [eventually_ge_atTop B] with C hC
    intro t ht x hx
    have hu := hB (t,x) ⟨ht,hx⟩
    change ‖‖iteratedFDeriv ℝ j (F ((√t)^2)) x‖‖ ≤ B at hu
    rw [Real.sq_sqrt ht.1,norm_norm] at hu
    exact hu.trans hC
  exact ((eventually_ge_atTop 1).and h).exists

namespace Travel

variable {b : X → X} {L : X → End E} (S : Travel b L)
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] {K : Set X}

def size (n : ℕ) (f : X → E) (K : Set X) (m : ℝ) :=
  ∀ j ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ m


def cost (n : ℕ) (C D : ℝ) :=
  ∑ i ∈ Finset.range (n+1), ↑(n.choose i) * C * (↑((n-i).factorial) * D^(n-i))

theorem cost_pos {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D) :
    0 ≤ cost n C D := by
  unfold cost
  exact Finset.sum_nonneg (fun _ _ => by positivity)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] in
theorem simple_estimate {C D m : ℝ} {φ : X → X} {P : X → End E} {f : X → E}
    (hc : 0 ≤ C) (hd : 1 ≤ D)
    (hφ : ContDiff ℝ n φ) (hP : ContDiff ℝ n P) (hf : ContDiff ℝ n f)
    (h₁ : size n P K C) (h₂ : size n φ K D) (h₃ : size n f K m) (h : MapsTo φ K K) :
    ∀ x ∈ K, ‖iteratedFDeriv ℝ n (JetsStep.pull P φ f) x‖ ≤ cost n C D * m := by
  intro x hx
  refine (norm_iteratedFDeriv_clm_apply hP (hf.comp hφ) x (le_refl (n : WithTop ℕ∞))).trans ?_
  rw [cost,Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i hi
  have he : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hn : ((n-i:ℕ) : WithTop ℕ∞) ≤ n := by exact_mod_cast (Nat.sub_le n i)
  have hu := norm_iteratedFDeriv_comp_le hf hφ hn x (C := m) (D := D)
    (fun j hj => h₃ j (hj.trans (Nat.sub_le _ _)) _ (h hx))
    (fun j hj hj' => (h₂ j (hj'.trans (Nat.sub_le _ _)) x hx).trans
      (le_self_pow₀ hd (by omega)))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (h₁ i he x hx) (by positivity :
    (0:ℝ) ≤ ↑(n.choose i))) hu (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem compact_jets (hb : ContDiff ℝ (n+1:ℕ) b) (hL : ContDiff ℝ (n+1:ℕ) L)
    (hK : IsCompact K) (hφ : ∀ t, 0 ≤ t → MapsTo (S.x t) K K) (T ρ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → E, ContDiff ℝ n f →
      ∀ m, 0 ≤ m → size n f K m → ∀ t ∈ Icc 0 T, ∀ x ∈ K,
        Real.exp (ρ*t) * ‖iteratedFDeriv ℝ n (S.apply f t) x‖ ≤ C*m := by
  have ha := squared (smooth_lift hb hL) (contDiff_id.prodMk contDiff_const)
    S.pair_zero S.pair_flow
  obtain ⟨C,hC,hc⟩ := bounded_interval (T := T) (F := S.P) ha.snd hK
  obtain ⟨D,hD,hd⟩ := bounded_interval (T := T) (F := S.x) ha.fst hK
  have h₁ := zero_le_one.trans hC
  have h₂ := zero_le_one.trans hD
  have h₃ := cost_pos (n := n) h₁ h₂
  refine ⟨Real.exp (|ρ| * T) * cost n C D,by positivity,fun f hf m hm hmf t ht x hx => ?_⟩
  have hr := regular (smooth_lift hb hL) (contDiff_id.prodMk contDiff_const)
    S.pair_zero S.pair_flow ht.1
  rw [mul_assoc]
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul (le_abs_self _) ht.2 ht.1 (abs_nonneg _)))
    (simple_estimate h₁ hD (φ := S.x t) (P := S.P t) hr.fst hr.snd hf
      (fun j hj => hc j hj t ht) (fun j hj => hd j hj t ht) hmf (hφ t ht.1) x hx)
    (norm_nonneg _) (Real.exp_pos _).le

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X] in
private theorem iterate_step {T A B : ℝ} (hT : 0 < T) {u : ℝ → X → ℝ}
    {φ : X → X} (hφ : MapsTo φ K K)
    (hi : ∀ t ∈ Icc 0 T, ∀ x ∈ K, u t x ≤ A)
    (hs : ∀ t, 0 ≤ t → ∀ x ∈ K, u (T+t) x ≤ 1/2*u t (φ x)+B) :
    ∀ t, 0 ≤ t → ∀ x ∈ K, u t x ≤ max A (2*B) := by
  suffices hb : ∀ m : ℕ, ∀ t, 0 ≤ t → t ≤ m*T → ∀ x ∈ K, u t x ≤ max A (2*B) by
    intro t ht
    obtain ⟨m,hm⟩ := exists_nat_gt (t/T)
    exact hb m t ht ((div_lt_iff₀ hT).mp hm).le
  intro m
  induction m with
  | zero =>
    intro t ht hu x hx
    simp only [Nat.cast_zero,zero_mul] at hu
    exact (hi t ⟨ht,hu.trans hT.le⟩ x hx).trans (le_max_left _ _)
  | succ m ih =>
    intro t ht hu x hx
    rcases le_total t T with h|h
    · exact (hi t ⟨ht,h⟩ x hx).trans (le_max_left _ _)
    rw [Nat.cast_succ,add_mul,one_mul] at hu
    have hh := ih (t-T) (sub_nonneg.mpr h) (by linarith) (φ x) (hφ hx)
    have hg := hs (t-T) (sub_nonneg.mpr h) x hx
    rw [add_sub_cancel] at hg
    linarith [le_max_right A (2*B)]


private theorem next_order {T ρ B : ℝ} (hT : 0 < T)
    (hb : ContDiff ℝ (n+1:ℕ) b) (hL : ContDiff ℝ (n+1:ℕ) L)
    (hK : IsCompact K) (hφ : ∀ t, 0 ≤ t → MapsTo (S.x t) K K)
    (hm : ∀ x ∈ K, Real.exp (ρ*T) * (‖S.P T x‖ * ‖fderiv ℝ (S.x T) x‖^n) ≤ 1/2)
    (hB : 0 ≤ B)
    (hl : ∀ f : X → E, ContDiff ℝ n f →
      ∀ m, 0 ≤ m → size n f K m → ∀ j < n, ∀ t, 0 ≤ t → ∀ x ∈ K, Real.exp (ρ*t) *
      ‖iteratedFDeriv ℝ j (S.apply f t) x‖ ≤ B*m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → E, ContDiff ℝ n f →
      ∀ m, 0 ≤ m → size n f K m → ∀ t, 0 ≤ t → ∀ x ∈ K,
      Real.exp (ρ*t) * ‖iteratedFDeriv ℝ n (S.apply f t) x‖ ≤ C*m := by
  have hp := regular (smooth_lift hb hL) (contDiff_id.prodMk contDiff_const)
    S.pair_zero S.pair_flow hT.le
  obtain ⟨D,_,hd⟩ := JetsStep.estimate (E := E) (P := S.P T) (φ := S.x T) hK hp.snd hp.fst
  obtain ⟨A,hA,h₀⟩ := S.compact_jets hb hL hK hφ T ρ
  refine ⟨max A (2*(Real.exp (ρ*T)*(D*B))), hA.trans (le_max_left _ _),?_⟩
  intro f hf m hm₀ hmf
  rw [max_mul_of_nonneg _ _ hm₀,mul_assoc 2,mul_assoc (Real.exp _),mul_assoc D]
  refine iterate_step (u := fun t x => Real.exp (ρ*t) *
      ‖iteratedFDeriv ℝ n (S.apply f t) x‖) hT (hφ _ hT.le) (h₀ f hf m hm₀ hmf) ?_
  intro t ht x hx
  let a := B*m / Real.exp (ρ*t)
  have ha : 0 ≤ a := by unfold a; positivity
  have hlow (j) (hj : j < n) :
      ‖iteratedFDeriv ℝ j (S.apply f t) (S.x T x)‖ ≤ a := by
    rw [show a = _ from rfl,le_div_iff₀ (Real.exp_pos _),mul_comm]
    exact hl f hf m hm₀ hmf j hj t ht _ (hφ _ hT.le hx)
  have hd' := hd _ (S.smooth hb hL hf ht) x hx a ha hlow
  have hb' : ContDiff ℝ 1 b := hb.of_le (by simp)
  have hL' : ContDiff ℝ 1 L := hL.of_le (by simp)
  have hg : S.apply f (T+t) = JetsStep.pull (S.P T) (S.x T) (S.apply f t) :=
    funext (S.semigroup hb' hL' f hT.le ht)
  rw [hg,mul_add,Real.exp_add]
  refine (mul_le_mul_of_nonneg_left hd' (by positivity :
    0 ≤ Real.exp (ρ*T) * Real.exp (ρ*t))).trans ?_
  have he : Real.exp (ρ*t) * a = B*m := mul_div_cancel₀ (B*m) (Real.exp_pos _).ne'
  have hl' := mul_le_mul_of_nonneg_right (hm x hx) (by positivity :
    0 ≤ Real.exp (ρ*t) * ‖iteratedFDeriv ℝ n (S.apply f t) (S.x T x)‖)
  linear_combination hl' + Real.exp (ρ*T) * D * he



/-- A single block with small principal coefficient at every retained
order controls the angular derivatives at all positive times. -/
theorem jet_bound {T ρ : ℝ} (hT : 0 < T)
    (hb : ContDiff ℝ (n+1:ℕ) b) (hL : ContDiff ℝ (n+1:ℕ) L)
    (hK : IsCompact K) (hφ : ∀ t, 0 ≤ t → MapsTo (S.x t) K K)
    (hm : ∀ j ≤ n, ∀ x ∈ K,
      Real.exp (ρ*T) * (‖S.P T x‖ * ‖fderiv ℝ (S.x T) x‖^j) ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → E, ContDiff ℝ n f →
      ∀ m, 0 ≤ m → size n f K m → ∀ j ≤ n, ∀ t, 0 ≤ t → ∀ x ∈ K,
      Real.exp (ρ*t) * ‖iteratedFDeriv ℝ j (S.apply f t) x‖ ≤ C*m := by
  induction n with
  | zero =>
    obtain ⟨C,hC,h⟩ := S.next_order hT hb hL hK hφ (hm 0 le_rfl)
      (le_refl 0) (by intro f hf m hm hmf j hj; omega)
    refine ⟨C,hC,fun f hf m hm hmf j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact h f hf m hm hmf
  | succ n ih =>
    obtain ⟨B,hB,hl⟩ := ih (hb.of_le (by simp)) (hL.of_le (by simp))
      (fun j hj => hm j (Nat.le_succ_of_le hj))
    obtain ⟨C,hC,h⟩ := S.next_order hT hb hL hK hφ (hm (n+1) le_rfl) hB
      (fun f hf m hm hmf j hj => hl f (hf.of_le (by simp)) m hm
        (fun i hi => hmf i (Nat.le_succ_of_le hi)) j (Nat.le_of_lt_succ hj))
    refine ⟨max B C,hB.trans (le_max_left _ _),fun f hf m hm hmf j hj t ht x hx => ?_⟩
    rw [max_mul_of_nonneg _ _ hm]
    rcases eq_or_lt_of_le hj with rfl | hj'
    · exact (h f hf m hm hmf t ht x hx).trans (le_max_right _ _)
    · exact (hl f (hf.of_le (by simp)) m hm (fun i hi => hmf i (Nat.le_succ_of_le hi)) j
        (Nat.le_of_lt_succ hj') t ht x hx).trans (le_max_left _ _)


/-- The distortion cost for order n is n times its exponential rate. Large
prefactors on a fixed angular chart are harmless, including when the rate
margin is small. No uniformity in a vanishing margin is asserted. -/
theorem exponential {d β ρ A B : ℝ}
    (hb : ContDiff ℝ (n+1:ℕ) b) (hL : ContDiff ℝ (n+1:ℕ) L)
    (hK : IsCompact K)
    (hφ : ∀ t, 0 ≤ t → MapsTo (S.x t) K K)
    (hβ : 0 ≤ β) (hm : ρ+n*β < d)
    (hP : ∀ t, 0 ≤ t → ∀ x ∈ K, ‖S.P t x‖ ≤ A*Real.exp (-d*t))
    (hj : ∀ t, 0 ≤ t → ∀ x ∈ K, ‖fderiv ℝ (S.x t) x‖ ≤ B*Real.exp (β*t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → E, ContDiff ℝ n f →
      ∀ m, 0 ≤ m → size n f K m → ∀ j ≤ n, ∀ t, 0 ≤ t → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (S.apply f t) x‖ ≤ C*m * Real.exp (-ρ*t) := by
  have ha : ∀ᶠ T : ℝ in atTop, ∀ j ∈ Iic n,
      A*B^j*Real.exp ((ρ+j*β-d)*T) ≤ 1/2 := by
    apply (eventually_all_finite (finite_Iic n)).mpr
    intro j hj
    have hn : (j : ℝ) ≤ n := by exact_mod_cast (show j ≤ n from hj)
    have h : ρ+j*β-d < 0 := by linarith [mul_le_mul_of_nonneg_right hn hβ]
    have hl := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg h)).const_mul (A*B^j)
    rw [mul_zero] at hl
    exact hl.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨T,hT,ht⟩ := (ha.and (eventually_gt_atTop 0)).exists
  have hu (j) (h : j ≤ n) (x) (hx : x ∈ K) :
      Real.exp (ρ*T) * (‖S.P T x‖ * ‖fderiv ℝ (S.x T) x‖^j) ≤ 1/2 := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (hP T ht.le x hx) (pow_le_pow_left₀ (norm_nonneg _) (hj T ht.le x hx) j)
        (by positivity) ((norm_nonneg _).trans (hP T ht.le x hx))) (Real.exp_pos _).le) ?_
    apply le_of_eq_of_le _ (hT j h)
    rw [mul_pow,← Real.exp_natCast_mul,show (ρ+j*β-d)*T = ρ*T+ -d*T+j*(β*T) by ring,
      Real.exp_add,Real.exp_add]
    ring
  obtain ⟨C,hC,h⟩ := S.jet_bound ht hb hL hK hφ hu
  refine ⟨C,hC,fun f hf m hm hmf j hj t ht x hx => ?_⟩
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact h f hf m hm hmf j hj t ht x hx

end Travel
end Forward
end Vacuum.Exterior
