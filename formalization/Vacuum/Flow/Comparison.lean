module

public import Vacuum.Flow.Tube

/-!
# A common Grönwall constant for the rays

The vector fields can differ. Only the discrepancy evaluated on the
reference trajectory enters the estimate.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {S : Set E} {a b r ε : ℝ} {K L : ℝ≥0} {u v : ℝ → E}
  {f g : ℝ → E → E}

def Solves (f : ℝ → E → E) (a b : ℝ) (u : ℝ → E) :=
  ∀ t ∈ Icc a b, HasDerivWithinAt u (f t (u t)) (Icc a b) t

theorem Solves.cont (hu : Solves f a b u) : ContinuousOn u (Icc a b) :=
  fun t ht => (hu t ht).continuousWithinAt

theorem right {u' : ℝ → E} (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    (t : ℝ) (ht : t ∈ Ico a b) : HasDerivWithinAt u (u' t) (Ici t) t :=
  (hu t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))

def factor (K T : ℝ) := gronwallBound 1 K 1 T

theorem factor_pos {K T : ℝ} (hK : 0 ≤ K) (hT : 0 ≤ T) : 0 < factor K T := by
  apply lt_of_lt_of_le _ (gronwallBound_mono zero_le_one zero_le_one hK hT)
  rw [gronwallBound_x0]
  norm_num

theorem factor_eq (K T ε : ℝ) : gronwallBound ε K ε T = factor K T * ε := by
  unfold factor
  by_cases hk : K = 0
  · rw [hk,gronwallBound_K0,gronwallBound_K0]
    ring
  rw [gronwallBound_of_K_ne_0 hk,gronwallBound_of_K_ne_0 hk]
  ring

theorem Solves.compare (hu : Solves f a b u) (hv : Solves g a b v)
    (hs : MapsTo u (Icc a b) S) (hs' : MapsTo v (Icc a b) S)
    (hl : ∀ t ∈ Icc a b, LipschitzOnWith K (g t) S)
    (he : 0 ≤ ε) (hi : dist (u a) (v a) ≤ ε)
    (hd : ∀ t ∈ Icc a b, dist (f t (u t)) (g t (u t)) ≤ ε)
    (t : ℝ) (ht : t ∈ Icc a b) :
    dist (u t) (v t) ≤ factor K (b-a) * ε := by
  have h := dist_le_of_approx_trajectories_ODE_of_mem (s := fun _ => S) (v := g)
    (fun t ht => hl t (Ico_subset_Icc_self ht)) hu.cont (right hu)
    (fun t ht => hd t (Ico_subset_Icc_self ht)) (fun t ht => hs (Ico_subset_Icc_self ht))
    hv.cont (right hv) (fun _ _ => (dist_self _).le)
    (fun t ht => hs' (Ico_subset_Icc_self ht)) hi t ht
  rw [add_zero] at h
  exact (h.trans (gronwallBound_mono he he K.coe_nonneg (sub_le_sub ht.2 le_rfl))).trans_eq (factor_eq _ _ _)

theorem Solves.unique (hu : Solves f a b u) (hv : Solves f a b v)
    (hs : MapsTo u (Icc a b) S) (hs' : MapsTo v (Icc a b) S)
    (hl : ∀ t ∈ Icc a b, LipschitzOnWith K (f t) S) (hi : u a = v a) :
    EqOn u v (Icc a b) := by
  intro t ht
  have h := hu.compare hv hs hs' hl (le_refl 0) (by simp [hi]) (by simp) _ ht
  simpa using h

theorem continue_in_tube [CompleteSpace E] (hab : a ≤ b) (hr : 0 < r)
    (hu : Solves f a b u) (hs : ∀ t ∈ Icc a b, closedBall (u t) r ⊆ S)
    (hc : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ S))
    (hb : ∀ t ∈ Icc a b, ∀ y ∈ S, ‖g t y‖ ≤ L)
    (hl : ∀ t ∈ Icc a b, LipschitzOnWith K (g t) S)
    (he : 0 ≤ ε) (hε : factor (K*2:ℝ≥0) (b-a) * ε ≤ r)
    {y : E} (hi : dist (u a) y ≤ ε)
    (hd : ∀ t ∈ Icc a b, dist (f t (u t)) (g t (u t)) ≤ ε) :
    ∃ v : ℝ → E, v a = y ∧ Solves g a b v ∧ MapsTo v (Icc a b) S ∧
      ∀ t ∈ Icc a b, dist (u t) (v t) ≤ factor (K*2:ℝ≥0) (b-a) * ε := by
  obtain ⟨v,hv,hD⟩ := clipped hab hr hu.cont hs hc hb hl y
  let G := fun t z => g t (tube r (u t) z)
  have hw : Solves G a b v := hD
  have hk : ∀ t ∈ Icc a b, LipschitzOnWith (K*2) (G t) univ := fun t ht =>
    (hl t ht).comp (tube_lip hr _).lipschitzOnWith (fun _ _ => hs t ht (tube_mem hr))
  have h := hu.compare hw (mapsTo_univ _ _) (mapsTo_univ _ _) hk he
    (by rwa [hv]) (by
      intro t ht
      dsimp [G]
      rw [tube_eq hr (mem_closedBall_self hr.le)]
      exact hd t ht)
  have ht (t : ℝ) (ht : t ∈ Icc a b) : v t ∈ closedBall (u t) r := by
    rw [mem_closedBall,dist_comm]
    exact (h t ht).trans hε
  refine ⟨v,hv,?_,fun t h' => hs t h' (ht t h'),h⟩
  intro t h'
  simpa only [tube_eq hr (ht t h')] using hD t h'

end Vacuum.Flow
