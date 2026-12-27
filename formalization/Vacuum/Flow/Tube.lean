module

public import Vacuum.Analysis.Variation

/-!
# A global bounded field agreeing with the true field in a moving tube

Radial retraction is two-Lipschitz in an arbitrary norm. In particular
it works for the product norms of the angular variations, where Hilbert
space projection need not be available.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {r : ℝ} {x y : E}

def retract (r : ℝ) (x : E) := (r / max r ‖x‖) • x

theorem retract_eq (hr : 0 < r) (hx : ‖x‖ ≤ r) : retract r x = x := by
  simp [retract,max_eq_left hx,hr.ne']

theorem retract_norm (hr : 0 < r) (x : E) : ‖retract r x‖ ≤ r := by
  have hm := hr.trans_le (le_max_left r ‖x‖)
  rw [retract,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div]
  exact (div_le_iff₀ hm).mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le)

theorem retract_scale (hr : 0 < r) (x : E) :
    (max r ‖x‖) • retract r x = r • x := by
  have hm := hr.trans_le (le_max_left r ‖x‖)
  rw [retract,smul_smul,mul_div_cancel₀ _ hm.ne']

theorem retract_lip (hr : 0 < r) : LipschitzWith 2 (retract (E := E) r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hm := hr.trans_le (le_max_left r ‖x‖)
  have h : |max r ‖y‖ - max r ‖x‖| ≤ ‖x-y‖ := by
    rw [abs_sub_comm]
    apply (abs_max_sub_max_le_max _ _ _ _).trans
    simpa using max_le (norm_nonneg (x-y)) (abs_norm_sub_norm_le x y)
  have he : max r ‖x‖ • (retract r x - retract r y) =
      r • (x - y) + (max r ‖y‖ - max r ‖x‖) • retract r y := by
    rw [smul_sub,retract_scale hr,sub_smul,retract_scale hr,smul_sub]
    abel
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_ofNat]
  refine le_of_mul_le_mul_left ?_ hm
  rw [← Real.norm_of_nonneg hm.le,← norm_smul,he,Real.norm_of_nonneg hm.le]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hr.le,Real.norm_eq_abs]
  have hn := mul_le_mul h (retract_norm hr y) (norm_nonneg _) (norm_nonneg _)
  nlinarith [(mul_le_mul_of_nonneg_right (le_max_left r ‖x‖) (norm_nonneg (x-y)))]

def tube (r : ℝ) (x y : E) := x + retract r (y-x)

theorem tube_mem (hr : 0 < r) : tube r x y ∈ closedBall x r := by
  rw [mem_closedBall,dist_eq_norm,tube,add_sub_cancel_left]
  exact retract_norm hr _

theorem tube_eq (hr : 0 < r) (hy : y ∈ closedBall x r) : tube r x y = y := by
  rw [mem_closedBall,dist_eq_norm] at hy
  rw [tube,retract_eq hr hy,add_sub_cancel]

theorem tube_lip (hr : 0 < r) (x : E) : LipschitzWith 2 (tube r x) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  rw [tube,tube,dist_add_left]
  simpa only [dist_sub_right] using (retract_lip hr).dist_le_mul (y-x) (z-x)

variable {S : Set E} {a b : ℝ} {u : ℝ → E} {f : ℝ → E → E}

theorem tube_cont (hr : 0 < r) (y : E) : Continuous fun x => tube r x y :=
  continuous_id.add ((retract_lip hr).continuous.comp (continuous_const.sub continuous_id))

/-- The restriction to a moving tube need only hold on the prescribed
time interval. Picard iteration can use an arbitrarily large ball. -/
theorem clipped [CompleteSpace E] (hab : a ≤ b) (hr : 0 < r)
    (hc : ContinuousOn u (Icc a b)) (hs : ∀ t ∈ Icc a b, closedBall (u t) r ⊆ S)
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ S))
    {L K : ℝ≥0} (hb : ∀ t ∈ Icc a b, ∀ y ∈ S, ‖f t y‖ ≤ L)
    (hl : ∀ t ∈ Icc a b, LipschitzOnWith K (f t) S) (y : E) :
    ∃ v : ℝ → E, v a = y ∧ ∀ t ∈ Icc a b,
      HasDerivWithinAt v (f t (tube r (u t) (v t))) (Icc a b) t := by
  let R : ℝ≥0 := ⟨L * (b-a), mul_nonneg L.coe_nonneg (sub_nonneg.mpr hab)⟩
  let t₀ : Icc a b := ⟨a,left_mem_Icc.mpr hab⟩
  let F := fun t z => f t (tube r (u t) z)
  have hp : IsPicardLindelof F t₀ y R 0 L (K*2) := by
    constructor
    · intro t ht
      exact (hl t ht).comp (tube_lip hr _).lipschitzOnWith
        (fun _ _ => hs t ht (tube_mem hr))
    · intro x _
      exact hf.comp (continuousOn_id.prodMk ((tube_cont hr x).comp_continuousOn hc))
        (fun t ht => ⟨ht,hs _ ht (tube_mem hr)⟩)
    · exact fun t ht _ _ => hb t ht _ (hs _ ht (tube_mem hr))
    · change (L:ℝ) * max (b-a) (a-a) ≤ L * (b-a) - ((0:ℝ≥0):ℝ)
      simp only [sub_self,NNReal.coe_zero,sub_zero,max_eq_left (sub_nonneg.mpr hab),
        le_refl]
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

end Vacuum.Flow
