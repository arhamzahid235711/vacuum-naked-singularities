module

public import Vacuum.Repair.UniformRepair

/-!
# Local Lipschitz comparison on the actual compact images of two wave states
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave
namespace Hyper

variable {ι : Type*} [Fintype ι]
    {T R c : ℝ} {p : Space} {U V : Column ι}
    {B : DriftField} {C : SpatialField} {z : Event}

omit [Fintype ι] in
lemma gradient_sub (h : ∀ i, SmoothAt (U i) z) (k : ∀ i, SmoothAt (V i) z)
    (a : Axis) (i : ι) :
    gradient (U-V) z a i = gradient U z a i - gradient V z a i := by
  cases a with
  | none => exact td_sub (h i) (k i)
  | some j => exact sd_sub (h i) (k i) j

lemma arguments_regular (h : ∀ i, Regular T p R (U i)) (hz : z ∈ cyl T p R) :
    ContDiffAt ℝ ∞ (arguments U) z := by
  apply (smooth_evaluate (fun i => h i _ hz)).prodMk
  rw [contDiffAt_pi]
  rintro (_|k) <;> rw [contDiffAt_pi] <;> intro i
  · exact (h i).time z hz
  exact (h i).space k z hz

lemma argument_lip {S : Set Event} {f : Inputs ι → ℝ} (hs : IsCompact S)
    (hc : S ⊆ cyl T p R) (u : ∀ i, Regular T p R (U i)) (v : ∀ i, Regular T p R (V i))
    (hu : ∀ z ∈ cyl T p R, ContDiffAt ℝ ∞ f (arguments U z))
    (hv : ∀ z ∈ cyl T p R, ContDiffAt ℝ ∞ f (arguments V z)) :
    ∃ K ≥ (0:ℝ), ∀ z ∈ S, |f (arguments U z)-f (arguments V z)| ≤
      K * dist (arguments U z) (arguments V z) := by
  have hi : ContinuousOn (arguments U) S :=
    fun _ hz => (arguments_regular u (hc hz)).continuousAt.continuousWithinAt
  have hj : ContinuousOn (arguments V) S :=
    fun _ hz => (arguments_regular v (hc hz)).continuousAt.continuousWithinAt
  have hk := (hs.image_of_continuousOn hi).union (hs.image_of_continuousOn hj)
  have hl : LocallyLipschitzOn (arguments U '' S ∪ arguments V '' S) f := by
    intro a ha
    have he : ContDiffAt ℝ ∞ f a := by
      rcases ha with ⟨z,hz,rfl⟩|⟨z,hz,rfl⟩
      · exact hu _ (hc hz)
      exact hv _ (hc hz)
    obtain ⟨D,t,ht,hd⟩ := (contDiffAt_infty.mp he 1).exists_lipschitzOnWith
    exact ⟨D,t,mem_nhdsWithin_of_mem_nhds ht,hd⟩
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact hk
  refine ⟨K,K.val_nonneg,fun z hz => ?_⟩
  rw [← Real.dist_eq]
  exact hK.dist_le_mul _ (.inl ⟨z,hz,rfl⟩) _ (.inr ⟨z,hz,rfl⟩)

lemma Causal.arguments_distance (h : Causal T p R c B C)
    (u : ∀ i, Regular T p R (U i)) (v : ∀ i, Regular T p R (V i))
    {t b : ℝ} (ht : t < T) (hb : b < R) :
    ∃ K ≥ (0:ℝ), ∀ z ∈ cyl t p b, dist (arguments U z) (arguments V z) ≤
      K * magnitude (liftedState C (U-V)) z := by
  let E := magnitude (liftedState C (U-V))
  have he : ∀ z ∈ cyl t p b, 0 ≤ E z := fun z _ => mag_nonneg _ z
  obtain ⟨D,hD,hd⟩ := Dominated.uniform
    (fun i : Axis × ι => fun z => gradient (U-V) z i.1 i.2) he
    (fun i => h.lower_gradient (U-V) i.2 i.1 _ ht _ hb)
  refine ⟨1+D,by positivity,fun z hz => ?_⟩
  have ha := he z hz
  change dist (arguments U z) (arguments V z) ≤ (1+D)*E z
  have hh := mul_nonneg hD ha
  rw [Prod.dist_eq,add_mul,one_mul]
  have hp := add_nonneg ha hh
  apply max_le
  · apply (dist_pi_le_iff hp).mpr
    intro i
    rw [Real.dist_eq]
    exact (state_component (evaluate (liftedState C (U-V)) z) (i,fieldSlot)).trans
      (le_add_of_nonneg_right hh)
  apply (dist_pi_le_iff hp).mpr
  intro a
  apply (dist_pi_le_iff hp).mpr
  intro i
  have hz' := cyl_subset ht.le hb.le hz
  rw [Real.dist_eq]
  have h₁ := hd (a,i) z hz
  rw [gradient_sub (fun j => u j _ hz') (fun j => v j _ hz')] at h₁
  exact h₁.trans (le_add_of_nonneg_left ha)


theorem Causal.coefficient (h : Causal T p R c B C)
    (u : ∀ i, Regular T p R (U i)) (v : ∀ i, Regular T p R (V i))
    {f : Inputs ι → ℝ}
    (hu : ∀ z ∈ cyl T p R, ContDiffAt ℝ ∞ f (arguments U z))
    (hv : ∀ z ∈ cyl T p R, ContDiffAt ℝ ∞ f (arguments V z)) :
    Lower T p R C (U-V) (fun z => f (arguments U z) - f (arguments V z)) := by
  intro t ht b hb
  have hs := (isCompact_Icc (a := -t) (b := t)).prod (isCompact_closedBall p b)
  have hc : Icc (-t) t ×ˢ closedBall p b ⊆ cyl T p R := by
    intro z hz
    have hx : ‖z.2-p‖ ≤ b := by simpa [mem_closedBall,dist_eq_norm] using hz.2
    exact ⟨(abs_le.mpr hz.1).trans_lt ht,hx.trans_lt hb⟩
  obtain ⟨K,hK,hk⟩ := argument_lip hs hc u v hu hv
  obtain ⟨D,hD,hd⟩ := h.arguments_distance u v ht hb
  refine ⟨K*D,mul_nonneg hK hD,fun z hz => ?_⟩
  have hz' : z ∈ Icc (-t) t ×ˢ closedBall p b :=
    ⟨abs_le.mp hz.1.le,by simpa [mem_closedBall,dist_eq_norm] using hz.2.le⟩
  rw [mul_assoc]
  exact (hk z hz').trans (mul_le_mul_of_nonneg_left (hd z hz) hK)

end Hyper
end Vacuum.Repair
