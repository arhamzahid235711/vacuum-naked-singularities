module

public import Vacuum.Clock.Inverse

/-!
# A common affine band

The source interval may map strictly beyond the band on either side.
In a crossing chart where affine distance decreases with the optical
coordinate, the source coordinate increases with its negative. Both
source and target intervals are rescaled to the unit interval.
-/
@[expose] public section
noncomputable section
open Set Filter Topology

namespace Vacuum.Clock
open Band

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Valid (K : Set X) (m M : ℝ) (h : ℝ × X → ℝ) : Prop where
  convex : Convex ℝ K
  pos : 0 < m
  large : 1 ≤ M
  left : ∀ x ∈ K, h (0,x) ≤ 0
  right : ∀ x ∈ K, 1 ≤ h (1,x)
  regular : ∀ z ∈ cylinder K, ContDiffAt ℝ 2 h z
  slope : ∀ z ∈ cylinder K, m ≤ fderiv ℝ h z (1,0)
  upper : ∀ z ∈ cylinder K, ‖fderiv ℝ h z‖ ≤ M

namespace Valid

variable {K : Set X} {m M : ℝ} {h : ℝ × X → ℝ} {z w : ℝ × X}

theorem positive (H : Valid K m M h) (hz : z ∈ cylinder K) : z ∈ good h :=
  ⟨H.regular z hz,H.pos.trans_le (H.slope _ hz)⟩

theorem correct (H : Valid K m M h) (hz : z ∈ cylinder K) : z ∈ branch h := by
  intro t ht
  exact H.positive ⟨⟨mul_nonneg ht.1 hz.1.1,
    (mul_le_of_le_one_left hz.1.1 ht.2).trans hz.1.2⟩,hz.2⟩

theorem full (H : Valid K m M h) (hz : z ∈ cylinder K) :
    ∃ y ∈ cylinder K, change h y = z := by
  obtain ⟨u,x⟩ := z
  have hc : ContinuousOn (fun t : ℝ => h (t,x)) (Icc 0 1) :=
    fun t ht => (along (H.positive (z := (t,x)) ⟨ht,hz.2⟩)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc
    (show u ∈ Icc (h (0,x)) (h (1,x)) from
      ⟨(H.left _ hz.2).trans hz.1.1,hz.1.2.trans (H.right _ hz.2)⟩)
  exact ⟨(t,x),⟨ht,hz.2⟩,Prod.ext he rfl⟩

theorem maps (H : Valid K m M h) : MapsTo (undo h) (cylinder K) (cylinder K) := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := H.full hz
  rwa [undo_change (H.correct hy)]

theorem recovers (H : Valid K m M h) (hz : z ∈ cylinder K) :
    change h (undo h z) = z := by
  obtain ⟨y,hy,rfl⟩ := H.full hz
  rw [undo_change (H.correct hy)]

theorem snd (H : Valid K m M h) (hz : z ∈ cylinder K) : (undo h z).2 = z.2 :=
  congrArg Prod.snd (a₁ := change h (undo h z)) (H.recovers hz)

theorem fst (H : Valid K m M h) (hz : z ∈ cylinder K) : h (undo h z) = z.1 :=
  congrArg Prod.fst (H.recovers hz)

theorem lip (H : Valid K m M h) (hz : z ∈ cylinder K) (hw : w ∈ cylinder K) :
    dist (h z) (h w) ≤ M * dist z w := by
  rw [dist_eq_norm,dist_eq_norm]
  exact ((convex_Icc (0 : ℝ) 1).prod H.convex).norm_image_sub_le_of_norm_fderiv_le
    (fun _ hv => (H.regular _ hv).differentiableAt (by simp)) H.upper hw hz


theorem lower_on_ray (H : Valid K m M h) {x : X} (hx : x ∈ K)
    {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hle : a ≤ b) :
    m * (b-a) ≤ h (b,x) - h (a,x) := by
  let f := fun t : ℝ => h (t,x) - m*t
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt f (fderiv ℝ h (t,x) (1,0) - m) t := by
    have hi := along (H.positive (z := (t,x)) ⟨ht,hx⟩)
    simpa using hi.fun_sub ((hasDerivAt_id' t).const_mul m)
  have hm : MonotoneOn f (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hd _ ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd _ (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact sub_nonneg.mpr (H.slope _ ⟨interior_subset ht,hx⟩)
  have hh := hm ha hb hle
  unfold f at hh
  linarith

theorem lower (H : Valid K m M h) (hz : z ∈ cylinder K) (hw : w ∈ cylinder K)
    (he : z.2 = w.2) : m * dist z w ≤ dist (h z) (h w) := by
  obtain ⟨a,x⟩ := z
  obtain ⟨b,y⟩ := w
  change x = y at he
  subst y
  rw [dist_prod_same_right,Real.dist_eq,Real.dist_eq]
  rcases le_total b a with hba|hba
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    exact (H.lower_on_ray hz.2 hw.1 hz.1 hba).trans (le_abs_self _)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hba),abs_sub_comm]
  exact (H.lower_on_ray hz.2 hz.1 hw.1 hba).trans (le_abs_self _)

variable [CompleteSpace X]

theorem inverse_reg (H : Valid K m M h) (hz : z ∈ cylinder K) :
    ContDiffAt ℝ 2 (undo h) z := by
  obtain ⟨y,hy,rfl⟩ := H.full hz
  exact (undo_local (H.correct hy)).1

theorem inverse_jet (H : Valid K m M h) (hz : z ∈ cylinder K) :
    fderiv ℝ (undo h) z = backward (fderiv ℝ h (undo h z)) ∧
    fderiv ℝ (fderiv ℝ (undo h)) z =
      second (fderiv ℝ h (undo h z)) (fderiv ℝ (fderiv ℝ h) (undo h z)) := by
  obtain ⟨y,hy,rfl⟩ := H.full hz
  have hb := H.correct hy
  rw [undo_change hb]
  exact ⟨(undo_local hb).2.1.fderiv,undo_second hb⟩

end Valid
end Vacuum.Clock
