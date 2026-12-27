module

public import Vacuum.Global.DiamondEnd
public import Vacuum.Global.PastEndpoint

/-!
# Actual past endpoints for the compactified model

The attached space has its ordinary coordinate topology. Positive
future-factor margins on each past rule out the conformal edge. The
time coordinate controls the entire displacement, including paths
through the centre of the spatial coordinates.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

namespace PhysicalAtlas
variable {X P I : Type*} [TopologicalSpace X] [TopologicalSpace P]
  (A : PhysicalAtlas X P I)

/-- Forget the C¹ symbol bound and the tangent bundle. -/
def ambient : Ambient X I where
  base := A.base
  data := A.data
  cover := A.cover
  regular := fun i x hx => (A.regular i x hx).1
  change := A.change

theorem self_image : A.IsometricImage A.ambient (OpenPartialHomeomorph.refl X) :=
  fun j => ⟨rfl, fun i x hi hj => A.change i j x hi hj⟩

end PhysicalAtlas

namespace Diamond
open Geometry
local notation "η" => Geometry.minkowski

def mark : Set Vec := {x | x ∈ K ∧ Q x = 0 ∧ 0 < Ω x}

def rel (x y : U) : Prop :=
  dist x.val y.val ≤ y.val 0 - x.val 0 ∧ Ω y.val ≤ Ω x.val

theorem rel_refl (x : U) : rel x x := by simp [rel]

theorem rel_trans (x y z : U) (h : rel x y) (h' : rel y z) : rel x z :=
  ⟨(dist_triangle _ y.val _).trans (by linarith only [h.1,h'.1]),h'.2.trans h.2⟩

theorem compact_pasts : CompactPasts Subtype.val mark rel := by
  constructor
  intro y
  let V := {x | x ∈ K ∧ 0 ≤ Q x}
  let W := {x | x ∈ V ∧ Ω y.val ≤ Ω x}
  have hV : IsCompact V := compact_sublevel K_compact continuousOn_const Q_cont.continuousOn
  have hW : IsCompact W := compact_sublevel hV continuousOn_const Ω_cont.continuousOn
  refine ⟨W,coord 0,hW,?_,(coord 0).continuous.continuousOn,?_,fun _ _ _ h => h.1⟩
  · intro x hx
    have hp := y.property.2.2.2.trans_le hx.2
    rcases hx.1.2.eq_or_lt with h|h
    · exact Or.inr ⟨hx.1.1,h.symm,hp⟩
    exact Or.inl ⟨⟨x,physical hx.1.1 hp h⟩,rfl⟩
  exact fun x h => ⟨⟨U_K x.property,x.property.2.2.1.le⟩,h.2⟩

/-- The endpoint criterion applies to every curve satisfying the future
Minkowski causal displacement inequalities. -/
theorem causal_pair (x y : U) (v : Vec)
    (he : y.val = x.val + v) (hq : 0 ≤ Q v) (ht : 0 ≤ v 0) : rel x y := by
  constructor
  · rw [dist_comm,dist_eq_norm,he,add_sub_cancel_left,Pi.add_apply,add_sub_cancel_left]
    exact Q_norm hq ht
  have hn : η (timeAxis-y.val) v ≤ 0 := by
    rcases ht.eq_or_lt with h|h
    · have hv := Q_norm hq ht
      rw [← h,norm_le_zero_iff] at hv
      simp [hv]
    rw [minkowski_eq_mink]
    apply (mink_strict_pair _ _ _ h).le
    · rw [← minkowski_eq_mink]
      exact neg_pos.mp y.property.2.2.2
    · rw [← minkowski_eq_mink]
      exact neg_nonneg.mp hq
    exact sub_pos.mpr y.property.2.1
  have hx : timeAxis-x.val = (timeAxis-y.val) + v := by rw [he]; abel
  unfold Ω Q
  rw [hx]
  simp only [map_add,add_apply,minkowski_symm v (timeAxis-y.val)]
  linarith only [hn,neg_nonneg.mp hq]

theorem past_endpoints {γ : ℝ → U}
    (h : ∀ s t : ℝ, s ≤ t → t ≤ 0 →
      0 ≤ Q ((γ t).val - (γ s).val) ∧ (γ s).val 0 ≤ (γ t).val 0)
    (hn : ¬ ∃ y, Tendsto γ atBot (𝓝 y)) :
    ∃ b ∈ mark, Tendsto (Subtype.val ∘ γ) atBot (𝓝 b) := by
  apply compact_pasts.endpoint IsEmbedding.subtypeVal _ hn
  intro s t hst ht
  exact causal_pair _ _ _ (add_sub_cancel _ _).symm
    (h _ _ hst ht).1 (sub_nonneg.mpr (h _ _ hst ht).2)

theorem straight_rel (σ : ℝ → U) (hs : A.ambient.Straight σ)
    (a b : ℝ) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 0) : rel (σ a) (σ b) := by
  obtain ⟨j,p,u,hσ,h⟩ := hs
  have he (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 0) : (σ t).val = p + t • u := by
    rw [hσ]
    exact (A.ambient.base j).right_inv (h t ht).1
  have ha' : a ∈ Icc (-1 : ℝ) 0 := ⟨ha,hab.trans hb⟩
  have hb' : b ∈ Icc (-1 : ℝ) 0 := ⟨ha.trans hab,hb⟩
  have ht : (orientedData metric time).timelike (p + a • u) u := (h a ha').2
  have hv : η u u < 0 := by
    have hh : metric.g (p+a • u) u u < 0 := ht.1
    rw [metric_apply] at hh
    exact neg_of_mul_neg_right hh (sq_nonneg _)
  have hu : 0 < u 0 := by
    have hh : metric.g (p+a • u) timeAxis u < 0 := ht.2
    rw [metric_apply,eta_time] at hh
    exact neg_neg_iff_pos.mp (neg_of_mul_neg_right hh (sq_nonneg _))
  have hba := sub_nonneg.mpr hab
  apply causal_pair _ _ ((b-a) • u)
  · rw [he a ha', he b hb',sub_smul]; abel
  · unfold Q
    simp only [map_smul,smul_apply,smul_eq_mul]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hba
      (mul_nonpos_of_nonneg_of_nonpos hba hv.le))
  exact mul_nonneg hba hu.le

theorem marked_past : A.ambient.PastEndpoints Subtype.val mark :=
  compact_pasts.pastEndpoints IsEmbedding.subtypeVal rel_refl rel_trans straight_rel

theorem self_collar : Ambient.Collared Subtype.val mark
    (OpenPartialHomeomorph.refl U).target :=
  fun _ _ => ⟨univ,univ_mem,subset_univ _⟩

end Diamond
end Vacuum.Global
