module

public import Vacuum.Global.MarkedStrip

/-!
# Synchronous chart geometry on an open neighborhood of the cone

Only local Lipschitz regularity is requested of the spatial metric
in the comparison chart. All constants can depend on the finite
portion of the cone under consideration.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal RealInnerProductSpace
namespace Vacuum.Global.Cone.Marked

variable {X I B E : Type*} [TopologicalSpace X] [TopologicalSpace B]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : X → B}

structure Synchronous (P : Marked a E) (M : Ambient X I) where
  G : B → Form E
  W : Set (Half E)
  opened : IsOpen W
  initial : ∀ x, toCone x ∈ W
  inside : W ⊆ P.chart.source
  regular : LocallyLipschitzOn W (G ∘ P.chart)
  positive : ∀ q ∈ P.chart '' W, ∀ v, v ≠ 0 → 0 < G q v v
  symmetric : ∀ q ∈ P.chart '' W, ∀ v w, G q v w = G q w v
  radius : ∀ x v, G (P.chart (toCone x)) x v = ⟪x,v⟫
  vertex : ∀ v, G (P.chart (toCone 0)) v v = ‖v‖^2
  metric : ∀ u, a u ∈ P.chart '' W → ∀ i, u ∈ (M.base i).source →
    ∃ (T : R4 →L[ℝ] ℝ) (Y : R4 →L[ℝ] E) (e : R4),
      HasFDerivAt (P.t ∘ a ∘ (M.base i).symm) T (M.base i u) ∧
      HasFDerivAt (P.x ∘ a ∘ (M.base i).symm) Y (M.base i u) ∧
      (M.data i).timelike (M.base i u) e ∧
      (∀ v, T v = -(M.data i).g (M.base i u) e v) ∧
      ∀ v, (M.data i).g (M.base i u) v v = -(T v)^2 + G (a u) (Y v) (Y v)

variable {M : Ambient X I} {P : Marked a E}

omit [InnerProductSpace ℝ E] in
theorem zero_time {q : B} (hq : q ∈ P.chart.target) (ht : P.t q = ‖P.x q‖) :
    P.chart (toCone (P.x q)) = q := by
  have hz : P.τ q = 0 := add_eq_left.mp ht
  have he : P.chart.symm q = toCone (P.x q) := Prod.ext (NNReal.eq hz) rfl
  rw [← he]
  exact P.chart.right_inv hq

omit [InnerProductSpace ℝ E] in
theorem block_inverse {R h : ℝ} (hs : block R h ⊆ P.chart.source) :
    MapsTo P.chart.symm (P.crop R h) (block R h) := by
  rintro _ ⟨z,hz,rfl⟩
  rwa [P.chart.left_inv (hs hz)]

omit [InnerProductSpace ℝ E] in
theorem elapsed (q : B) : dist (toCone (P.x q)) (P.chart.symm q) = P.τ q := by
  rw [Prod.dist_eq]
  change max (dist (0:ℝ≥0) (P.chart.symm q).1) (dist (P.x q) (P.x q)) = P.τ q
  rw [dist_comm,NNReal.dist_eq,NNReal.coe_zero,sub_zero,abs_of_nonneg (NNReal.coe_nonneg _),
    dist_self,max_eq_left (NNReal.coe_nonneg _)]
  rfl

namespace Synchronous
variable [ProperSpace E] (H : P.Synchronous M)
include H

theorem spatial {R h : ℝ} {p : E} (hs : block R h ⊆ H.W) (hp : ‖p‖ < R) (hh : 0 < h) :
    ∃ C, (P.strip (hs.trans H.inside) hp hh).Spatial H.G C := by
  obtain ⟨C,hC⟩ := (H.regular.mono hs).exists_lipschitzOnWith_of_compact
    (compact_block _ _)
  have h₁ := hs.trans H.inside
  have hi : P.crop R h ⊆ P.chart '' H.W := image_mono hs
  have ht := P.target h₁
  have hb := block_inverse h₁
  refine ⟨C,?_,fun q hq => H.positive q (hi hq),fun q hq => H.symmetric q (hi hq),
    ?_,?_,C.coe_nonneg,?_⟩
  · have he : ContinuousOn H.G (P.crop R h) := by
      apply (hC.continuousOn.comp (P.chart.symm.continuousOn.mono ht) hb).congr
      intro q hq
      simp only [Function.comp_apply,P.chart.right_inv (ht hq)]
    exact he
  · intro q hq hq' v
    have he := H.radius (P.x q) v
    rwa [zero_time (ht hq) hq'] at he
  · intro q hq hq' v
    have he : P.x q = 0 :=
      norm_eq_zero.mp (le_antisymm ((P.nonneg q).trans_eq hq') (norm_nonneg _))
    have ht' := zero_time (ht hq) (hq'.trans (norm_eq_zero.mpr he).symm)
    rw [he] at ht'
    exact ht' ▸ H.vertex v
  intro q hq
  have hf := P.foot h₁ hq
  have hx : P.x (P.chart (toCone (P.x q))) = P.x q := P.x_at (P.cone _)
  refine ⟨_,hf,(P.marked _).trans (congrArg norm hx).symm,hx,?_⟩
  have hl := hC.dist_le_mul _ (hb hf) _ (hb hq)
  rw [Function.comp_apply,Function.comp_apply,P.chart.right_inv (ht hf),
    P.chart.right_inv (ht hq),P.chart.left_inv (P.cone _),elapsed,dist_eq_norm] at hl
  change ‖_‖ ≤ (C:ℝ)*(P.t q-‖P.x q‖)
  rwa [t,add_sub_cancel_left]

theorem boxes : M.HasBoxes a P.mark := by
  rintro _ ⟨p,rfl⟩
  obtain ⟨h,hh,hs⟩ := block_inside H.opened (‖p‖+1) (fun _ _ => H.initial _)
  have hp : ‖p‖ < ‖p‖+1 := by linarith
  obtain ⟨C,hC⟩ := H.spatial hs hp hh
  exact hC.box (M := M) fun u hu => H.metric u (image_mono hs hu)

end Synchronous
end Vacuum.Global.Cone.Marked
