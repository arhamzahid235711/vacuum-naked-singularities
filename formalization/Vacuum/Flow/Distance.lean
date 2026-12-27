module

public import Vacuum.Flow.Admissible

/-!
# Joint estimates for the true affine distance

The two projections select distance and its rate from the solved
phase. They have no dependence on the connection or on the amplitude.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow.Optical

variable {Y E : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : (ℝ × Y) ≃L[ℝ] E} {δ a b u₀ t : ℝ}
    {Γ : ℝ → Y → Symbol E} {y : ℝ → Phase Y}

variable {ι : Type*} {l : Filter ι} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {S : Set Y} {R : Set (Phase Y)} {Z : ℝ → X → Phase Y}
  {A : ι → ℝ → X → Phase Y} {p : X → Phase Y} {P : ι → X → Phase Y}
  {G : ι → ℝ → Y → Symbol E} {n : ℕ}

def distance : Phase Y →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ Y ℝ).comp (ContinuousLinearMap.fst ℝ (Y × ℝ) (Y × ℝ))

def slope : Phase Y →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ Y ℝ).comp (ContinuousLinearMap.snd ℝ (Y × ℝ) (Y × ℝ))

def clock (Z : ℝ → X → Phase Y) (z : ℝ × X) := (Z z.1 z.2).1.2

def rescale (α β s : ℝ) := (s-α)/(β-α)

theorem position (a b : ℝ) (R : Set (Phase Y)) :
    Position a b R (equation e δ Γ) distance slope := fun _ _ _ _ => rfl

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem Crossing.distance (h : Crossing (n+2) l a b K R e u₀ δ G Γ P p A Z)
    (hab : a ≤ b) (hc : IsCompact R) (hs : Convex ℝ R) (hk : IsCompact K)
    (hm : MapsTo project R S) (hG : Jets l a b S (n+2+1) G Γ)
    (hp : Data l K (n+2) P p) {T : Set (ℝ × X)}
    (ht : IsCompact T) (hi : T ⊆ interior (strip a b K)) :
    Data l T 2 (fun i => clock (A i)) (clock Z) :=
  h.ref.twice hab hc hs hk (hG.map hc hm (law_smooth e δ _)) hp h.app ht hi
    (position _ _ _) (Eventually.of_forall fun _ => position _ _ _)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem radial {α β : ℝ} (hab : α < β)
    {z : ℝ × X} (hz : z ∈ interior (strip a b K))
    (ha : ∀ x ∈ K, Affine Γ e u₀ δ a b (fun t => Z t x))
    (hd : DifferentiableAt ℝ (rescale α β ∘ clock Z) z) :
    fderiv ℝ (rescale α β ∘ clock Z) z (1,0) = (Z z.1 z.2).2.2 / (β-α) ∧
      0 < fderiv ℝ (rescale α β ∘ clock Z) z (1,0) := by
  have hm := interior_subset hz
  have hj := ha z.2 hm.2 z.1 hm.1
  rw [strip,interior_prod_eq] at hz
  have hu : HasDerivAt (fun t => (t,z.2)) ((1:ℝ), (0:X)) z.1 :=
    (hasDerivAt_id' z.1).prodMk (hasDerivAt_const _ _)
  have hx := hd.hasFDerivAt.comp_hasDerivAt z.1 hu
  have he := hx.unique (((hj.2.1.hasDerivAt
    (mem_interior_iff_mem_nhds.mp hz.1)).sub_const α).div_const (β-α))
  exact ⟨he,he.symm ▸ div_pos hj.1 (sub_pos.mpr hab)⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem margin {α β : ℝ} (hab : α < β)
    {L : Set X} (he : ∀ x ∈ L, (Z 0 x).1.2 < α ∧ β < (Z 1 x).1.2) :
    ∀ x ∈ L, (rescale α β ∘ clock Z) (0,x) < 0 ∧
      1 < (rescale α β ∘ clock Z) (1,x) := by
  intro x hx
  exact ⟨div_neg_of_neg_of_pos (sub_neg.mpr (he _ hx).1) (sub_pos.mpr hab),
    (one_lt_div (sub_pos.mpr hab)).mpr (sub_lt_sub_right (he _ hx).2 _)⟩

theorem Crossing.stable (h : Crossing (n+2) l a b K R e u₀ δ G Γ P p A Z)
    (hab : a ≤ b) (hc : IsCompact R) (hs : Convex ℝ R) (hk : IsCompact K)
    (hm : MapsTo project R S) (hG : Jets l a b S (n+2+1) G Γ)
    (hp : Data l K (n+2) P p) {L : Set X}
    (hl : IsCompact L) (hv : Convex ℝ L)
    (ht : Band.cylinder L ⊆ interior (strip a b K))
    {α β : ℝ} (hw : α < β) (he : ∀ x ∈ L, (Z 0 x).1.2 < α ∧ β < (Z 1 x).1.2) :
    ∃ m M, Clock.Stable l L m M (fun i => rescale α β ∘ clock (A i))
      (rescale α β ∘ clock Z) := by
  obtain ⟨T,hT,hi,hi'⟩ := exists_compact_between (isCompact_Icc.prod hl) isOpen_interior ht
  have hu := h.distance hab hc hs hk hm hG hp hT hi'
  have hd := hu.post hT (φ := rescale α β) (by unfold rescale; fun_prop)
  refine admissible hl hv hT hi hd (margin hw he) ?_
  exact fun _ hz => (radial hw (ht hz) h.affine (hd.diff.1 _ (interior_subset (hi hz)))).2

end Vacuum.Flow.Optical
