module

public import Vacuum.Flow.Distance
public import Vacuum.Flow.Jacobi

/-!
# The optical cut and its screen map

These Jacobi fields vary the label with the optical time held
fixed. Their joint two-jet does not require a normal derivative
of the connection.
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

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {T : Set (ℝ × X)}

def slice (Z : ℝ → X → Phase Y) (z : ℝ × X) := (z.1,(Z z.1 z.2).1.1)

def screen (e : (ℝ × Y) ≃L[ℝ] E) (Z : ℝ → X → Phase Y) (z : ℝ × X) :=
  (e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ Y)).comp (angularRow project Z z)

def speedRow : Phase Y →L[ℝ] Y :=
  (ContinuousLinearMap.fst ℝ Y ℝ).comp (ContinuousLinearMap.snd ℝ (Y × ℝ) (Y × ℝ))

theorem Crossing.slice (h : Crossing (n+3) l a b K R e u₀ δ G Γ P p A Z)
    (hab : a ≤ b) (hc : IsCompact R) (hs : Convex ℝ R) (hk : IsCompact K)
    (hm : MapsTo project R S) (hG : Jets l a b S (n+3+1) G Γ)
    (hp : Data l K (n+3) P p) (ht : IsCompact T) (hi : T ⊆ interior (strip a b K)) :
    Data l T 2 (fun i => slice (A i)) (slice Z) := by
  have hF := hG.map hc hm (law_smooth e δ _)
  have hj := h.ref.twice (J := project) (V₀ := speedRow) hab hc hs hk hF hp
    h.app ht hi (fun _ _ _ _ => rfl) (Eventually.of_forall fun _ _ _ _ _ => rfl)
  let φ := fun z : (ℝ × X) × Y => (z.1.1,z.2)
  exact hj.map (H := ContinuousLinearMap.id ℝ (ℝ × X)) (φ := φ)
    ht (fun _ hz => hz) (contDiff_fst.fst.prodMk contDiff_snd)

theorem Crossing.screen (h : Crossing (n+3) l a b K R e u₀ δ G Γ P p A Z)
    (hab : a ≤ b) (hc : IsCompact R) (hs : Convex ℝ R) (hk : IsCompact K)
    (hm : MapsTo project R S) (hG : Jets l a b S (n+3+1) G Γ)
    (hp : Data l K (n+3) P p) (ht : IsCompact T) (hi : T ⊆ interior (strip a b K)) :
    Data l T 2 (fun i => screen e (A i)) (screen e Z) := by
  have hF := hG.map hc hm (law_smooth e δ _)
  have hj := h.ref.jacobi (J := project) (V₀ := speedRow) hab hc hs hk hF hp
    h.app ht hi (fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ _ => rfl)
  let L := e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ Y)
  exact hj.post ht (((ContinuousLinearMap.compL ℝ X Y E) L).contDiff)

end Vacuum.Flow.Optical
