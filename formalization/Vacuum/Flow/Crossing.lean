module

public import Vacuum.Flow.Slope

/-!
# Decreasing-optical-time crossing of the whole band

Each perturbed trajectory solves its own equation. Both the time
interval and slope threshold are fixed before taking an angular
subpatch. The derivative loss is in state variables only.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow.Optical

universe u

variable {Y E : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : (ℝ × Y) ≃L[ℝ] E} {δ a b u₀ t : ℝ}
    {Γ : ℝ → Y → Symbol E} {y : ℝ → Phase Y}

variable {ι : Type*} {l : Filter ι} {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {S : Set Y} {R : Set (Phase Y)} {Z : ℝ → X → Phase Y}
  {A : ι → ℝ → X → Phase Y} {p : X → Phase Y} {P : ι → X → Phase Y}
  {G : ι → ℝ → Y → Symbol E} {n : ℕ}

def Affine (Γ : ℝ → Y → Symbol E) (e : (ℝ × Y) ≃L[ℝ] E) (u₀ δ a b : ℝ)
    (y : ℝ → Phase Y) : Prop :=
  ∀ t ∈ Icc a b, 0 < (y t).2.2 ∧
    HasDerivWithinAt (fun t => (y t).1.2) (y t).2.2 (Icc a b) t ∧
    HasDerivWithinAt (fun t => path e u₀ δ t (y t))
      ((y t).2.2 • affineTangent e δ (y t)) (Icc a b) t ∧
    HasDerivWithinAt (fun t => affineTangent e δ (y t))
      (-Γ t (y t).1.1 (velocity e δ (y t)) (affineTangent e δ (y t))) (Icc a b) t

theorem affine (h : Solves (equation e δ Γ) a b y) (hd : 0 < δ)
    (hu : ∀ t ∈ Icc a b, 0 < (y t).2.2) : Affine Γ e u₀ δ a b y := by
  intro t ht
  refine ⟨hu _ ht,clock_derivative h ht,?_,parallel h hd ht (hu _ ht).ne'⟩
  rw [affineTangent,smul_inv_smul₀ (hu _ ht).ne']
  exact path_derivative h ht u₀

structure Crossing (n : ℕ) (l : Filter ι) (a b : ℝ) (K : Set X) (R : Set (Phase Y))
    (e : (ℝ × Y) ≃L[ℝ] E) (u₀ δ : ℝ) (G : ι → ℝ → Y → Symbol E)
    (Γ : ℝ → Y → Symbol E) (P : ι → X → Phase Y) (p : X → Phase Y)
    (A : ι → ℝ → X → Phase Y) (Z : ℝ → X → Phase Y) : Prop where
  ref : Bunch a b K R (equation e δ Γ) p Z
  app : ∀ᶠ i in l, Bunch a b K R (equation e δ (G i)) (P i) (A i)
  affine : ∀ x ∈ K, Affine Γ e u₀ δ a b (fun t => Z t x)
  affine_app : ∀ᶠ i in l, ∀ x ∈ K, Affine (G i) e u₀ δ a b (fun t => A i t x)
  lower : ∃ m : ℝ, 0 < m ∧ (∀ t ∈ Icc a b, ∀ x ∈ K, m ≤ (Z t x).2.2) ∧
    ∀ᶠ i in l, ∀ t ∈ Icc a b, ∀ x ∈ K, m ≤ (A i t x).2.2
  full : Base l a b K A Z
  angular : ∀ L : Set X, IsCompact L → L ⊆ interior K → Jets l a b L n A Z

theorem crossing [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (u₀ : ℝ) (hd : 0 < δ) (hab : a ≤ b) (hK : IsCompact K)
    (hc : IsCompact R) (hs : Convex ℝ R) (hm : MapsTo project R S)
    (hG : Jets l a b S (n+1) G Γ) (hp : Data l K n P p)
    (h : Bunch a b K R (equation e δ Γ) p Z)
    (h0 : ∀ x ∈ K, 0 < (p x).2.2)
    (hin : MapsTo (Function.uncurry Z) (strip a b K) (interior R)) :
    ∃ A, Crossing n l a b K R e u₀ δ G Γ P p A Z := by
  have hf := hG.map hc hm (law_smooth e δ _)
  obtain ⟨A,hA,hj⟩ := hf.solve hp h hab hc hs hK hin
  have hu := h.base hab hc hs hf.fields hp hA
  have hL := joint_lower h hG.base.ref hm h0 hK hu
  refine ⟨A,h,hA,?_,?_,hL,hu,hj⟩
  · obtain ⟨m,hpos,ht,_⟩ := hL
    exact fun x hx => affine (h.solution _ hx) hd (fun t h => hpos.trans_le (ht t h x hx))
  · obtain ⟨m,hpos,_,ht⟩ := hL
    filter_upwards [ht,hA] with i hi hw x hx
    exact affine (hw.solution _ hx) hd (fun t h => hpos.trans_le (hi t h x hx))

end Vacuum.Flow.Optical
