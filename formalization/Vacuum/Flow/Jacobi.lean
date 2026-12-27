module

public import Vacuum.Flow.Kinetic

/-!
# Two continuous derivatives of the angular Jacobi field

The projection of a variation of position has velocity the same
projection of the variation of velocity. This uses one more state
derivative and no time derivative of the force.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow

universe u
variable {ι : Type*} {l : Filter ι} {X Y E V : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} {S : Set X} {U : Set Y}
    {F G : ι → ℝ → X → E} {f g : ℝ → X → E} {n : ℕ}


variable {K L : Set X} {S : Set E} {f : ℝ → E → E} {F : ι → ℝ → E → E}
  {p : X → E} {P : ι → X → E} {y : ℝ → X → E} {Z : ι → ℝ → X → E}

variable {T : Set (ℝ × X)} {J V₀ : E →L[ℝ] V}

def angular (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : E →L[ℝ] V) : (E × (X →L[ℝ] E)) →L[ℝ] (X →L[ℝ] V) :=
  ((ContinuousLinearMap.compL ℝ X E V) J).comp (ContinuousLinearMap.snd ℝ E (X →L[ℝ] E))

theorem Field.angular (h : Field a b S f)
    (hj : ∀ t ∈ Icc a b, ∀ r, J (f t r) = V₀ r) {U : Set (X →L[ℝ] E)} :
    Position a b (S ×ˢ U) (tangent X f) (Flow.angular X J) (Flow.angular X V₀) := by
  intro t ht w hw
  have hd := J.hasFDerivAt.comp w.1 (h.diff _ ht _ hw.1).hasFDerivAt
  rw [show J ∘ f t = V₀ from funext (hj _ ht)] at hd
  change J.comp ((fderiv ℝ (f t) w.1).comp w.2) = V₀.comp w.2
  rw [← ContinuousLinearMap.comp_assoc,hd.unique V₀.hasFDerivAt]

def angularRow (J : E →L[ℝ] V) (y : ℝ → X → E) (z : ℝ × X) :=
  J.comp (fderiv ℝ (y z.1) z.2)


theorem Bunch.jacobi [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    (h : Bunch a b K S f p y) (hab : a ≤ b) (hc : IsCompact S) (hs : Convex ℝ S)
    (hK : IsCompact K) (hf : Jets l a b S (n+3+1) F f) (hp : Data l K (n+3) P p)
    (hz : ∀ᶠ i in l, Bunch a b K S (F i) (P i) (Z i))
    (ht : IsCompact T) (hi : T ⊆ interior (strip a b K))
    (hj : ∀ t ∈ Icc a b, ∀ r, J (f t r) = V₀ r)
    (h' : ∀ᶠ i in l, ∀ t ∈ Icc a b, ∀ r, J (F i t r) = V₀ r) :
    Data l T 2 (fun i => angularRow J (Z i)) (angularRow J y) := by
  obtain ⟨L,hL,hLK,hTL⟩ := angular_margin ht hi
  obtain ⟨R,hr,hv,ha,hA⟩ := h.variations hab hc hs hK hLK hf.fields hp hz
  exact ha.twice hab hr hv hL (hf.tangent hc R) (hp.next.mono (hLK.trans interior_subset))
    hA ht hTL (hf.fields.ref.angular hj)
    ((hf.fields.app.and h').mono fun _ hb => hb.1.angular hb.2)

end Vacuum.Flow
