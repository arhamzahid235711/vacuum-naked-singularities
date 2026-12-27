module

public import Vacuum.Flow.Push

/-!
# Lifting one angular derivative

The state enlarges by a linear map out of the angular parameter
space. The compact state set enlarges by a closed ball of radius
controlled by the Lipschitz budget and the initial jet.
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

def tangent (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (f : ℝ → E → E)
    (t : ℝ) (p : E × (X →L[ℝ] E)) := (f t p.1,(D f t p.1).comp p.2)

def seed (p : X → E) (x : X) := (p x,fderiv ℝ p x)

variable {S : Set E} {f : ℝ → E → E} {F : ι → ℝ → E → E}

theorem Jets.tangent [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    (h : Jets l a b S (n+1) F f) (hs : IsCompact S) (R : ℝ) :
    Jets l a b (S ×ˢ closedBall (0 : X →L[ℝ] E) R) n
      (fun i => tangent X (F i)) (tangent X f) := by
  let H := ContinuousLinearMap.fst ℝ E (X →L[ℝ] E)
  let φ := fun z : (E × (X →L[ℝ] E)) × E × (E →L[ℝ] E) =>
    (z.2.1,z.2.2.comp z.1.2)
  have hc : ContDiff ℝ n φ :=
    contDiff_snd.fst.prodMk (contDiff_snd.snd.clm_comp contDiff_fst.snd)
  exact h.lower.map (hs.prod (isCompact_closedBall _ _)) (H := H)
    (fun _ hz => hz.1) hc

variable {M R : ℝ}

theorem variation.norm {A : ℝ → E →L[ℝ] E} {v : ℝ → X →L[ℝ] E}
    (h : variation A v a b) (hM : 0 ≤ M) (hA : ∀ t ∈ Icc a b, ‖A t‖ ≤ M)
    (hR : 0 ≤ R) (hi : ‖v a‖ ≤ R) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖v t‖ ≤ factor M (b-a) * R := by
  have hh : ∀ s ∈ Ico a b, ‖(A s).comp (v s)‖ ≤ M * ‖v s‖ + R := by
    intro s hs
    exact ((A s).opNorm_comp_le _).trans
      ((mul_le_mul_of_nonneg_right (hA _ (Ico_subset_Icc_self hs)) (norm_nonneg _)
        ).trans (le_add_of_nonneg_right hR))
  have hu := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun _ ht => (h _ ht).continuousWithinAt) (right h) hi hh t ht
  exact (hu.trans (gronwallBound_mono hR hR hM (sub_le_sub ht.2 le_rfl)
    )).trans_eq (factor_eq _ _ _)

variable {K L : Set X} {p : X → E} {y : ℝ → X → E}

theorem Bunch.first_active [CompleteSpace E] (h : Bunch a b K S f p y)
    (hab : a ≤ b) (hf : Field a b S f) (hs : IsCompact S) (hv : Convex ℝ S)
    (hl : L ⊆ interior K) (hp : ∀ x ∈ K, DifferentiableAt ℝ p x) :
    Active a b L y := by
  intro t ht x hx
  filter_upwards [isOpen_interior.mem_nhds (hl hx)] with z hz
  exact (h.differentiate hab hf hs hv hz (hp _ (interior_subset hz)).hasFDerivAt).1 _ ht

theorem Bunch.lift [CompleteSpace E] (h : Bunch a b K S f p y)
    (hab : a ≤ b) (hf : Field a b S f) (hs : IsCompact S) (hv : Convex ℝ S)
    (hl : L ⊆ interior K) (hp : ∀ x ∈ K, DifferentiableAt ℝ p x)
    (hM : 0 ≤ M) (hD : ∀ z ∈ strip a b S, ‖Function.uncurry (D f) z‖ ≤ M)
    (hR : 0 ≤ R) (hP : ∀ x ∈ K, ‖fderiv ℝ p x‖ ≤ R) :
    Bunch a b L (S ×ˢ closedBall (0 : X →L[ℝ] E) (factor M (b-a)*R))
      (tangent X f) (seed p) (first y) := by
  have hi (x : X) (hx : x ∈ L) := h.differentiate hab hf hs hv (hl hx)
    (hp _ (interior_subset (hl hx))).hasFDerivAt
  constructor
  · exact fun x hx => Prod.ext (h.initial _ (interior_subset (hl hx))) (hi x hx).2.1
  · intro x hx t ht
    exact (h.solution _ (interior_subset (hl hx)) t ht).prodMk ((hi x hx).2.2 t ht)
  intro z hz
  have hx := interior_subset (hl hz.2)
  refine ⟨h.mem hz.1 hx,?_⟩
  rw [mem_closedBall,dist_zero_right]
  apply (hi z.2 hz.2).2.2.norm hM _ hR _ hz.1
  · exact fun s ht => hD (s,y s z.2) ⟨ht,h.mem ht hx⟩
  · rw [(hi z.2 hz.2).2.1]
    exact hP _ hx

end Vacuum.Flow
