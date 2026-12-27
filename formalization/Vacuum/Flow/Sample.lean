module

public import Vacuum.Flow.Slide

/-!
# Sampling an ambient field in a moving chart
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

namespace Data
variable {p q : X → E} {P Q : ι → X → E} {r : Y → X} {R : ι → Y → X}
  {m : X → V} {M : ι → X → V}

theorem range (h : Data l U n R r) (hu : IsCompact U) (hm : MapsTo r U (interior S)) :
    ∀ᶠ i in l, MapsTo (R i) U S := by
  obtain ⟨δ,hδ,hd⟩ := (hu.image_of_continuousOn h.values.1).exists_thickening_subset_open
    isOpen_interior hm.image_subset
  filter_upwards [tendstoUniformlyOn_iff.mp h.values.2.2 _ hδ] with i hi y hy
  exact interior_subset (hd (mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hy,
    (dist_comm _ _).trans_lt (hi _ hy)⟩))

theorem through (h : Data l S n P p) (k : Data l U n R r) (hs : IsCompact S)
    (hu : IsCompact U) (hm : MapsTo r U (interior S)) :
    Data l U n (fun i => P i ∘ R i) (p ∘ r) :=
  Jets.substitute (R := fun i _ => R i) (r := fun _ => r) h k hs hu (fun _ _ => hm.mono_right interior_subset)
    ((k.range hu hm).mono fun _ hi _ _ => hi)

theorem fixed (h : Data l S n P p) (hs : IsCompact S)
    (hu : IsCompact U) (hm : MapsTo r U S) (hr : ∀ y ∈ U, ContDiffAt ℝ n r y) :
    Data l U n (fun i => P i ∘ r) (p ∘ r) :=
  Jets.substitute (R := fun _ _ => r) (r := fun _ => r) h (Data.static hr) hs hu (fun _ _ => hm) (Eventually.of_forall fun _ _ _ => hm)


theorem both (h : Data l S n P p) (k : Data l S n M m) (hs : IsCompact S) :
    Data l S n (fun i x => (P i x,M i x)) (fun x => (p x,m x)) := Jets.pair h k hs

theorem project {φ : E → V} (h : Data l S n P p) (hs : IsCompact S)
    (hk : ∀ x ∈ S, ContDiffAt ℝ n φ (p x)) :
    Data l S n (fun i => φ ∘ P i) (φ ∘ p) :=
  Jets.smooth (φ := φ) h hs fun _ hz => hk _ hz.2

theorem thin (h : Data l S (n+1) P p) (hs : IsCompact S) : Data l S n P p :=
  Jets.prev h hs

theorem germs (h : Data l S n P p) (hp : ∀ x ∈ S, p =ᶠ[𝓝 x] q)
    (hi : ∀ᶠ i in l, ∀ x ∈ S, P i =ᶠ[𝓝 x] Q i) : Data l S n Q q :=
  Jets.congr h (fun _ _ => hp) (hi.mono fun _ hh _ _ => hh)

end Data
end Vacuum.Flow
