module

public import Vacuum.Flow.Sample

/-!
# Identifying derivatives on closed charts

The calculated representative only has to agree on the interior.
Both maps are differentiated in the ambient space. Density of the
interior is indispensable to identify all those derivatives.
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

variable {p q : X → E} {P Q : ι → X → E} {T : Set X}

omit [NormedSpace ℝ X] [NormedSpace ℝ E] in
theorem dense_eq (hs : S ⊆ closure (interior S)) (hp : ContinuousOn p S)
    (hq : ContinuousOn q S) (h : EqOn p q (interior S)) : EqOn p q S := by
  intro x hx
  have := mem_closure_iff_nhdsWithin_neBot.mp (hs hx)
  have he : p =ᶠ[𝓝[interior S] x] q := eventually_mem_nhdsWithin.mono fun _ hy => h hy
  exact tendsto_nhds_unique ((hp x hx).mono interior_subset).tendsto
    (((hq x hx).mono interior_subset).tendsto.congr' he.symm)

theorem dense_values (h : Data l S n P p)
    (hs : S ⊆ closure (interior S)) (hq : ∀ x ∈ S, ContDiffAt ℝ n q x)
    (hQ : ∀ᶠ i in l, ∀ x ∈ S, ContDiffAt ℝ n (Q i) x)
    (he : EqOn p q (interior S)) (hi : ∀ᶠ i in l, EqOn (P i) (Q i) (interior S)) :
    Data l S 0 Q q := by
  have hu : ContinuousOn q S := fun _ hx => (hq _ hx).continuousAt.continuousWithinAt
  have hv : ∀ᶠ i in l, ContinuousOn (Q i) S :=
    hQ.mono fun _ hh _ hx => (hh _ hx).continuousAt.continuousWithinAt
  obtain ⟨ha,hb,hc⟩ := h.values
  refine Data.of_continuous hu hv ((hc.congr_right (dense_eq hs ha hu he)).congr ?_)
  filter_upwards [hb,hv,hi] with i hp' hq' he'
  exact dense_eq hs hp' hq' he'


theorem transfer_step (hq : ∀ x ∈ S, ContDiffAt ℝ (n+1:ℕ) q x) (he : EqOn p q (interior S)) :
    Active 0 0 S (fun _ => q) ∧ (∀ x ∈ S, ContDiffAt ℝ n (seed q) x) ∧
    EqOn (seed p) (seed q) (interior S) := by
  simp only [Nat.cast_succ] at hq
  refine ⟨fun _ _ _ hx => ((hq _ hx).eventually (by simp)).mono
    fun _ hu => hu.differentiableAt (by simp),
    fun _ hx => ((hq _ hx).of_le (by simp)).prodMk ((hq _ hx).fderiv_right le_rfl),?_⟩
  intro x hx
  have hh : p =ᶠ[𝓝 x] q := (isOpen_interior.eventually_mem hx).mono fun _ hy => he hy
  exact Prod.ext (he hx) hh.fderiv_eq

theorem transfer (h : Data l S n P p)
    (hs : S ⊆ closure (interior S)) (hq : ∀ x ∈ S, ContDiffAt ℝ n q x)
    (hQ : ∀ᶠ i in l, ∀ x ∈ S, ContDiffAt ℝ n (Q i) x)
    (he : EqOn p q (interior S)) (hi : ∀ᶠ i in l, EqOn (P i) (Q i) (interior S)) :
    Data l S n Q q := by
  induction n generalizing E with
  | zero => exact h.dense_values hs hq hQ he hi
  | succ n ih =>
    have hd := transfer_step hq he
    have hD := (hQ.and hi).mono fun _ hx => transfer_step hx.1 hx.2
    exact Jets.succ.mpr ⟨(h.dense_values hs hq hQ he hi).base,
      hd.1,hD.mono fun _ hv => hv.1,ih h.next hd.2.1 (hD.mono fun _ hv => hv.2.1)
        hd.2.2 (hD.mono fun _ hv => hv.2.2)⟩


theorem joint_values (h : Data l S n P p) (k : Data l T n P p) (hs : IsClosed S) (ht : IsClosed T) :
    Data l (S ∪ T) 0 P p := by
  obtain ⟨ha,hb,hc⟩ := h.values
  obtain ⟨hd,he,hf⟩ := k.values
  refine Data.of_continuous (ha.union_of_isClosed hd hs ht)
    ((hb.and he).mono fun _ hh => hh.1.union_of_isClosed hh.2 hs ht) ?_
  intro u hu
  filter_upwards [hc u hu,hf u hu] with i h1 h2 x hx
  exact hx.elim (h1 x) (h2 x)

theorem unite (h : Data l S n P p) (k : Data l T n P p) (hs : IsClosed S) (ht : IsClosed T) :
    Data l (S ∪ T) n P p := by
  induction n generalizing E with
  | zero => exact h.joint_values k hs ht
  | succ n ih =>
    have hh := Jets.succ.mp h
    have hk := Jets.succ.mp k
    exact Jets.succ.mpr ⟨(h.joint_values k hs ht).base,fun t ht x hx =>
      hx.elim (hh.2.1 t ht x) (hk.2.1 t ht x),
      (hh.2.2.1.and hk.2.2.1).mono fun _ hd t ht x hx => hx.elim (hd.1 t ht x) (hd.2 t ht x),
      ih h.next k.next⟩

end Data
end Vacuum.Flow
