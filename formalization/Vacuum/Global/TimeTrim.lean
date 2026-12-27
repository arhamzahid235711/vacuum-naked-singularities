module

public import Vacuum.Global.NullBarrier

/-!
# Removing the vertex from slab estimates

Every future null geodesic starts strictly above the vertex time.
Compactified slab estimates on each positive time trim suffice. There
is no need for a smooth defining function at the vertex itself.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.PhysicalAtlas
variable {X P I : Type*} [TopologicalSpace X] [TopologicalSpace P]
    (A : PhysicalAtlas X P I)

/-- A criterion for the final interval of a hypothetical finite
affine lifetime, to be proved from geometric slab data. -/
def NoTailExit (U : Set X) : Prop :=
  ∀ b > 0, ∀ f, A.Null (f 0) → A.Geodesic (Ico 0 b) f →
    (∀ᶠ t in 𝓝[<] b, A.π (f t) ∈ U) → ¬ EscapesAt f b

/-- The strictly increasing clock has a lower reference value m₀.
For every higher time the corresponding compact regular part admits
a finite slab cover with this clock. -/
structure Trim (U : Set X) where
  T : X → ℝ
  m₀ : ℝ
  above : ∀ x ∈ U, m₀ < T x
  cover : ∀ s > m₀, ∃ L : Slab A, L.T = T ∧ ∀ x ∈ U, s ≤ T x → L.covers x

variable {A} {U V : Set X}

theorem NoTailExit.mono (h : A.NoTailExit U) (hs : V ⊆ U) : A.NoTailExit V :=
  fun _ hb _ hn hg ht => h _ hb _ hn hg (ht.mono (fun _ h' => hs h'))

theorem Slab.no_tail_exit [T2Space P] (L : Slab A) (hL : ∀ x ∈ U, L.covers x) :
    A.NoTailExit U :=
  fun _ hb _ hn hg ht => L.no_escape hb hn hg (ht.mono (fun _ hx => hL _ hx))

namespace Trim
variable (R : A.Trim U) {f : ℝ → P} {b t : ℝ}

theorem clock (hf : A.Geodesic (Ico 0 b) f) (ht : t ∈ Ioo 0 b)
    (hn : A.Null (f t)) (hm : A.π (f t) ∈ U) :
    DifferentiableAt ℝ (R.T ∘ A.π ∘ f) t ∧ 0 < deriv (R.T ∘ A.π ∘ f) t := by
  obtain ⟨L,hL,hcov⟩ := R.cover _ (R.above _ hm)
  obtain ⟨c,hc,he⟩ := hcov _ hm le_rfl
  obtain ⟨_,_,hctrl⟩ := L.controls
  have h := (he.estimates (hctrl c hc) hf (Ico_mem_nhds ht.1 ht.2) hn).1
  rw [hL] at h
  exact ⟨h.time.differentiableAt,h.forward⟩

include R in
theorem no_tail_exit [T2Space P] : A.NoTailExit U := by
  intro b hb f hn hf hu
  obtain ⟨a,hab,hsub⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (inter_mem (Ioo_mem_nhdsLT hb) hu)
  let T := R.T ∘ A.π ∘ f
  have hd (t : ℝ) (ht : t ∈ Ico a b) : DifferentiableAt ℝ T t ∧ 0 < deriv T t := by
    obtain ⟨ht',ht''⟩ := hsub ht
    exact R.clock hf ht' (hf.preserves_null isPreconnected_Ico (left_mem_Ico.mpr hb) hn
      ⟨ht'.1.le,ht'.2⟩) ht''
  have hmono : StrictMonoOn T (Ico a b) :=
    strictMonoOn_of_deriv_pos (convex_Ico _ _) (fun t ht => (hd t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).2)
  have ha := left_mem_Ico.mpr hab
  obtain ⟨L,_,hcov⟩ := R.cover _ (R.above _ (hsub ha).2)
  apply L.no_escape hb hn hf
  filter_upwards [Ico_mem_nhdsLT hab] with t ht
  exact hcov _ (hsub ht).2 (hmono.monotoneOn ha ht ht.1)

end Trim
end Vacuum.Global.PhysicalAtlas
