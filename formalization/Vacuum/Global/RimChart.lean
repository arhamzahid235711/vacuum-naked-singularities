module

public import Vacuum.Global.JetEntry

/-!
# A one-sided C¹ trace at a marked point

The boundary is part of the attached topological space. Interior
charts extend continuously to the marked point. In particular, the
metric and connection extension information is explicitly one-sided.
No vacuum equation outside the interior is used.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

variable {X I Y J B C : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace C] {a : X → B} {b : Y → C}
  {M : Ambient X I} {N : Ambient Y J} {p : B} {q : C}

structure Rim (M : Ambient X I) (a : X → B) (p : B) where
  i : I
  coord : B → R4
  cont : ContinuousAt coord p
  chart : ∀ᶠ r in 𝓝 p, ∀ x, a x = r → x ∈ (M.base i).source ∧ M.base i x = coord r
  g : Bilinear4
  signature : Lorentzian g
  metric : Tendsto (M.data i).g (𝓝[(M.base i).target] (coord p)) (𝓝 g)
  Γ : R4 → Symbol4
  regular : ContDiffAt ℝ 1 Γ (coord p)
  symbol : (M.data i).Γ =ᶠ[𝓝[(M.base i).target] (coord p)] Γ

namespace Rim

variable (P : Rim M a p) (Q : Rim N b q)

/-- One entering arc. Only a single regular boundary point is
needed when the source interior is connected. -/
structure Entry where
  curve : ℝ → X
  velocity : ℝ → R4
  start : R4
  approaches : Tendsto (a ∘ curve) (𝓝[>] 0) (𝓝 p)
  smooth : ∀ᶠ t in 𝓝[>] 0, HasDerivAt (M.base P.i ∘ curve) (velocity t) t
  limit : Tendsto velocity (𝓝[>] 0) (𝓝 start)

/-- A regular null hypersurface of marked points in the source chart.
Every tangent to its null hyperplane is realized by a curve on it. -/
def NullFace (m : Set B) :=
  ∃ L : R4, L ≠ 0 ∧ P.g L L = 0 ∧ ∀ v, P.g L v = 0 →
    ∃ σ : ℝ → B, σ 0 = p ∧ ContinuousAt σ 0 ∧ (∀ᶠ t in 𝓝 0, σ t ∈ m) ∧
      HasDerivAt (P.coord ∘ σ) v 0

/-- Differentiability within the actual attached space and a
continuous differential there. No assumption on the other side. -/
structure Trace (F : B → C) where
  U : Set B
  near : U ∈ 𝓝 p
  value : F p = q
  cont : ContinuousAt F p
  f : R4 → R4
  D : R4 → R4 →L[ℝ] R4
  law : ∀ z ∈ U, f (P.coord z) = Q.coord (F z)
  deriv : ∀ y ∈ P.coord '' U, HasFDerivWithinAt f (D y) (P.coord '' U) y
  continuous : ContinuousOn D (P.coord '' U)

variable {P Q} {F G : B → C}

def Trace.jet (H : P.Trace Q F) := H.D (P.coord p)

def Trace.congr (H : P.Trace Q F) (he : G =ᶠ[𝓝 p] F) : P.Trace Q G where
  U := H.U ∩ {z | G z = F z}
  near := inter_mem H.near he
  value := he.self_of_nhds.trans H.value
  cont := H.cont.congr_of_eventuallyEq he
  f := H.f
  D := H.D
  law z hz := (H.law z hz.1).trans (congrArg Q.coord hz.2.symm)
  deriv y hy := (H.deriv y (image_mono inter_subset_left hy)).mono (image_mono inter_subset_left)
  continuous := H.continuous.mono (image_mono inter_subset_left)

theorem Trace.curve (H : P.Trace Q F) {v : R4} {σ : ℝ → B}
    (h₀ : σ 0 = p) (hσ : ContinuousAt σ 0) (hv : HasDerivAt (P.coord ∘ σ) v 0) :
    HasDerivAt (Q.coord ∘ F ∘ σ) (H.jet v) 0 := by
  have hi : ∀ᶠ t in 𝓝 0, σ t ∈ H.U := hσ.preimage_mem_nhds (h₀.symm ▸ H.near)
  have hd := H.deriv _ (mem_image_of_mem _ hi.self_of_nhds)
  have hc := hd.comp_hasDerivAt 0 (f := P.coord ∘ σ) hv
    (hi.mono fun _ ht => mem_image_of_mem _ ht)
  have he : H.D (P.coord (σ 0)) = H.jet := by rw [h₀]; rfl
  rw [he] at hc
  exact hc.congr_of_eventuallyEq (hi.mono fun _ ht => (H.law _ ht).symm)

theorem Trace.equal {m : Set B} (H : P.Trace Q F) (K : P.Trace Q G)
    (hm : P.NullFace m) (he : EqOn F G m)
    (hf : ∀ u v, P.g u v = Q.g (H.jet u) (H.jet v))
    (hg : ∀ u v, P.g u v = Q.g (K.jet u) (K.jet v)) : H.jet = K.jet := by
  obtain ⟨L,_,hl,hv⟩ := hm
  refine P.signature.null_jet hf hg hl ?_
  intro v h
  obtain ⟨σ,h₀,hc,hs,hd⟩ := hv v h
  exact (H.curve h₀ hc hd).unique ((K.curve h₀ hc hd).congr_of_eventuallyEq
    (hs.mono fun _ ht => congrArg Q.coord (he ht)))

theorem approaches (P : Rim M a p) {γ : ℝ → X}
    (h : Tendsto (a ∘ γ) (𝓝[>] 0) (𝓝 p)) :
    Tendsto (M.base P.i ∘ γ) (𝓝[>] 0) (𝓝[(M.base P.i).target] (P.coord p)) := by
  have hh := h.eventually P.chart
  exact tendsto_nhdsWithin_iff.mpr ⟨(P.cont.tendsto.comp h).congr'
    (hh.mono fun _ ht => (ht _ rfl).2.symm),
    hh.mono fun _ ht => (M.base P.i).map_source (ht _ rfl).1⟩

theorem Trace.approaches (H : P.Trace Q F) {φ : X → Y}
    (he : ∀ x, F (a x) = b (φ x)) (A : P.Entry) :
    Tendsto (b ∘ φ ∘ A.curve) (𝓝[>] 0) (𝓝 q) := by
  have ht := H.cont.tendsto.comp A.approaches
  rw [H.value] at ht
  exact ht.congr' (Eventually.of_forall fun _ => he _)

end Rim
end Vacuum.Global
