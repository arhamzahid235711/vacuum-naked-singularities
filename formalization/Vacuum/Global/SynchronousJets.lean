module

public import Vacuum.Global.FirstImage
public import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
# Recovering an oriented metric jet from synchronous coordinates

The derivative of the target coordinate map is injective by
nondegeneracy. A continuous linear left inverse recovers the
derivative of the identification, also on the timelike axis.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Cone
open Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A B : CoordinateData} {p q : R4} {H : Form E}

structure Clock (A : CoordinateData) (p : R4) (H : Form E) (J : R4 →L[ℝ] ℝ × E) : Prop where
  regular : A.RegularAt p
  metric : ∀ v w, A.g p v w = -(J v).1*(J w).1 + H (J v).2 (J w).2
  origin : ∃ e, A.timelike p e ∧ ∀ v, (J v).1 = -A.g p e v

namespace Clock
variable {J K : R4 →L[ℝ] ℝ × E}

theorem of_quadratic (h : A.RegularAt p) (hs : ∀ v w, H v w = H w v)
    (hg : ∀ v, A.g p v v = -(J v).1 ^ 2 + H (J v).2 (J v).2)
    (ho : ∃ e, A.timelike p e ∧ ∀ v, (J v).1 = -A.g p e v) :
    Clock A p H J := by
  refine ⟨h,?_,ho⟩
  intro v w
  have hh := hg (v+w)
  simp only [map_add,add_apply,Prod.fst_add,Prod.snd_add,h.signature.symm w v,
    hs (J w).2 (J v).2] at hh
  linarith only [hh,hg v,hg w]

theorem injective (h : Clock A p H J) : Function.Injective J := by
  intro u v he
  apply sub_eq_zero.mp
  apply h.regular.signature.nondegenerate
  intro w
  rw [h.metric,map_sub,he,sub_self]
  simp

theorem positive (h : Clock A p H J) : 0 < (J (A.T p)).1 := by
  obtain ⟨e,he,h₀⟩ := h.origin
  rw [h₀,neg_pos,h.regular.signature.symm]
  exact he.2

theorem oriented (h : Clock A p H J) {v : R4} (ht : A.g p v v < 0)
    (hv : 0 < (J v).1) : A.g p (A.T p) v < 0 := by
  obtain ⟨e,he,h₀⟩ := h.origin
  rw [h₀,neg_pos] at hv
  exact h.regular.signature.timelike_pair he.1
    ⟨h.regular.orient,(h.regular.signature.symm _ _).trans_lt he.2⟩ ⟨ht,hv⟩

theorem compare [ProperSpace E] {f g : R4 → ℝ × E} {φ : R4 → R4}
    (h : Clock A p H J) (k : Clock B (φ p) H K)
    (hf : HasFDerivAt f J p) (hg : HasFDerivAt g K (φ p))
    (hc : ContinuousAt φ p) (he : g ∘ φ =ᶠ[𝓝 p] f) : MetricJet A B φ p := by
  let : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompactSpace ℝ
  obtain ⟨L,hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    k.injective
  have hd := HasFDerivAt.of_comp_of_leftInverse hc hg hf he hL
  have hu : K.comp (fderiv ℝ φ p) = J :=
    (hg.comp p hd.differentiableAt.hasFDerivAt).unique (hf.congr_of_eventuallyEq he)
  have hw (v : R4) : K (fderiv ℝ φ p v) = J v := DFunLike.congr_fun hu v
  have hm (v w) : A.g p v w = B.g (φ p) (fderiv ℝ φ p v) (fderiv ℝ φ p w) := by
    rw [h.metric,k.metric,hw,hw]
  exact ⟨h.regular,k.regular,hd.differentiableAt,hm,
    k.oriented ((hm _ _).symm.trans_lt h.regular.orient) (by rw [hw]; exact h.positive)⟩

end Clock

namespace Marked
variable {X I B : Type*} [TopologicalSpace X] [TopologicalSpace B]
  {a : X → B} {M : Ambient X I} {P : Marked a E}

def tx (P : Marked a E) (q : B) := (P.t q,P.x q)

theorem Synchronous.clock (H : P.Synchronous M) {x : X} {i : I}
    (hx : a x ∈ P.chart '' H.W) (hi : x ∈ (M.base i).source) :
    ∃ J, HasFDerivAt (P.tx ∘ a ∘ (M.base i).symm) J (M.base i x) ∧
      Clock (M.data i) (M.base i x) (H.G (a x)) J := by
  obtain ⟨T,Y,e,ht,hy,he,h₁,h₂⟩ := H.metric x hx i hi
  exact ⟨T.prod Y,ht.prodMk hy,Clock.of_quadratic
    (M.regular _ _ ((M.base i).map_source hi)).toRegularAt (H.symmetric _ hx) h₂
    ⟨e,he,h₁⟩⟩

end Marked
end Vacuum.Global.Cone
