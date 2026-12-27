module

public import Vacuum.Global.StrictChain

/-!
# Realization of metric causal links

This also shows that the canonical diamond order used for the
comparison satisfies the former ordered-path realization hypothesis.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient

variable {X I : Type*} [TopologicalSpace X] {M : Ambient X I}
  {x y z : X} {R : M.DiamondOrder}

def DiamondOrder.Path (R : M.DiamondOrder) (x y : X) : Prop :=
  ∃ γ, R.Ordered γ (Icc (-1:ℝ) 0) ∧ γ 0 = y ∧ γ (-1) = x

theorem DiamondOrder.Path.trans (h : R.Path x y) (k : R.Path y z) : R.Path x z := by
  obtain ⟨f,hf,hf₀,hf₁⟩ := h
  obtain ⟨g,hg,hg₀,hg₁⟩ := k
  let σ (t : ℝ) := if t ≤ -1/2 then f (2*t+1) else g (2*t)
  have hs (t : ℝ) (ht : t ≤ -1/2) : σ t = f (2*t+1) := ite_eq_left ht
  have ht (t : ℝ) (ht : -1/2 ≤ t) : σ t = g (2*t) := by
    rcases ht.eq_or_lt with he|hl
    · subst t; norm_num [σ,hf₀,hg₁]
    exact ite_eq_right hl.not_ge
  have hm (t : ℝ) (hu : t ∈ Icc (-1:ℝ) (-1/2)) : 2*t+1 ∈ Icc (-1:ℝ) 0 := by
    constructor <;> linarith [hu.1,hu.2]
  have hn (t : ℝ) (hu : t ∈ Icc (-1/2:ℝ) 0) : 2*t ∈ Icc (-1:ℝ) 0 := by
    constructor <;> linarith [hu.1,hu.2]
  refine ⟨σ,⟨?_,?_⟩,by norm_num [σ,hg₀],by norm_num [σ,hf₁]⟩
  · have ha : ContinuousOn σ (Icc (-1:ℝ) (-1/2)) :=
      (hf.1.comp (f := fun u => 2*u+1) (by fun_prop) hm).congr fun _ hu => hs _ hu.2
    have hb : ContinuousOn σ (Icc (-1/2:ℝ) 0) :=
      (hg.1.comp (f := fun u => 2*u) (by fun_prop) hn).congr fun _ hu => ht _ hu.1
    simpa only [Icc_union_Icc_eq_Icc (by norm_num : (-1:ℝ) ≤ -1/2)
      (by norm_num : (-1/2:ℝ) ≤ 0)] using ha.union_of_isClosed hb isClosed_Icc isClosed_Icc
  intro s h₁ t h₂ hst
  rcases le_total t (-1/2) with hl|hl
  · rw [hs _ (hst.trans hl),hs _ hl]
    exact hf.2 _ (hm _ ⟨h₁.1,hst.trans hl⟩) _ (hm _ ⟨h₂.1,hl⟩) (by linarith)
  rw [ht _ hl]
  rcases le_total (-1/2) s with hu|hu
  · rw [ht _ hu]
    exact hg.2 _ (hn _ ⟨hu,h₁.2⟩) _ (hn _ ⟨hl,h₂.2⟩) (by linarith)
  rw [hs _ hu]
  have ha := hm s ⟨h₁.1,hu⟩
  have hb := hn t ⟨hl,h₂.2⟩
  have ha' := hf.2 _ ha _ (right_mem_Icc.mpr (by norm_num)) ha.2
  have hb' := hg.2 _ (left_mem_Icc.mpr (by norm_num)) _ hb hb.1
  rw [hf₀] at ha'
  rw [hg₁] at hb'
  exact R.trans ha' hb'

theorem Link.path (h : M.Link x y) (R : M.DiamondOrder) : R.Path x y := by
  induction h with
  | refl x =>
    exact ⟨fun _ => x,⟨continuousOn_const,fun _ _ _ _ _ => R.contains (.refl _)⟩,rfl,rfl⟩
  | trans _ _ h k => exact h.trans k
  | @segment γ s t hst hc =>
    let u (r : ℝ) := t + r*(t-s)
    have hm : Monotone u := fun _ _ h => add_le_add_right
      (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hst)) _
    have h₀ : u 0 = t := by simp [u]
    have h₁ : u (-1) = s := by simp [u]
    have hi : MapsTo u (Icc (-1:ℝ) 0) (Icc s t) := fun _ hr =>
      ⟨h₁ ▸ hm hr.1,h₀ ▸ hm hr.2⟩
    have hg : ContinuousOn γ (Icc s t) := fun _ hr => (hc _ hr).1.continuousWithinAt
    refine ⟨γ ∘ u,⟨hg.comp (f := u) (by unfold u; fun_prop) hi,?_⟩,
      congrArg γ h₀,congrArg γ h₁⟩
    intro a ha b hb hab
    exact R.contains (.segment (γ := γ) (hm hab) fun c h =>
      hc c ⟨(hi ha).1.trans h.1,h.2.trans (hi hb).2⟩)

theorem SymbolsC3.realized [T2Space X] (h : M.SymbolsC3) (R : M.DiamondOrder) :
    (h.causal R).Realized :=
  fun _ _ hxy => Link.path hxy _

end Vacuum.Global.Ambient
