module

public import Vacuum.Cap.ScaleGauge

/-!
# Affine gauge on both angular charts

The inverse stereographic map has identity normal block, and its
phase has zero incoming derivative. Consequently the two combinations
of screen vectors in the transition law are parallel along N.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Switch

open Geometry Spin Spherical Round Calc Filter Set
open scoped Topology

variable {M N : Lorentz} {E F : Tetrad} {x : Vec}

theorem unchanged (hx : angles x ∈ punctured) (a : Vec) :
    D a changeChart x = axial a + injection (D (angles a) invert (angles x)) := by
  have ht := (invert_reg hx 1).differentiableAt one_ne_zero
  have he : changeChart = fun y => axial y + (injection ∘ (invert ∘ angles)) y := rfl
  rw [he,D_add _ axial.differentiableAt (injection.differentiableAt.comp x
    (ht.comp x angles.differentiableAt)),D_comp _ injection.differentiableAt
      (ht.comp x angles.differentiableAt),D_comp _ ht angles.differentiableAt]
  simp only [D,ContinuousLinearMap.fderiv]

theorem incoming (hx : angles x ∈ punctured) : D (axis 0) changeChart x = axis 0 := by
  have he : angles (axis 0) = 0 := by ext i; fin_cases i <;> rfl
  have ha : axial (axis 0) = axis 0 := by ext i; fin_cases i <;> rfl
  rw [unchanged hx,he,ha]
  simp [D]

theorem incoming_phase (hx : angles x ∈ punctured) : D (axis 0) changePhase x = 0 := by
  have he : angles (axis 0) = 0 := by ext i; fin_cases i <;> rfl
  change D _ (unit ∘ angles) x = _
  rw [D_comp _ (unit_diff hx) angles.differentiableAt]
  simp [D,he]

theorem part (hx : angles x ∈ punctured) (L : ℂ →L[ℝ] ℝ) :
    DifferentiableAt ℝ (L ∘ changePhase) x ∧ D (axis 0) (L ∘ changePhase) x = 0 := by
  have ht := (smooth hx 1).differentiableAt one_ne_zero
  refine ⟨L.differentiableAt.comp _ ht,?_⟩
  rw [D_comp _ L.differentiableAt ht,incoming_phase hx]
  simp [D]

variable (h : TransitionAt M N E F changeChart changePhase x) (hn : PointGauge M E x)
include h hn

omit hn in
theorem carry (i : Slot) (X : Vec → Vec) (hd : DifferentiableAt ℝ X x)
    (hp : M.cov id (E 0 x) X x = 0)
    (he : F i ∘ changeChart =ᶠ[𝓝 x] Lorentz.push changeChart X) :
    N.cov id (F 0 (changeChart x)) (F i) (changeChart x) = 0 := by
  rw [h.normal.self_of_nhds 0 (.inl rfl),
    h.isometry.push_along _ hd (h.right.diff i) he,hp]
  simp [D]

theorem screen (hx : angles x ∈ punctured) (i : Slot) (A B : ℂ →L[ℝ] ℝ)
    (he : F i ∘ changeChart =ᶠ[𝓝 x] Lorentz.push changeChart
      (fun y => A (changePhase y) • E 2 y - B (changePhase y) • E 3 y)) :
    N.cov id (F 0 (changeChart x)) (F i) (changeChart x) = 0 := by
  have h₁ := part hx A
  have h₂ := part hx B
  have ha : DifferentiableAt ℝ (fun y => (A ∘ changePhase) y • E 2 y) x := h₁.1.smul (h.left.diff 2)
  have hb : DifferentiableAt ℝ (fun y => (B ∘ changePhase) y • E 3 y) x := h₂.1.smul (h.left.diff 3)
  refine carry h i _ (ha.sub hb) ?_ he
  refine (M.cov_sub ha hb _).trans ?_
  rw [M.cov_smul h₁.1 (h.left.diff 2),M.cov_smul h₂.1 (h.left.diff 3),
    hn.parallel,hn.parallel,hn.incoming,h₁.2,h₂.2]
  simp

theorem gauge (hx : angles x ∈ punctured) : PointGauge N F (changeChart x) := by
  refine ⟨h.right.here,?_,?_,?_⟩
  · rw [h.normal.self_of_nhds 0 (.inl rfl),hn.incoming,incoming hx]
  · intro a
    obtain ⟨v,rfl⟩ := h.isometry.surjective a
    change N.g (changeChart x) (F 0 (changeChart x)) (D v changeChart x) = -2 * D v changeChart x 1
    rw [h.normal.self_of_nhds 0 (.inl rfl),h.isometry.pairing,hn.dual,unchanged hx]
    simp [axial,injection]
    rfl
  intro i
  have ht (i : Slot) (hi : Spin.Normal i) :=
    carry h i (E i) (h.left.diff i) (hn.parallel i) (h.normal.mono fun _ hy => hy i hi)
  fin_cases i
  · exact ht _ (.inl rfl)
  · exact ht _ (.inr rfl)
  · exact screen h hn hx 2 Complex.reCLM Complex.imCLM (h.turn.mono fun _ hy => hy.2.1)
  apply screen h hn hx 3 Complex.imCLM (-Complex.reCLM)
  filter_upwards [h.turn] with y hy
  simpa [Lorentz.push,rotated₂] using hy.2.2

end Vacuum.Cap.Switch
