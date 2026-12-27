module

public import Vacuum.Exterior.TensorJets
public import Vacuum.Analysis.AxialGrowth

/-!
Variations of the physical angular flow through both poles
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior

namespace Rotation
open Axial Forward Geometry
open InnerProductSpace

/-- Only relative derivatives are needed at the two pole heights. -/
structure Profile (J : ℝ → Jet) (δ z : ℝ) : Prop where
  small : 0 < δ
  middle : |z| < 1
  shape : ∀ x ∈ Icc (-1:ℝ) 1, Shape (J x) δ z x
  hp : ∀ x ∈ Icc (-1:ℝ) 1,
    HasDerivWithinAt (fun u => (J u).p) (J x).dp (Icc (-1) 1) x
  hh : ∀ x ∈ Icc (-1:ℝ) 1,
    HasDerivWithinAt (fun u => (J u).h) (J x).dh (Icc (-1) 1) x
  dp : ContinuousOn (fun u => (J u).dp) (Icc (-1) 1)
  dh : ContinuousOn (fun u => (J u).dh) (Icc (-1) 1)

variable {J : ℝ → Jet} {δ z t : ℝ} {v : Space} {Y : ℝ → Space}

theorem range {u : Space} (h : ‖u‖^2 = 1) : height u ∈ Icc (-1:ℝ) 1 :=
  abs_le.mp (Tangent.range (v := 0) ⟨h,by simp⟩).1

theorem axis_deriv (h : Profile J δ z) (hu : ∀ s, ‖Y s‖^2 = 1)
    (hy : HasDerivAt Y v t) :
    HasDerivAt (fun s => (J (height (Y s))).velocity (Y s))
      ((J (height (Y t))).variation (Y t) v) t := by
  have H := height_derivative hy
  have ha : ∀ᶠ s in 𝓝 t, height (Y s) ∈ Icc (-1:ℝ) 1 :=
    Eventually.of_forall fun s => range (hu s)
  have hp := (h.hp _ (range (hu t))).comp_hasDerivAt t H ha
  have hh := (h.hh _ (range (hu t))).comp_hasDerivAt t H ha
  exact (hp.fun_smul ((H.fun_smul hy).const_sub Axial.axis)).add (hh.fun_smul (turn_derivative hy))

theorem orthogonal_deriv (hu : ∀ s, ‖Y s‖^2 = 1) (hy : HasDerivAt Y v t) :
    Tangent (Y t) v := by
  have h := hy.inner ℝ hy
  simp only [real_inner_self_eq_norm_sq,hu] at h
  have he := h.unique (hasDerivAt_const t 1)
  refine ⟨hu t, ?_⟩
  linarith [real_inner_comm v (Y t)]


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : ℝ × X → Space}

/-- Angular differential at fixed time in the chosen label direction. -/
def variation (F : ℝ × X → Space) (x v : X) (s : ℝ) :=
  fderiv ℝ (fun y => F (s,y)) x v

def move (x v : X) (s : ℝ) := x + s • v

@[simp] theorem move_zero (x v : X) : move x v 0 = x := by simp [move]

theorem move_deriv (x v : X) :
    HasDerivAt (move x v) v 0 := by
  simpa only [one_smul] using!
    (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)

variable (x u : X)

theorem variation_eq (h : DifferentiableAt ℝ F (t,x)) :
    variation F x u t = fderiv ℝ F (t,x) (0,u) := by
  have ha := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  have he := (h.hasFDerivAt.comp x ha).fderiv
  unfold variation
  rw [show (fun y => F (t,y)) = F ∘ fun y => (t,y) from rfl,he]
  rfl

theorem variation_deriv (h : DifferentiableAt ℝ F (t,x)) :
    HasDerivAt (fun s => F (t,move x u s)) (variation F x u t) 0 := by
  rw [variation_eq _ _ h]
  have ha : DifferentiableAt ℝ F (t,move x u 0) := by simpa using h
  have hd := ha.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const _ t).prodMk (move_deriv x u))
  simpa only [move_zero,Function.comp_def] using hd

set_option maxHeartbeats 600000 in
theorem mixed (h : ∀ s, 0 < s → ∀ y, ContDiffAt ℝ 2 F (s,y))
    (ht : 0 < t) (he : ∀ y, HasDerivAt (fun s => F (s,y))
      ((J (height (F (t,y)))).velocity (F (t,y))) t)
    (hp : Profile J δ z) (hu : ∀ s y, ‖F (s,y)‖^2 = 1) :
    HasDerivAt (variation F x u)
      ((J (height (F (t,x)))).variation (F (t,x)) (variation F x u t)) t := by
  have hc := h t ht x
  have hd := ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h₁ := (hd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).clm_apply
    (hasDerivAt_const t ((0,u) : ℝ × X))
  simp only [map_zero,add_zero,Function.comp_apply] at h₁
  rw [(hc.isSymmSndFDerivAt (by simp)).eq] at h₁
  have hv := variation_deriv x u (hc.differentiableAt (by norm_num))
  have hh := axis_deriv hp (fun s => hu t (move x u s)) hv
  simp only [move_zero] at hh
  have hd' : DifferentiableAt ℝ (fderiv ℝ F) (t,move x u 0) := by simpa using hd.differentiableAt
  have h₂ := (hd'.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const _ t).prodMk (move_deriv x u))).clm_apply
      (hasDerivAt_const (0:ℝ) ((1,0) : ℝ × X))
  simp only [map_zero,add_zero,Function.comp_apply,move_zero] at h₂
  have ht' (y) : fderiv ℝ F (t,y) (1,0) =
      (J (height (F (t,y)))).velocity (F (t,y)) :=
    (((h t ht y).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))).unique (he y)
  simp_rw [ht'] at h₂
  rw [h₂.unique hh] at h₁
  apply h₁.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact variation_eq x u ((h s hs x).differentiableAt (by norm_num))

end Rotation
end Vacuum.Exterior
