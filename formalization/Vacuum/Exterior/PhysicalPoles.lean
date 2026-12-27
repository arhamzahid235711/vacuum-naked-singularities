module

public import Vacuum.Exterior.Diameter
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
Identification of the pole coordinates in the principal proposition
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Latitude
open Axial Fixed Meridian Rotation
open Vacuum.Instability

open Real

theorem north_id (v : Vec) : north.reflect v = v := by
  rw [Global.Sky.reflect_apply]
  simp [Global.Sky.w]

theorem south_id (v : Vec) : south.reflect v = ![v 0,v 1,v 2,-v 3] := by
  have h : south.w = ![0,0,0,2] := by
    ext i
    fin_cases i <;> norm_num [Global.Sky.w,Global.north,south,FlatCone.sky,FlatCone.den]
  rw [Global.Sky.reflect_apply,h,minkowski_eq_mink,minkowski_eq_mink]
  ext i
  fin_cases i <;> norm_num [mink]
  ring

theorem den_eq (y : Label) : FlatCone.den y = 4+r2 y := by
  unfold FlatCone.den r2
  ring

theorem flat_formula (y : Label) :
    FlatCone.sky y = ![1,w y*y 0,w y*y 1,lat 1 y] := by
  have hp := FlatCone.den_pos y
  ext i
  fin_cases i <;> simp [FlatCone.sky,w,lat,← den_eq]
  · ring
  · ring
  field_simp
  unfold FlatCone.den
  ring

theorem north_formula (y : Label) :
    (skyChart north y).val = ![1,w y*y 0,w y*y 1,lat 1 y] := by
  change north.reflect (FlatCone.sky y) = _
  rw [north_id,flat_formula]

theorem south_formula (y : Label) :
    (skyChart south y).val = ![1,w y*y 0,w y*y 1,lat (-1) y] := by
  change south.reflect (FlatCone.sky y) = _
  rw [south_id,flat_formula]
  simp [lat]

theorem two_poles {y : Label} (hy : y ≠ 0) :
    skyChart north y = skyChart south (inversion y) := by
  apply Subtype.ext
  rw [north_formula,south_formula,inverted_lat hy]
  have he := inverted_sky hy 1
  have hc (i : Fin 2) : w (inversion y) * inversion y i = w y * y i := by
    fin_cases i
    · exact congrArg (fun v : Axial.Space => v 0) he
    · exact congrArg (fun v : Axial.Space => v 1) he
  rw [hc,hc]

theorem unchart_south (x : Label) : unchart south (skyChart south x) = x := by
  unfold unchart
  rw [south_id,south_formula]
  have hw := w_pos x
  ext i
  fin_cases i <;> simp [lat] <;> field_simp

theorem inversion_transition {y : Label} (hy : y ≠ 0) :
    transition id north south =ᶠ[𝓝 y] inversion := by
  filter_upwards [eventually_ne_nhds hy] with x hx
  change unchart south (skyChart north x) = inversion x
  rw [two_poles hx,unchart_south]


theorem form_basis (g : Screen) (i j : Fin 2) :
    form g (Angular.e i) (Angular.e j) = g i j := by
  fin_cases i <;> fin_cases j <;>
    simp [form,Angular.e,FlatCone.basis,Pi.single_apply]

theorem form_change {G g : Screen} {φ : Angular.One} {y : Label}
    (hd : DifferentiableAt ℝ φ y)
    (h : ∀ v u, form G v u = form g (fderiv ℝ φ y v) (fderiv ℝ φ y u)) :
    G = Front.congruence (Front.jac φ y) g := by
  rw [Change.jac_eq hd,Front.congruence_apply]
  ext i j
  rw [← form_basis G i j,h]
  simp only [form,Matrix.mul_apply,Matrix.transpose_apply,Change.mat_apply,Fin.sum_univ_two]
  ring

open scoped Matrix

theorem cut_laws {A : Instability.Cut} (h : pull A A id) {y : Label} (hy : y ≠ 0) :
    A.g north y = Change.matrix y (A.g south (inversion y)) ∧
    fderiv ℝ inversion y (A.b north y) = A.b south (inversion y) := by
  have he := h north south y (inversion y) (two_poles hy)
  dsimp only at he
  rw [(inversion_transition hy).fderiv_eq (𝕜 := ℝ)] at he
  exact ⟨form_change ((inversion_smooth hy 1).differentiableAt one_ne_zero) he.2.2,he.2.1⟩


theorem form_cont (v u : Label) : Continuous (fun g : Screen => form g v u) := by
  have h (i j : Fin 2) : Continuous (fun g : Screen => g i j) := (Sheet.entry i j).continuous
  unfold form
  exact continuous_finsetSum _ (fun i _ =>
    continuous_finsetSum _ (fun j _ => ((h i j).mul continuous_const).mul continuous_const))

/-- Geometricity of the front in every angular frame is inherited
directly from the measured negative sheets. -/
theorem trace_pull {I : InteriorInput} (h : I.classicallyVacuum) : pull I.trace I.trace id := by
  intro o p y z he
  let L := fderiv ℝ (transition id o p) y
  have h₁ (v : ℝ) (hv : v ∈ Ioo (-1:ℝ) 0) :=
    (h.2.2.1 (-1) v hv.1 hv.2).1 o p y z he
  have h₂ : ∀ᶠ v : ℝ in 𝓝[<] 0, v ∈ Ioo (-1:ℝ) 0 :=
    Ioo_mem_nhdsLT (by norm_num)
  have ho := h.2.2.2 o y
  have hp := h.2.2.2 p z
  refine ⟨(h₁ (-1/2) (by constructor <;> norm_num)).1,?_,?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (L.continuous.continuousAt.tendsto.comp ho.2)
      hp.2 (h₂.mono fun v hv => (h₁ v hv).2.1)
  intro v u
  exact tendsto_nhds_unique_of_eventuallyEq
    ((form_cont v u).continuousAt.tendsto.comp ho.1)
    ((form_cont (L v) (L u)).continuousAt.tendsto.comp hp.1)
    (h₂.mono fun t ht => (h₁ t ht).2.2 v u)

end Latitude
end Vacuum.Exterior
