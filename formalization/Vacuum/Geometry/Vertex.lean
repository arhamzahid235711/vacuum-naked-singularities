module

public import Vacuum.Geometry.Launch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Vertex normalization from honest angular derivatives of initial directions.
The derivative of the area radius at the tip is one-sided.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Set Filter
open scoped Topology

theorem tendsto_apply {I V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {l : Filter I} {A : I → V →L[ℝ] W} {X : I → V} {B : V →L[ℝ] W} {Y : V}
    (ha : Tendsto A l (𝓝 B)) (hx : Tendsto X l (𝓝 Y)) :
    Tendsto (fun i => A i (X i)) l (𝓝 (B Y)) := by
  have he : Continuous (fun p : (V →L[ℝ] W) × V => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (he.tendsto (B,Y)).comp (ha.prodMk_nhds hx)

theorem area_rescale (A : Screen) {s : ℝ} (hs : 0 < s) :
    area ((s^2)⁻¹ • A) = area A / s := by
  unfold area
  rw [Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_inv,
    Real.sqrt_sq hs.le, div_eq_mul_inv, mul_comm]

namespace Launch

variable {M : Lorentz} (C : Launch M) {y : Label} {a : Fin 2 → Label}

theorem sky_diff (hy : y ∈ C.U) : DifferentiableAt ℝ C.sky y := by
  have e : C.sky =ᶠ[𝓝 y] C.E.symm ∘ (D radial C.σ ∘ slice 0) := by
    filter_upwards [C.open_labels.eventually_mem hy] with z hz
    simp [slice, C.velocity z hz]
  have h := C.D_diff (left_mem_Ico.mpr C.duration) hy radial
  exact (C.E.symm.differentiableAt.comp y
    (h.comp (f := slice 0) y (slice_diff 0 y))).congr_of_eventuallyEq e

theorem J_first (hy : y ∈ C.U) (b : Label) :
    D radial (C.J b) (0,y) = C.E (D b C.sky y) := by
  have e : D radial C.σ ∘ slice 0 =ᶠ[𝓝 y] C.E ∘ C.sky :=
    (C.open_labels.eventually_mem hy).mono fun _ hz => C.velocity _ hz
  have hd := C.D_diff (left_mem_Ico.mpr C.duration) hy radial
  have h := D_congr e b
  rw [D_comp (f := slice 0) b hd (slice_diff 0 y), D_slice,
    D_comp b C.E.differentiableAt (C.sky_diff hy)] at h
  unfold slice at h
  unfold J
  rw [D_swap _ _ ((C.regular _ (left_mem_Ico.mpr C.duration) _ hy).of_le (by norm_num)), h]
  unfold D
  rw [C.E.hasFDerivAt.fderiv]
  rfl

theorem J_initial (hy : y ∈ C.U) (b : Label) :
    HasDerivAt (C.J b ∘ ray y) (C.E (D b C.sky y)) 0 := by
  rw [← C.J_first hy b]
  exact (C.D_diff (left_mem_Ico.mpr C.duration) hy (angular b)).hasFDerivAt.comp_hasDerivAt
    (f := ray y) 0 (ray_deriv y 0)

theorem J_ratio (hy : y ∈ C.U) (b : Label) :
    Tendsto (fun s : ℝ => s⁻¹ • C.J b (s,y)) (𝓝[>] 0) (𝓝 (C.E (D b C.sky y))) := by
  apply ((C.J_initial hy b).tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).congr'
  filter_upwards with s
  rw [slope_def_module]
  simp [ray, C.J_zero hy]

theorem metric_zero (hy : y ∈ C.U) (a : Fin 2 → Label) : C.metric a y 0 = 0 := by
  ext i j
  change M.g (C.σ (0,y)) (C.J (a i) (0,y)) (C.J (a j) (0,y)) = 0
  rw [C.J_zero hy, map_zero, zero_apply]

theorem area_zero (hy : y ∈ C.U) (a : Fin 2 → Label) : area (C.metric a y 0) = 0 := by
  simp [C.metric_zero hy, area]

/-- The original direction metric is recovered at the vertex. -/
theorem metric_ratio (hy : y ∈ C.U) (ha : C.UnitBasis y a) (i j : Fin 2) :
    Tendsto (fun s => ((s^2)⁻¹ • C.metric a y s) i j) (𝓝[>] 0) (𝓝 ((1 : Screen) i j)) := by
  have hd := C.diff (left_mem_Ico.mpr C.duration) hy
  have hσ : Tendsto (fun s => C.σ (s,y)) (𝓝[>] 0) (𝓝 C.o) := by
    rw [← C.point y hy]
    exact (hd.continuousAt.comp (f := ray y) (x := 0)
      (ray_deriv y 0).continuousAt).continuousWithinAt
  have hin : C.o ∈ M.domain := C.point y hy ▸
    C.inside 0 (left_mem_Ico.mpr C.duration) y hy
  have hg := (M.g_diff hin).continuousAt.tendsto.comp hσ
  have h := tendsto_apply (tendsto_apply hg (C.J_ratio hy (a i))) (C.J_ratio hy (a j))
  rw [C.ortho, ha i j] at h
  apply h.congr'
  filter_upwards with s
  change M.g (C.σ (s,y)) (s⁻¹ • C.J (a i) (s,y)) (s⁻¹ • C.J (a j) (s,y)) =
    (s^2)⁻¹ * M.g (C.σ (s,y)) (C.J (a i) (s,y)) (C.J (a j) (s,y))
  simp only [map_smul, smul_apply, smul_eq_mul, sq, mul_inv_rev, mul_assoc]

theorem det_ratio (hy : y ∈ C.U) (ha : C.UnitBasis y a) :
    Tendsto (fun s => ((s^2)⁻¹ • C.metric a y s).det) (𝓝[>] 0) (𝓝 1) := by
  have h := ((C.metric_ratio hy ha 0 0).mul (C.metric_ratio hy ha 1 1)).sub
    ((C.metric_ratio hy ha 0 1).mul (C.metric_ratio hy ha 1 0))
  simp only [Matrix.det_fin_two]
  simpa using h

theorem area_ratio (hy : y ∈ C.U) (ha : C.UnitBasis y a) :
    Tendsto (fun s => area (C.metric a y s) / s) (𝓝[>] 0) (𝓝 1) := by
  have h := (C.det_ratio hy ha).sqrt.sqrt
  rw [Real.sqrt_one, Real.sqrt_one] at h
  exact h.congr' (eventually_mem_nhdsWithin.mono fun _ hs => area_rescale _ hs)

/-- The genuine outgoing derivative at the vertex. Extending the
unsigned area to the other side need not give a two-sided derivative. -/
theorem area_initial (hy : y ∈ C.U) (ha : C.UnitBasis y a) :
    HasDerivWithinAt (area ∘ C.metric a y) 1 (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext s
    simp [lt_iff_le_and_ne, ne_comm]
  rw [hset]
  apply (C.area_ratio hy ha).congr'
  filter_upwards with t
  simp [slope_def_field, C.area_zero hy]

/-- No focal point can occur sufficiently close to a normalized vertex. -/
theorem regular_near (hy : y ∈ C.U) (ha : C.UnitBasis y a) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 C.T ∧ 0 < (C.metric a y s).det := by
  filter_upwards [(C.det_ratio hy ha).eventually_const_lt zero_lt_one,
    eventually_mem_nhdsWithin,
    (eventually_lt_nhds C.duration).filter_mono nhdsWithin_le_nhds] with t ht ht0 htT
  rw [Matrix.det_smul] at ht
  exact ⟨⟨ht0,htT⟩,pos_of_mul_pos_right ht (by positivity)⟩

end Launch
end Vacuum.Geometry
