module

public import Vacuum.Geometry.Vertex
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
At the tip the two angular variations vanish. We normalize the lower
curvature and the Gram matrix separately before taking their quotient.
This proves a true limit of the marked observable using only continuity
of the ambient curvature. We do not extend the inverse cut metric to t=0.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Set Filter
open scoped Topology

theorem screen_limit {I : Type*} {l : Filter I} {A : I → Screen} {B : Screen}
    (h : ∀ i j, Tendsto (fun t => A t i j) l (𝓝 (B i j))) :
    Tendsto A l (𝓝 B) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h i j

theorem limit_entry {I : Type*} {l : Filter I} {A : I → Screen} {B : Screen}
    (h : Tendsto A l (𝓝 B)) (i j : Fin 2) :
    Tendsto (fun t => A t i j) l (𝓝 (B i j)) :=
  ((continuous_id (X := Screen) |>.matrix_elem i j).tendsto B).comp h

theorem limit_inv {I : Type*} {l : Filter I} {A : I → Screen} {B : Screen}
    (h : Tendsto A l (𝓝 B)) (hp : B.det ≠ 0) :
    Tendsto (fun t => (A t)⁻¹) l (𝓝 B⁻¹) :=
  (continuousAt_matrix_inv B (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hp)).tendsto.comp h

theorem limit_rate {I : Type*} {l : Filter I} {A : I → Screen} {B : Screen}
    (h : Tendsto A l (𝓝 B)) :
    Tendsto (fun t => rate (A t)) l (𝓝 (rate B)) :=
  (((continuous_id (X := Screen) |>.matrix_trace).tendsto B).comp h).div_const 2

theorem mixed_rescale {G : Screen} (hp : G.det ≠ 0) (H : Screen) {s : ℝ} (hs : s ≠ 0) :
    mixed (s • G) (s • H) = mixed G H := by
  have hd : (s • G).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hs) hp
  have h : (s • G) * mixed G H = s • H := by rw [Matrix.smul_mul, mixed_cancel hp]
  rw [mixed, ← h, Matrix.nonsing_inv_mul_cancel_left _ _ (IsUnit.mk0 _ hd)]

theorem rate_smul (s : ℝ) (X : Screen) : rate (s • X) = s * rate X := by
  simp [rate, Matrix.trace_smul, mul_div_assoc]

theorem tf_smul (s : ℝ) (X : Screen) : tf (s • X) = s • tf X := by
  rw [tf, rate_smul, tf, smul_sub, smul_smul]

theorem Lorentz.limit_R (M : Lorentz) {I : Type*} {l : Filter I}
    {X A B C : I → Vec} {x a b c : Vec} (hx : x ∈ M.domain)
    (hX : Tendsto X l (𝓝 x)) (hA : Tendsto A l (𝓝 a))
    (hB : Tendsto B l (𝓝 b)) (hC : Tendsto C l (𝓝 c)) :
    Tendsto (fun t => M.R (X t) (A t) (B t) (C t)) l (𝓝 (M.R x a b c)) := by
  have hg := (M.Γ_diff hx).continuousAt.tendsto.comp hX
  have hd := ((M.Γ_c1 hx).continuousAt_fderiv (by norm_num)).tendsto.comp hX
  have h1 := tendsto_apply (tendsto_apply (tendsto_apply hd hA) hB) hC
  have h2 := tendsto_apply (tendsto_apply (tendsto_apply hd hB) hA) hC
  have h3 := tendsto_apply (tendsto_apply hg hA) (tendsto_apply (tendsto_apply hg hB) hC)
  have h4 := tendsto_apply (tendsto_apply hg hB) (tendsto_apply (tendsto_apply hg hA) hC)
  exact ((h1.sub h2).add h3).sub h4

namespace Launch

variable {M : Lorentz} (C : Launch M) {y : Label} {a : Fin 2 → Label}

/-- The angular form along a ray, indices down. -/
def form (a : Fin 2 → Label) (y : Label) : ℝ → Screen :=
  M.shape C.σ radial (angular ∘ a) ∘ ray y

/-- The spacetime tidal block at the vertex in the direction basis. -/
def tipBlock (a : Fin 2 → Label) (y : Label) : Screen :=
  M.block C.o (C.E (C.sky y)) (fun i => C.E (D (a i) C.sky y))

theorem vertex_in (hy : y ∈ C.U) : C.o ∈ M.domain :=
  C.point y hy ▸ C.inside 0 (left_mem_Ico.mpr C.duration) y hy

theorem position_limit (hy : y ∈ C.U) :
    Tendsto (fun s => C.σ (s,y)) (𝓝[>] 0) (𝓝 C.o) := by
  rw [← C.point y hy]
  exact ((C.diff (left_mem_Ico.mpr C.duration) hy).continuousAt.comp
    (f := ray y) (x := 0) (ray_deriv y 0).continuousAt).continuousWithinAt

theorem velocity_limit (hy : y ∈ C.U) :
    Tendsto (fun s => C.K (s,y)) (𝓝[>] 0) (𝓝 (C.E (C.sky y))) := by
  rw [← C.velocity y hy]
  exact ((C.D_diff (left_mem_Ico.mpr C.duration) hy radial).continuousAt.comp
    (f := ray y) (x := 0) (ray_deriv y 0).continuousAt).continuousWithinAt

theorem cov_J_limit (hy : y ∈ C.U) (b : Label) :
    Tendsto (fun s => M.cov C.σ radial (C.J b) (s,y)) (𝓝[>] 0)
      (𝓝 (C.E (D b C.sky y))) := by
  have ht := left_mem_Ico.mpr C.duration
  have h := C.regular 0 ht y hy
  have hd := M.cov_diff (C.inside 0 ht y hy) (h.of_le (by norm_num))
    (D_regular (angular b) h (by norm_num)) radial
  have hz : M.cov C.σ radial (C.J b) (0,y) = C.E (D b C.sky y) := by
    rw [Lorentz.cov, C.J_first hy, C.J_zero hy, map_zero, add_zero]
  rw [← hz]
  exact (hd.continuousAt.comp (f := ray y) (x := 0)
    (ray_deriv y 0).continuousAt).continuousWithinAt

theorem metric_limit (hy : y ∈ C.U) (ha : C.UnitBasis y a) :
    Tendsto (fun s => (s^2)⁻¹ • C.metric a y s) (𝓝[>] 0) (𝓝 1) :=
  screen_limit (C.metric_ratio hy ha)

theorem form_limit (hy : y ∈ C.U) (ha : C.UnitBasis y a) :
    Tendsto (fun s => s⁻¹ • C.form a y s) (𝓝[>] 0) (𝓝 1) := by
  apply screen_limit
  intro i j
  have hg := (M.g_diff (C.vertex_in hy)).continuousAt.tendsto.comp (C.position_limit hy)
  have h := tendsto_apply (tendsto_apply hg (C.J_ratio hy (a i))) (C.cov_J_limit hy (a j))
  rw [C.ortho, ha i j] at h
  apply h.congr'
  filter_upwards with s
  rw [map_smul, smul_apply]
  rfl

theorem extreme_limit (hy : y ∈ C.U) (a : Fin 2 → Label) :
    Tendsto (fun s => (s^2)⁻¹ • M.extreme C.σ radial (angular ∘ a) (s,y))
      (𝓝[>] 0) (𝓝 (C.tipBlock a y)) := by
  apply screen_limit
  intro i j
  have hσ := C.position_limit hy
  have hg := (M.g_diff (C.vertex_in hy)).continuousAt.tendsto.comp hσ
  have hR := M.limit_R (C.vertex_in hy) hσ (C.J_ratio hy (a j))
    (C.velocity_limit hy) (C.velocity_limit hy)
  apply (tendsto_apply (tendsto_apply hg hR) (C.J_ratio hy (a i))).congr'
  filter_upwards with s
  rw [M.R_smul_left, map_smul, map_smul, smul_apply,
    smul_smul, ← sq, ← inv_pow]
  rfl

theorem conformal_limit (hy : y ∈ C.U) (ha : C.UnitBasis y a) :
    Tendsto (fun s => conformal (C.metric a y s)) (𝓝[>] 0) (𝓝 1) := by
  have h := (((C.area_ratio hy ha).pow 2).inv₀ (by simp)).smul (C.metric_limit hy ha)
  rw [one_pow, inv_one, one_smul] at h
  apply h.congr'
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  have hs' : s ≠ (0:ℝ) := (show 0 < s from hs).ne'
  rw [conformal, smul_smul, div_pow, inv_div, div_eq_mul_inv, mul_comm (s^2),
    mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hs'), mul_one]

theorem sachs (hy : y ∈ C.U) (ha : C.UnitBasis y a) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), SachsAt (C.metric a y) (C.form a y)
      (M.extreme C.σ radial (angular ∘ a) (s,y)) s := by
  filter_upwards [C.regular_near hy ha] with s hs
  exact Lorentz.sachs_of_congruence (Eventually.of_forall (ray_deriv y))
    (C.cut_near hs.1 hy hs.2)

theorem optical_limit (hy : y ∈ C.U) (ha : C.UnitBasis y a) :
    Tendsto (fun s => s • optical (C.metric a y) (C.form a y) s) (𝓝[>] 0) (𝓝 1) := by
  have h := (limit_inv (C.metric_limit hy ha) (by simp)).mul (C.form_limit hy ha)
  simp only [show (1 : Screen)⁻¹ = 1 by simp, one_mul] at h
  apply h.congr'
  filter_upwards [C.regular_near hy ha] with s hs
  have e : s⁻¹ = (s^2)⁻¹ * s := by have := hs.1.1.ne'; field_simp
  rw [e, ← smul_smul]
  exact (mixed_rescale hs.2.ne' (s • C.form a y s)
    (inv_ne_zero (pow_ne_zero 2 hs.1.1.ne'))).trans (Matrix.mul_smul _ _ _)

theorem rate_limit (hy : y ∈ C.U) (ha : C.UnitBasis y a) :
    Tendsto (fun s => s * rate (optical (C.metric a y) (C.form a y) s)) (𝓝[>] 0) (𝓝 1) := by
  have h := limit_rate (C.optical_limit hy ha)
  rw [show rate 1 = 1 by simp [rate]] at h
  simpa only [rate_smul] using h

theorem shear_prelimit (hy : y ∈ C.U) (ha : C.UnitBasis y a) :
    Tendsto (fun s => s • cutShear (C.metric a y) s) (𝓝[>] 0) (𝓝 0) := by
  have h := (C.optical_limit hy ha).sub ((C.rate_limit hy ha).smul
    (tendsto_const_nhds (x := (1:Screen))))
  rw [one_smul, sub_self] at h
  apply h.congr'
  filter_upwards [C.sachs hy ha] with s hs
  rw [hs.shear_eq, tf, smul_sub, smul_smul]

/-- The derivative at positive cuts tends to the initial right derivative. -/
theorem slope_limit (hy : y ∈ C.U) (ha : C.UnitBasis y a) :
    Tendsto (deriv (area ∘ C.metric a y)) (𝓝[>] 0) (𝓝 1) := by
  have h := (C.rate_limit hy ha).mul (C.area_ratio hy ha)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [C.sachs hy ha,eventually_mem_nhdsWithin] with s hs hp
  have : s ≠ (0:ℝ) := (show 0 < s from hp).ne'
  rw [hs.area_deriv.deriv]
  field_simp

/-- In vacuum the intrinsic curvature observable extends to the actual
spacetime tidal block evaluated in the initial sky frame. -/
theorem curvature_limit (hv : M.IsVacuum) (hy : y ∈ C.U) (ha : C.UnitBasis y a) :
    Tendsto (markedCurvature (C.metric a y)) (𝓝[>] 0) (𝓝 (C.tipBlock a y)) := by
  have h := (limit_inv (C.metric_limit hy ha) (by simp)).mul (C.extreme_limit hy a)
  simp only [show (1 : Screen)⁻¹ = 1 by simp, one_mul] at h
  apply h.congr'
  filter_upwards [C.regular_near hy ha] with s hs
  rw [(C.optical_equations hv hs.1 hy hs.2).2]
  exact mixed_rescale hs.2.ne' _ (inv_ne_zero (pow_ne_zero 2 hs.1.1.ne'))

end Launch
end Vacuum.Geometry
