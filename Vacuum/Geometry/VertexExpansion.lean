module

public import Vacuum.Geometry.VertexLimits
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Leading vertex asymptotics along each marked ray in vacuum. The incoming
boundary term for the shear equation is proved zero, by the first variation
of the geodesics. No derivatives of curvature or Taylor expansions are assumed.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Set Filter
open scoped Topology

theorem positive_zero : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

/-- Integrate a leading power on a punctured half interval. -/
theorem power_limit {f df : ℝ → ℝ} {v : ℝ} {k : ℕ}
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hd : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt f (df t) t)
    (h : Tendsto (fun t => df t / t^k) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun t => f t / t^(k+1)) (𝓝[>] 0) (𝓝 (v / (k+1:ℝ))) := by
  apply HasDerivAt.lhopital_zero_nhdsGT hd (Eventually.of_forall (hasDerivAt_pow (k+1)))
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    have : 0 < t := ht
    positivity
  · exact h0
  · simpa only [zero_pow (Nat.succ_ne_zero k)] using positive_zero.pow (k+1)
  · apply (h.div_const (k+1:ℝ)).congr'
    filter_upwards with t
    rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, div_div, mul_comm]

theorem screen_power_limit {f df : ℝ → Screen} {v : Screen} {k : ℕ}
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hd : ∀ᶠ t in 𝓝[>] (0:ℝ), HasScreenDerivAt f (df t) t)
    (h : Tendsto (fun t => (t^k)⁻¹ • df t) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun t => (t^(k+1))⁻¹ • f t) (𝓝[>] 0) (𝓝 ((k+1:ℝ)⁻¹ • v)) := by
  apply screen_limit
  intro i j
  have h1 : Tendsto (fun t => df t i j / t^k) (𝓝[>] 0) (𝓝 (v i j)) := by
    simpa only [Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul] using limit_entry h i j
  have h2 := power_limit (f := fun t => f t i j) (df := fun t => df t i j)
    (limit_entry h0 i j) (hd.mono fun _ hs => hs i j) h1
  simpa only [Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul] using h2

/-- Eliminate the singular expansion coefficient by the exact area weight. -/
theorem SachsAt.weighted_shear {G H : ℝ → Screen} {A : Screen} {s : ℝ}
    (h : SachsAt G H A s) :
    HasScreenDerivAt (fun t => area (G t)^2 • cutShear G t)
      (area (G s)^2 • (-markedCurvature G s)) s := by
  have hd := h.shear_deriv.smul (h.area_deriv.fun_pow 2)
  rw [h.curvature_eq_tf]
  convert hd using 1 <;> try rfl
  ext i j
  simp only [Function.comp_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.sub_apply, Matrix.neg_apply]
  norm_num
  ring

namespace Launch

variable {M : Lorentz} (C : Launch M) {y : Label} {a : Fin 2 → Label}

theorem weighted_zero (hy : y ∈ C.U) (ha : C.UnitBasis y a) :
    Tendsto (fun t => area (C.metric a y t)^2 • cutShear (C.metric a y) t)
      (𝓝[>] 0) (𝓝 0) := by
  have h := (positive_zero.mul ((C.area_ratio hy ha).pow 2)).smul (C.shear_prelimit hy ha)
  rw [smul_zero] at h
  apply h.congr'
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have : t ≠ (0:ℝ) := (show 0 < t from ht).ne'
  rw [smul_smul]
  congr 1
  field_simp

theorem weighted_limit (hv : M.IsVacuum) (hy : y ∈ C.U) (ha : C.UnitBasis y a) :
    Tendsto (fun t => (t^3)⁻¹ • area (C.metric a y t)^2 • cutShear (C.metric a y) t)
      (𝓝[>] 0) (𝓝 ((3:ℝ)⁻¹ • (-C.tipBlock a y))) := by
  have h := ((C.area_ratio hy ha).pow 2).smul (C.curvature_limit hv hy ha).neg
  rw [one_pow, one_smul] at h
  have h' : Tendsto (fun t => (t^2)⁻¹ • area (C.metric a y t)^2 •
      (-markedCurvature (C.metric a y) t)) (𝓝[>] 0) (𝓝 (-C.tipBlock a y)) := by
    apply h.congr'
    filter_upwards with t
    rw [smul_smul, div_pow, div_eq_inv_mul]
  have hr := screen_power_limit (C.weighted_zero hy ha)
    ((C.sachs hy ha).mono fun _ hs => hs.weighted_shear) h'
  norm_num at hr ⊢
  exact hr

/-- S(t)/t tends to −A(0)/3 in the marked direction basis. -/
theorem shear_limit (hv : M.IsVacuum) (hy : y ∈ C.U) (ha : C.UnitBasis y a) :
    Tendsto (fun t => t⁻¹ • cutShear (C.metric a y) t)
      (𝓝[>] 0) (𝓝 ((3:ℝ)⁻¹ • (-C.tipBlock a y))) := by
  have h := (((C.area_ratio hy ha).pow 2).inv₀ (by simp)).smul (C.weighted_limit hv hy ha)
  rw [one_pow, inv_one, one_smul] at h
  apply h.congr'
  filter_upwards [C.regular_near hy ha] with t ht
  have := ht.1.1.ne'
  have := (area_pos ht.2).ne'
  rw [smul_smul, smul_smul]
  congr 1
  field_simp

theorem shear_zero (hv : M.IsVacuum) (hy : y ∈ C.U) (ha : C.UnitBasis y a) :
    Tendsto (cutShear (C.metric a y)) (𝓝[>] 0) (𝓝 0) := by
  have h := positive_zero.smul (C.shear_limit hv hy ha)
  rw [zero_smul] at h
  apply h.congr'
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  exact smul_inv_smul₀ (show 0 < t from ht).ne' _

/-- The derivative at positive cuts has a limit as well. -/
theorem dshear_limit (hv : M.IsVacuum) (hy : y ∈ C.U) (ha : C.UnitBasis y a) :
    Tendsto (sdiff (cutShear (C.metric a y))) (𝓝[>] 0)
      (𝓝 ((3:ℝ)⁻¹ • (-C.tipBlock a y))) := by
  have h := (C.curvature_limit hv hy ha).neg.sub
    (((tendsto_const_nhds (x := (2:ℝ))).mul (C.rate_limit hy ha)).smul
      (C.shear_limit hv hy ha))
  have e : ∀ X : Screen, -X - (2*1:ℝ) • (3:ℝ)⁻¹ • (-X) = (3:ℝ)⁻¹ • (-X) := by
    intro X
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  rw [e] at h
  apply h.congr'
  filter_upwards [C.sachs hy ha,eventually_mem_nhdsWithin] with t ht ht'
  have hn := (show 0 < t from ht').ne'
  rw [ht.shear_deriv.sdiff_eq, ht.curvature_eq_tf, smul_smul]
  congr 2
  field_simp

/-- The leading trace of the square is computed in the correct mixed basis. -/
theorem shear_energy_limit (hv : M.IsVacuum) (hy : y ∈ C.U) (ha : C.UnitBasis y a) :
    let S := cutShear (C.metric a y)
    let A := C.tipBlock a y
    Tendsto (fun t => (S t * S t).trace / t^2) (𝓝[>] 0) (𝓝 ((A * A).trace / 9)) := by
  dsimp only
  have h := C.shear_limit hv hy ha
  have hh := ((continuous_id (X := Screen) |>.matrix_trace).tendsto _).comp (h.mul h)
  have e : ∀ X : Screen, ((3:ℝ)⁻¹ • (-X) * (3:ℝ)⁻¹ • (-X)).trace = (X * X).trace / 9 := by
    intro X
    rw [Matrix.smul_mul, Matrix.mul_smul, neg_mul_neg, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  change Tendsto (fun t => (t⁻¹ • cutShear (C.metric a y) t *
    t⁻¹ • cutShear (C.metric a y) t).trace) _ (𝓝 _) at hh
  rw [id_eq, e] at hh
  apply hh.congr'
  filter_upwards with t
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← sq, inv_pow, div_eq_inv_mul]

theorem acceleration_limit (hv : M.IsVacuum) (hy : y ∈ C.U) (ha : C.UnitBasis y a) :
    let φ := area ∘ C.metric a y
    let A := C.tipBlock a y
    Tendsto (fun t => deriv (deriv φ) t / t^3) (𝓝[>] 0) (𝓝 (-(A * A).trace / 18)) := by
  dsimp only
  have h := ((tendsto_const_nhds (x := -(1/2:ℝ))).mul (C.shear_energy_limit hv hy ha)).mul
    (C.area_ratio hy ha)
  rw [show ∀ x : ℝ, -(1/2) * (x/9) * 1 = -x/18 from fun _ => by ring] at h
  apply h.congr'
  filter_upwards [C.regular_near hy ha] with t ht
  rw [(C.optical_equations hv ht.1 hy ht.2).1.deriv]
  simp only [Function.comp_apply, div_eq_mul_inv]
  ring

theorem slope_deviation_limit (hv : M.IsVacuum) (hy : y ∈ C.U) (ha : C.UnitBasis y a) :
    let φ := area ∘ C.metric a y
    let A := C.tipBlock a y
    Tendsto (fun t => (deriv φ t - 1) / t^4) (𝓝[>] 0) (𝓝 (-(A * A).trace / 72)) := by
  dsimp only
  have h0 := (C.slope_limit hy ha).sub (tendsto_const_nhds (x := 1))
  rw [sub_self] at h0
  have hd := (C.regular_near hy ha).mono fun _ ht =>
    (C.optical_equations hv ht.1 hy ht.2).1.differentiableAt.hasDerivAt.sub_const 1
  have h := power_limit h0 hd (C.acceleration_limit hv hy ha)
  rw [show ∀ x : ℝ, -x/18 / ((↑(3:ℕ):ℝ)+1) = -x/72 from fun _ => by norm_num; ring] at h
  exact h

/-- The first area-radius correction in a vacuum spacetime is fifth order. -/
theorem area_deviation_limit (hv : M.IsVacuum) (hy : y ∈ C.U) (ha : C.UnitBasis y a) :
    let φ := area ∘ C.metric a y
    let A := C.tipBlock a y
    Tendsto (fun t => (φ t - t) / t^5) (𝓝[>] 0) (𝓝 (-(A * A).trace / 360)) := by
  dsimp only
  have h0 : Tendsto (area ∘ C.metric a y) (𝓝[>] 0) (𝓝 0) := by
    have h := (C.area_ratio hy ha).mul positive_zero
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact div_mul_cancel₀ _ (show 0 < t from ht).ne'
  have hs := h0.sub positive_zero
  rw [sub_self] at hs
  have hd := (C.sachs hy ha).mono fun t ht =>
    ht.area_deriv.differentiableAt.hasDerivAt.sub (hasDerivAt_id' t)
  have h := power_limit hs hd (C.slope_deviation_limit hv hy ha)
  rw [show ∀ x : ℝ, -x/72 / ((↑(4:ℕ):ℝ)+1) = -x/360 from fun _ => by norm_num; ring] at h
  exact h

/-- The direction metric is the continuous normalization of c at the
vertex. We take the positive-side limit, since the formula for c at the
zero matrix is not a valid normalization. -/
theorem conformal_deviation_limit (hv : M.IsVacuum) (hy : y ∈ C.U) (ha : C.UnitBasis y a) :
    Tendsto (fun t => (t^2)⁻¹ • (conformal (C.metric a y t) - 1)) (𝓝[>] 0)
      (𝓝 ((3:ℝ)⁻¹ • (-C.tipBlock a y))) := by
  let G := C.metric a y
  have h0 := (C.conformal_limit hy ha).sub (tendsto_const_nhds (x := (1:Screen)))
  rw [sub_self] at h0
  have hd : ∀ᶠ t in 𝓝[>] (0:ℝ), HasScreenDerivAt (fun s => conformal (G s) - 1)
      ((2:ℝ) • (conformal (G t) * cutShear G t)) t := by
    filter_upwards [C.sachs hy ha] with t ht
    intro i j
    have h := conformal_rate ht.here ht.pos i j
    change HasDerivAt (fun s => conformal (G s) i j)
      (((2:ℝ) • (conformal (G t) * tf (optical G (C.form a y) t))) i j) t at h
    rw [show cutShear G t = _ from ht.shear_eq]
    exact h.sub_const ((1:Screen) i j)
  have hh := (tendsto_const_nhds (x := (2:ℝ))).smul
    ((C.conformal_limit hy ha).mul (C.shear_limit hv hy ha))
  rw [one_mul] at hh
  have h1 : Tendsto (fun t => (t^1)⁻¹ • (2:ℝ) • (conformal (G t) * cutShear G t))
      (𝓝[>] 0) (𝓝 ((2:ℝ) • (3:ℝ)⁻¹ • (-C.tipBlock a y))) := by
    apply hh.congr'
    filter_upwards with t
    rw [pow_one, Matrix.mul_smul, smul_comm]
  have h := screen_power_limit h0 hd h1
  rw [show ((↑(1:ℕ):ℝ)+1) = 2 by norm_num, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at h
  exact h

end Launch
end Vacuum.Geometry
