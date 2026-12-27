module

public import Vacuum.Geometry.DirectionMetric
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The moving conjugate normal at the vertex of an affine cone. Normalizing
the Jacobi fields rather than the metric inverse avoids singular products.
No choice of angular frame at neighboring directions is involved.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Set Filter
open scoped Topology

namespace Lorentz

variable (M : Lorentz) {I : Type*} {l : Filter I}
    {X K W : I → Vec} {J : I → Fin 2 → Vec} {x k w : Vec} {j : Fin 2 → Vec}

theorem gram_limit (hx : x ∈ M.domain) (hX : Tendsto X l (𝓝 x))
    (hJ : ∀ i, Tendsto (fun t => J t i) l (𝓝 (j i))) :
    Tendsto (fun t => M.gram (X t) (J t)) l (𝓝 (M.gram x j)) := by
  apply screen_limit
  intro i m
  exact tendsto_apply (tendsto_apply ((M.g_diff hx).continuousAt.tendsto.comp hX)
    (hJ i)) (hJ m)

theorem project_limit (hx : x ∈ M.domain) (hd : (M.gram x j).det ≠ 0)
    (hX : Tendsto X l (𝓝 x)) (hW : Tendsto W l (𝓝 w))
    (hJ : ∀ i, Tendsto (fun t => J t i) l (𝓝 (j i))) :
    Tendsto (fun t => M.project (X t) (J t) (W t)) l (𝓝 (M.project x j w)) := by
  have hh (i m : Fin 2) := (limit_entry (limit_inv (M.gram_limit hx hX hJ) hd) i m).mul
    (tendsto_apply (tendsto_apply ((M.g_diff hx).continuousAt.tendsto.comp hX) (hJ m)) hW)
  have hdual (i : Fin 2) :
      Tendsto (fun t => M.screenDual (X t) (J t) i (W t)) l (𝓝 (M.screenDual x j i w)) := by
    simp only [screenDual_apply, Fin.sum_univ_two]
    exact (hh i 0).add (hh i 1)
  simp only [project, Fin.sum_univ_two]
  exact ((hdual 0).smul (hJ 0)).add ((hdual 1).smul (hJ 1))

theorem conjugate_limit (hs : M.IsScreen x k j)
    (hX : Tendsto X l (𝓝 x)) (hK : Tendsto K l (𝓝 k))
    (hJ : ∀ i, Tendsto (fun t => J t i) l (𝓝 (j i))) :
    Tendsto (fun t => M.conjugate (X t) (K t) (J t)) l (𝓝 (M.conjugate x k j)) := by
  have hs' := M.sharp_regular hs.at_point (M.regular x hs.at_point)
  have hw := tendsto_apply (hs'.continuousAt.tendsto.comp hX)
    ((seed_diff hs.nz).continuousAt.tendsto.comp hK)
  have hv := hw.sub (M.project_limit hs.at_point hs.regular hX hw hJ)
  have hg := (M.g_diff hs.at_point).continuousAt.tendsto.comp hX
  exact hv.add (((tendsto_apply (tendsto_apply hg hv) hv).mul_const ((4:ℝ)⁻¹)).smul hK)

theorem conjugate_rescale (hs : M.IsScreen x k j) {r : ℝ} (hr : r ≠ 0) :
    M.conjugate x k (fun i => r • j i) = M.conjugate x k j := by
  have he : M.gram x (fun i => r • j i) = (r*r) • M.gram x j := by
    ext i m
    simp only [gram, map_smul, smul_apply, smul_smul, Matrix.smul_apply]
  have h' : M.IsScreen x k (fun i => r • j i) := by
    refine ⟨hs.at_point,hs.nz,hs.null,?_,?_⟩
    · intro i
      simp [hs.orth]
    · rw [he, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hr hr)) hs.regular
  apply h'.partner_unique h'.conjugate_partner
  have n := hs.conjugate_partner
  exact ⟨n.paired,n.null,fun i => by simp [n.orth]⟩

end Lorentz

namespace Launch

variable {M : Lorentz} (C : Launch M) {y : Label} {a : Fin 2 → Label}

def initialOther (y : Label) : Vec := C.E ((2:ℝ) • axis 0 - C.sky y)

theorem sky_time_deriv (hy : y ∈ C.U) (b : Label) : D b C.sky y 0 = 0 := by
  have h : (fun z => C.sky z 0) =ᶠ[𝓝 y] fun _ => 1 :=
    (C.open_labels.eventually_mem hy).mono fun _ hz => C.time _ hz
  have e := D_congr h b
  change D b (coord 0 ∘ C.sky) y = _ at e
  rw [D_comp b (coord 0).differentiableAt (C.sky_diff hy), D_const, D,
    (coord 0).hasFDerivAt.fderiv] at e
  exact e

theorem sky_light_deriv (hy : y ∈ C.U) (b : Label) :
    minkowski (D b C.sky y) (C.sky y) = 0 := by
  have h : (fun z => minkowski (C.sky z) (C.sky z)) =ᶠ[𝓝 y] fun _ => 0 :=
    (C.open_labels.eventually_mem hy).mono fun _ hz => C.light _ hz
  have e := D_congr h b
  rw [D_apply₂ b (differentiableAt_const minkowski) (C.sky_diff hy) (C.sky_diff hy),
    D_const, D_const, zero_apply, zero_apply, zero_add, minkowski_symm (C.sky y)] at e
  linear_combination e / 2

theorem initial_screen (hy : y ∈ C.U) (hq : 0 < (C.directionMetric a y).det) :
    M.IsScreen C.o (C.E (C.sky y)) (C.initialJacobi a y) := by
  have hk := C.K_zero_ne hy
  unfold K at hk
  rw [C.velocity y hy] at hk
  refine ⟨C.vertex_in hy,hk,?_,?_,?_⟩
  · rw [C.ortho, C.light y hy]
  · intro i
    rw [initialJacobi, C.ortho, C.sky_light_deriv hy]
  · rw [← C.directionMetric_eq]
    exact hq.ne'

theorem initial_partner (hy : y ∈ C.U) (a : Fin 2 → Label) :
    M.IsPartner C.o (C.E (C.sky y)) (C.initialOther y) (C.initialJacobi a y) := by
  have ht : minkowski (C.sky y) (axis 0) = -1 := by
    simp [minkowski_axis, sign, C.time y hy]
  have ht' := (minkowski_symm (axis 0) (C.sky y)).trans ht
  have hu : minkowski (axis 0) (axis 0) = -1 := by simp [minkowski_axis, sign]
  unfold initialOther initialJacobi
  refine ⟨?_,?_,?_⟩
  · rw [C.ortho]
    norm_num [C.light y hy, ht]
  · rw [C.ortho]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, C.light y hy, ht, ht', hu]
    ring
  · intro i
    rw [C.ortho, map_sub, map_smul, minkowski_axis,
      C.sky_time_deriv hy, C.sky_light_deriv hy]
    simp

theorem otherNormal_limit (hy : y ∈ C.U) (hq : 0 < (C.directionMetric a y).det) :
    Tendsto (fun t => C.otherNormal a (t,y)) (𝓝[>] 0) (𝓝 (C.initialOther y)) := by
  have hs := C.initial_screen hy hq
  rw [← hs.partner_unique hs.conjugate_partner (C.initial_partner hy a)]
  have h := M.conjugate_limit hs (J := fun t i => t⁻¹ • C.J (a i) (t,y))
    (C.position_limit hy) (C.velocity_limit hy) (fun i => C.J_ratio hy (a i))
  apply h.congr'
  filter_upwards [C.regular_sky hy hq] with t ht
  exact M.conjugate_rescale ht.cut.screen (inv_ne_zero ht.1.1.ne')

theorem zeta_limit (hy : y ∈ C.U) (hq : 0 < (C.directionMetric a y).det) (i : Fin 2) :
    Tendsto (fun t => C.zeta a i (t,y)) (𝓝[>] 0) (𝓝 0) := by
  have hg := (M.g_diff (C.vertex_in hy)).continuousAt.tendsto.comp (C.position_limit hy)
  have h := (tendsto_apply (tendsto_apply hg (C.otherNormal_limit hy hq))
    (C.cov_J_limit hy (a i))).const_mul (1/2:ℝ)
  have hz := (M.g_symm (C.vertex_in hy) (C.initialOther y) _).trans
    ((C.initial_partner hy a).orth i)
  unfold initialJacobi at hz
  rw [hz, mul_zero] at h
  exact h

end Launch
end Vacuum.Geometry
