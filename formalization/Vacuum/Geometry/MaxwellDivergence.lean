module

public import Vacuum.Geometry.OperatorCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Geometric divergence of the two-form energy current, including a varying
multiplier. The alternating and contracted derivatives of the form are
the only derivatives of the form remaining in the final identity.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Lorentz

open Filter
open scoped Topology

variable (M : Lorentz) {x : Vec} {A : Vec → Operator} {T : Vec → Vec}

/-- Divergence of a vector field. -/
def divergence (X : Vec → Vec) (x : Vec) : ℝ :=
  ∑ i, M.cov id (axis i) X x i

/-- Trace of u ↦ (∇ᵤ A)v. For F(v,w)=g(Av,w) this is the contraction
of the second covariant slot of F with the derivative. -/
def formDiv (A : Vec → Operator) (x v : Vec) : ℝ :=
  ∑ i, M.nablaOp A x (axis i) v i

/-- Cyclic expression for the exterior derivative of the two-form. -/
def formCurl (A : Vec → Operator) (x u v w : Vec) : ℝ :=
  M.g x (M.nablaOp A x u v) w + M.g x (M.nablaOp A x v w) u +
    M.g x (M.nablaOp A x w u) v

theorem form_diff (hx : x ∈ M.domain) (ha : DifferentiableAt ℝ A x) (v w : Vec) :
    DifferentiableAt ℝ (fun y => M.form y (A y) v w) x :=
  ((M.g_diff hx).clm_apply (ha.clm_apply (differentiableAt_const v))).clm_apply
    (differentiableAt_const w)

theorem D_form (hx : x ∈ M.domain) (ha : DifferentiableAt ℝ A x) (u v w : Vec) :
    D u (fun y => M.form y (A y) v w) x =
      M.g x (M.nablaOp A x u v) w + M.form x (A x) (M.Γ x u v) w +
      M.form x (A x) v (M.Γ x u w) := by
  unfold form
  rw [D_apply₂ u (M.g_diff hx) (ha.clm_apply (differentiableAt_const v))
    (differentiableAt_const w), D_apply_const u ha, D_const, map_zero,
    M.compatibility hx, nablaOp_apply]
  simp only [map_add, add_apply, map_sub, sub_apply]
  ring

theorem nablaOp_skew (hx : x ∈ M.domain) (ha : DifferentiableAt ℝ A x)
    (h : ∀ᶠ y in 𝓝 x, M.Skew y (A y)) (u : Vec) : M.Skew x (M.nablaOp A x u) := by
  intro v w
  have e : (fun y => M.form y (A y) v w + M.form y (A y) w v) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h,M.isOpen.eventually_mem hx] with y hy hy'
    rw [hy.flip hy' v w, neg_add_cancel]
  have d := D_congr e u
  rw [D_add u (M.form_diff hx ha _ _) (M.form_diff hx ha _ _), D_const,
    M.D_form hx ha, M.D_form hx ha, h.self_of_nhds.flip hx (M.Γ x u w) v,
    h.self_of_nhds.flip hx w (M.Γ x u v)] at d
  rw [M.g_symm hx v]
  linear_combination d

/-- The cyclic derivative can equivalently be calculated by alternation
of the ordinary coordinate derivatives, since Γ is torsion free. -/
theorem curl_eq_D (hx : x ∈ M.domain) (ha : DifferentiableAt ℝ A x)
    (h : M.Skew x (A x)) (u v w : Vec) :
    M.formCurl A x u v w =
      D u (fun y => M.form y (A y) v w) x + D v (fun y => M.form y (A y) w u) x +
      D w (fun y => M.form y (A y) u v) x := by
  rw [formCurl, M.D_form hx ha, M.D_form hx ha, M.D_form hx ha,
    M.Γ_symm hx u v, M.Γ_symm hx v w, M.Γ_symm hx w u,
    h.flip hx (M.Γ x v u) w, h.flip hx (M.Γ x w v) u, h.flip hx (M.Γ x u w) v]
  ring

/-- Contract the cyclic equation against A. The two equal terms are
identified by taking a trace in the raised basis and cyclically commuting
the resulting endomorphisms. -/
theorem contracted_curl (hx : x ∈ M.domain) (ha : DifferentiableAt ℝ A x)
    (h : ∀ᶠ y in 𝓝 x, M.Skew y (A y)) (V : Vec) :
    ∑ i, M.formCurl A x (axis i) V (A x (M.raised x i)) =
      operatorTrace ((M.nablaOp A x V).comp (A x)) -
      2 * ∑ i, A x (M.nablaOp A x (axis i) V) i := by
  let B := M.nablaOpRight A x V
  have h₁ (i : Fin 4) :
      M.g x (M.nablaOp A x (axis i) V) (A x (M.raised x i)) =
        -A x (M.nablaOp A x (axis i) V) i := by
    rw [eq_neg_of_add_eq_zero_right (h.self_of_nhds _ _), M.g_symm hx, M.raised_pair hx]
  have h₂ : ∑ i, M.g x (M.nablaOp A x V (A x (M.raised x i))) (axis i) =
      operatorTrace ((M.nablaOp A x V).comp (A x)) :=
    M.raised_trace hx ((M.nablaOp A x V).comp (A x)).toLinearMap
  have h₃ (i : Fin 4) :
      M.g x (M.nablaOp A x (A x (M.raised x i)) (axis i)) V =
      -M.g x (B (A x (M.raised x i))) (axis i) := by
    rw [eq_neg_of_add_eq_zero_left (M.nablaOp_skew hx ha h _ _ _), M.g_symm hx]
    rfl
  have h₄ : ∑ i, M.g x (B (A x (M.raised x i))) (axis i) =
      ∑ i, A x (M.nablaOp A x (axis i) V) i :=
    (M.raised_trace hx (B.comp (A x).toLinearMap)).trans
      (trace_product B (A x).toLinearMap)
  simp only [formCurl, h₁, h₃, Finset.sum_add_distrib, Finset.sum_neg_distrib, h₂, h₄]
  ring

theorem div_four_diff {f : Vec → ℝ} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => f y / 4) x := by
  simp only [div_eq_mul_inv]
  exact hf.fun_mul (differentiableAt_const _)

theorem stressCurrent_diff (ha : DifferentiableAt ℝ A x) (ht : DifferentiableAt ℝ T x) :
    DifferentiableAt ℝ (fun y => stressCurrent (A y) (T y)) x :=
  (ha.clm_apply (ha.clm_apply ht)).fun_sub
    ((div_four_diff (operatorTrace_diff (ha.clm_comp ha))).fun_smul ht)

theorem cov_stressCurrent (ha : DifferentiableAt ℝ A x) (ht : DifferentiableAt ℝ T x)
    (u : Vec) :
    M.cov id u (fun y => stressCurrent (A y) (T y)) x =
      M.nablaOp A x u (A x (T x)) + A x (M.nablaOp A x u (T x)) -
      (D u (fun y => operatorTrace ((A y).comp (A y))) x / 4) • T x +
      stressCurrent (A x) (M.cov id u T x) := by
  have hc := operatorTrace_diff (ha.clm_comp ha)
  have hd : D u (fun y => operatorTrace ((A y).comp (A y)) / 4) x =
      D u (fun y => operatorTrace ((A y).comp (A y))) x / 4 := by
    simp only [div_eq_mul_inv]
    rw [D, fderiv_mul_const hc, smul_apply, smul_eq_mul, mul_comm]
    rfl
  unfold stressCurrent
  rw [M.cov_sub (ha.clm_apply (ha.clm_apply ht)) ((div_four_diff hc).fun_smul ht),
    M.cov_apply ha (ha.clm_apply ht), M.cov_apply ha ht, M.cov_smul (div_four_diff hc) ht, hd,
    map_add]
  abel

/-- Lower-order deformation term of the multiplier. -/
def deformation (A : Operator) (T : Vec → Vec) (x : Vec) : ℝ :=
  ∑ i, stressCurrent A (M.cov id (axis i) T x) i

/-- Exact divergence identity for the future energy current. The curl
and divergence occur with compatible signs for F(u,v)=g(Au,v). -/
theorem stress_divergence (hx : x ∈ M.domain) (ha : DifferentiableAt ℝ A x)
    (ht : DifferentiableAt ℝ T x) (h : ∀ᶠ y in 𝓝 x, M.Skew y (A y)) :
    M.divergence (fun y => stressCurrent (A y) (T y)) x =
      M.formDiv A x (A x (T x)) -
      (∑ i, M.formCurl A x (axis i) (T x) (A x (M.raised x i))) / 2 +
      M.deformation (A x) T x := by
  have he (f : Vec → ℝ) :
      ∑ i, D (axis i) f x / 4 * T x i = D (T x) f x / 4 := by
    have hz (i : Fin 4) : D (axis i) f x / 4 * T x i =
        D (axis i) f x * T x i * (4:ℝ)⁻¹ := by ring
    simp_rw [hz]
    rw [← Finset.sum_mul,div_eq_mul_inv]
    exact congrArg (· * (4:ℝ)⁻¹) (sum_diagonal (fderiv ℝ f x) (T x))
  rw [divergence, M.contracted_curl hx ha h, formDiv, deformation]
  simp only [M.cov_stressCurrent ha ht, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [he, M.D_trace_square ha]
  ring

/-- For a source-free form and a parallel multiplier the current is conserved. -/
theorem stress_conserved (hx : x ∈ M.domain) (ha : DifferentiableAt ℝ A x)
    (ht : DifferentiableAt ℝ T x) (h : ∀ᶠ y in 𝓝 x, M.Skew y (A y))
    (hd : ∀ v, M.formDiv A x v = 0) (hc : ∀ u v w, M.formCurl A x u v w = 0)
    (hp : ∀ u, M.cov id u T x = 0) :
    M.divergence (fun y => stressCurrent (A y) (T y)) x = 0 := by
  rw [M.stress_divergence hx ha ht h]
  simp [hd,hc,deformation,hp,stressCurrent]

end Vacuum.Geometry.Lorentz
