module

public import Vacuum.Geometry.Directional

/-!
A coordinate spacetime is an open part of real four-space with a classical
Lorentz metric. Signature is required pointwise, without a preferred gauge
for the witnessing orthonormal frames. No curvature hypothesis is used here.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Filter
open scoped Topology

abbrev Vec := Fin 4 → ℝ
abbrev Covec := Vec →L[ℝ] ℝ
abbrev Bilinear := Vec →L[ℝ] Covec

def axis (i : Fin 4) : Vec := Pi.single i 1
def coord (i : Fin 4) : Covec := ContinuousLinearMap.proj i
def sign (i : Fin 4) : ℝ := if i = 0 then -1 else 1

@[simp] theorem coord_apply (i : Fin 4) (x : Vec) : coord i x = x i := rfl

@[simp] theorem axis_apply (i j : Fin 4) : axis i j = if j = i then 1 else 0 :=
  Pi.single_apply i 1 j

@[simp] theorem sign_mul_sign (i : Fin 4) : sign i * sign i = 1 := by
  by_cases h : i = 0 <;> simp [sign, h]

theorem vec_expand (x : Vec) : ∑ i, x i • axis i = x := by
  ext j
  simp [Finset.sum_apply]

def minkowski : Bilinear :=
  ∑ i, sign i • (coord i).smulRight (coord i)

theorem minkowski_apply (x y : Vec) :
    minkowski x y = ∑ i, sign i * x i * y i := by
  simp [minkowski, Fin.sum_univ_four, mul_assoc]

theorem minkowski_symm (x y : Vec) : minkowski x y = minkowski y x := by
  simp only [minkowski_apply, mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (x i)]

theorem minkowski_axis (x : Vec) (i : Fin 4) : minkowski x (axis i) = sign i * x i := by
  simp [minkowski_apply]

/-- Inverse of lowering in the model frame. -/
def minkowskiSharp : Covec →L[ℝ] Vec :=
  ContinuousLinearMap.pi fun i =>
    sign i • (ContinuousLinearMap.apply ℝ ℝ (axis i) : Covec →L[ℝ] ℝ)

theorem minkowskiSharp_apply (ℓ : Covec) (i : Fin 4) :
    minkowskiSharp ℓ i = sign i * ℓ (axis i) := rfl

theorem minkowski_left (x : Vec) : minkowskiSharp (minkowski x) = x := by
  ext i
  rw [minkowskiSharp_apply, minkowski_axis, ← mul_assoc, sign_mul_sign, one_mul]

theorem minkowski_right (ℓ : Covec) : minkowski (minkowskiSharp ℓ) = ℓ := by
  apply ContinuousLinearMap.ext
  intro x
  rw [minkowski_apply]
  conv_rhs => rw [← vec_expand x, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [minkowskiSharp_apply, ← mul_assoc, sign_mul_sign, one_mul, map_smul, smul_eq_mul,
    mul_comm]

def minkowskiEquiv : Vec ≃L[ℝ] Covec where
  toFun := minkowski
  invFun := minkowskiSharp
  map_add' := map_add minkowski
  map_smul' := map_smul minkowski
  left_inv := minkowski_left
  right_inv := minkowski_right
  continuous_toFun := minkowski.continuous
  continuous_invFun := minkowskiSharp.continuous

/-- A classical metric in one spacetime chart. Regularity and signature are
required only on the indicated open domain. -/
structure Lorentz where
  domain : Set Vec
  isOpen : IsOpen domain
  g : Vec → Bilinear
  regular : ∀ x ∈ domain, ContDiffAt ℝ 2 g x
  tetrad : ∀ x ∈ domain, ∃ E : Vec ≃L[ℝ] Vec, ∀ a b, g x (E a) (E b) = minkowski a b

namespace Lorentz

variable (M : Lorentz) {x : Vec}

def flat : Lorentz where
  domain := Set.univ
  isOpen := isOpen_univ
  g := fun _ => minkowski
  regular := fun _ _ => contDiffAt_const
  tetrad := fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ Vec, fun _ _ => rfl⟩

theorem g_symm (hx : x ∈ M.domain) (u v : Vec) : M.g x u v = M.g x v u := by
  obtain ⟨E,hE⟩ := M.tetrad x hx
  obtain ⟨a,rfl⟩ := E.surjective u
  obtain ⟨b,rfl⟩ := E.surjective v
  rw [hE, hE, minkowski_symm]

theorem g_equiv (hx : x ∈ M.domain) :
    ∃ e : Vec ≃L[ℝ] Covec, M.g x = e.toContinuousLinearMap := by
  obtain ⟨E,hE⟩ := M.tetrad x hx
  refine ⟨(E.symm.trans minkowskiEquiv).trans
    (E.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)), ?_⟩
  ext u v
  change M.g x u v = minkowski (E.symm u) (E.symm v)
  rw [← hE, E.apply_symm_apply, E.apply_symm_apply]

/-- Index raising is computed from g, with no inverse field supplied. -/
def sharp (x : Vec) : Covec →L[ℝ] Vec := (M.g x).inverse

theorem lower_sharp (hx : x ∈ M.domain) (a : Covec) :
    M.g x (M.sharp x a) = a := by
  obtain ⟨e,he⟩ := M.g_equiv hx
  unfold sharp
  rw [he, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply a

theorem sharp_lower (hx : x ∈ M.domain) (u : Vec) :
    M.sharp x (M.g x u) = u := by
  obtain ⟨e,he⟩ := M.g_equiv hx
  unfold sharp
  rw [he, ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply u

theorem g_ext (hx : x ∈ M.domain) {u v : Vec} (h : ∀ w, M.g x u w = M.g x v w) :
    u = v := by
  have he : M.g x u = M.g x v := ContinuousLinearMap.ext h
  rw [← M.sharp_lower hx u, he, M.sharp_lower hx]

theorem sharp_regular (hx : x ∈ M.domain) {n : WithTop ℕ∞}
    (h : ContDiffAt ℝ n M.g x) : ContDiffAt ℝ n M.sharp x := by
  have h' : ContDiffAt ℝ n ContinuousLinearMap.inverse (M.g x) := by
    obtain ⟨e,he⟩ := M.g_equiv hx
    rw [he]
    exact contDiffAt_map_inverse e
  exact h'.comp x h

theorem g_diff (hx : x ∈ M.domain) : DifferentiableAt ℝ M.g x :=
  (M.regular x hx).differentiableAt (by norm_num)

theorem Dg_symm (hx : x ∈ M.domain) (a u v : Vec) :
    D a M.g x u v = D a M.g x v u := by
  rw [← D_apply₂_const a (M.g_diff hx), ← D_apply₂_const a (M.g_diff hx)]
  apply D_congr
  exact (M.isOpen.eventually_mem hx).mono fun _ hy => M.g_symm hy u v

end Lorentz
end Vacuum.Geometry
