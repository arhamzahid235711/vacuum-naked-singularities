module

public import Vacuum.Geometry.Lorentz
import Mathlib.Tactic.Ring

/-!
The Levi-Civita connection of a chart metric. Its coefficients are derived
from the Fréchet derivative. Covariant derivatives along a parameterized
map are available also where the map is not an immersion.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Lorentz

open Filter
open scoped Topology

variable (M : Lorentz) {x : Vec}

abbrev Coeff := Vec →L[ℝ] Vec →L[ℝ] Vec
abbrev Tri := Vec →L[ℝ] Bilinear

def swapLast : Bilinear →L[ℝ] Bilinear :=
  (ContinuousLinearMap.flipₗᵢ ℝ Vec Vec ℝ).toContinuousLinearEquiv.toContinuousLinearMap

local instance : NormedAddCommGroup Tri :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Vec) (F := Bilinear)
local instance : NormedSpace ℝ Tri :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := Vec) (F := Bilinear)

def swapFirst : Tri →L[ℝ] Tri :=
  (ContinuousLinearMap.flipₗᵢ ℝ Vec Vec Covec).toContinuousLinearEquiv.toContinuousLinearMap

/-- The Christoffel symbols of the first kind. -/
def lowered (x : Vec) : Tri :=
  let d := fderiv ℝ M.g x
  (1/2 : ℝ) • (d + swapFirst d - swapLast.comp (swapFirst d))

/-- The Christoffel symbols of the second kind. -/
def Γ (x : Vec) : Coeff :=
  (ContinuousLinearMap.compL ℝ Vec Covec Vec (M.sharp x)).comp (M.lowered x)

theorem lowered_apply (x a b c : Vec) :
    M.lowered x a b c = (1/2 : ℝ) *
      (D a M.g x b c + D b M.g x a c - D c M.g x a b) := rfl

theorem Γ_apply (x a b : Vec) :
    M.Γ x a b = M.sharp x (M.lowered x a b) := rfl

theorem koszul (hx : x ∈ M.domain) (a b c : Vec) :
    M.g x (M.Γ x a b) c = (1/2 : ℝ) *
      (D a M.g x b c + D b M.g x a c - D c M.g x a b) := by
  rw [Γ_apply, M.lower_sharp hx, lowered_apply]

theorem Γ_symm (hx : x ∈ M.domain) (a b : Vec) :
    M.Γ x a b = M.Γ x b a := by
  apply M.g_ext hx
  intro c
  rw [M.koszul hx, M.koszul hx, add_comm, M.Dg_symm hx c]

theorem compatibility (hx : x ∈ M.domain) (a b c : Vec) :
    D a M.g x b c = M.g x (M.Γ x a b) c + M.g x b (M.Γ x a c) := by
  rw [M.g_symm hx b, M.koszul hx, M.koszul hx, M.Dg_symm hx a b c,
    M.Dg_symm hx b a c, M.Dg_symm hx c a b]
  ring

/-- Regularity of a field of linear maps can be checked on constant inputs. -/
theorem regular_by_eval {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : Vec → Vec →L[ℝ] W} {n : WithTop ℕ∞}
    (h : ∀ a, ContDiffAt ℝ n (fun y => A y a) x) : ContDiffAt ℝ n A x := by
  have hA : A = fun y => ∑ i, (coord i).smulRight (A y (axis i)) := by
    ext y v
    rw [sum_apply]
    conv_lhs => rw [← vec_expand v, map_sum]
    simp
  rw [hA]
  apply ContDiffAt.sum
  intro i _
  exact contDiffAt_const.smulRight (h _)

theorem Γ_regular (hx : x ∈ M.domain) {n : WithTop ℕ∞}
    (h : ContDiffAt ℝ (n+1) M.g x) : ContDiffAt ℝ n M.Γ x := by
  apply regular_by_eval
  intro a
  apply regular_by_eval
  intro b
  rw [show (fun y => M.Γ y a b) = fun y => M.sharp y (M.lowered y a b) by rfl]
  apply (M.sharp_regular hx (h.of_le le_self_add)).clm_apply
  apply regular_by_eval
  intro c
  simp only [lowered_apply]
  have hs (u v w : Vec) : ContDiffAt ℝ n (fun y => D u M.g y v w) x :=
    ((D_regular u h le_rfl).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  exact contDiffAt_const.mul (((hs a b c).add (hs b a c)).sub (hs c a b))

theorem Γ_c1 (hx : x ∈ M.domain) : ContDiffAt ℝ 1 M.Γ x := by
  apply M.Γ_regular hx
  norm_num
  exact M.regular x hx

theorem Γ_diff (hx : x ∈ M.domain) : DifferentiableAt ℝ M.Γ x :=
  (M.Γ_c1 hx).differentiableAt one_ne_zero

theorem DΓ_symm (hx : x ∈ M.domain) (a b c : Vec) :
    D a M.Γ x b c = D a M.Γ x c b := by
  rw [← D_apply₂_const a (M.Γ_diff hx), ← D_apply₂_const a (M.Γ_diff hx)]
  apply D_congr
  exact (M.isOpen.eventually_mem hx).mono fun _ hy => M.Γ_symm hy b c

@[simp] theorem flat_Γ (x : Vec) : flat.Γ x = 0 := by
  ext a b
  rw [Γ_apply]
  have h : flat.lowered x a b = 0 := by
    ext c
    simp [lowered_apply, flat]
  rw [h, map_zero]
  rfl

section Pullback

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {σ : P → Vec} {p : P}

/-- Covariant differentiation of a vector field along a map, in the
constant parameter direction a. -/
def cov (σ : P → Vec) (a : P) (Y : P → Vec) (p : P) : Vec :=
  D a Y p + M.Γ (σ p) (D a σ p) (Y p)

theorem cov_congr (a : P) {Y Z : P → Vec} (h : Y =ᶠ[𝓝 p] Z) :
    M.cov σ a Y p = M.cov σ a Z p := by
  unfold cov
  rw [D_congr h a, h.self_of_nhds]

@[simp] theorem cov_zero (σ : P → Vec) (a p : P) :
    M.cov σ a (fun _ => 0) p = 0 := by simp [cov]

theorem cov_torsion (hx : σ p ∈ M.domain) (hσ : ContDiffAt ℝ 2 σ p) (a b : P) :
    M.cov σ a (D b σ) p = M.cov σ b (D a σ) p := by
  unfold cov
  rw [D_swap a b hσ, M.Γ_symm hx]

theorem cov_diff (hx : σ p ∈ M.domain) (hσ : ContDiffAt ℝ 2 σ p)
    {Y : P → Vec} (hY : ContDiffAt ℝ 2 Y p) (a : P) :
    DifferentiableAt ℝ (M.cov σ a Y) p := by
  have hc := hσ.differentiableAt (by norm_num)
  exact (D_diff a hY).add (((M.Γ_diff hx).comp p hc).clm_apply
    (D_diff a hσ) |>.clm_apply (hY.differentiableAt (by norm_num)))

/-- Metric pairing of two vector fields along a map. -/
def pair (σ X Y : P → Vec) (p : P) : ℝ := M.g (σ p) (X p) (Y p)

theorem pair_diff (hx : σ p ∈ M.domain) (hσ : DifferentiableAt ℝ σ p)
    {X Y : P → Vec} (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) :
    DifferentiableAt ℝ (M.pair σ X Y) p :=
  (((M.g_diff hx).comp p hσ).clm_apply hX).clm_apply hY

/-- Metric differentiation for sections along a map. -/
theorem D_pair (hx : σ p ∈ M.domain) (hσ : DifferentiableAt ℝ σ p)
    {X Y : P → Vec} (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) (a : P) :
    D a (M.pair σ X Y) p =
      M.pair σ (M.cov σ a X) Y p + M.pair σ X (M.cov σ a Y) p := by
  change D a (fun y => (M.g ∘ σ) y (X y) (Y y)) p = _
  rw [D_apply₂ a ((M.g_diff hx).comp p hσ) hX hY, D_comp a (M.g_diff hx) hσ,
    M.compatibility hx]
  simp only [pair, cov, Function.comp_apply, map_add, add_apply]
  ring

end Pullback

end Vacuum.Geometry.Lorentz
