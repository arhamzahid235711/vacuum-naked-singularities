module

public import Vacuum.Geometry.Connection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
Curvature, Jacobi and the first Bianchi identity. The sign convention is
R(a,b) = [∇a,∇b] − ∇[a,b], so the affine Jacobi acceleration is −R(J,K)K.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Lorentz

open Filter
open scoped Topology

variable (M : Lorentz) {x : Vec}

/-- R(a,b)c, in coordinate components. -/
def R (x a b c : Vec) : Vec :=
  D a M.Γ x b c - D b M.Γ x a c +
    M.Γ x a (M.Γ x b c) - M.Γ x b (M.Γ x a c)

/-- Lowered curvature, with Rm(J,K,J',K) = g(R(J,K)K,J'). -/
def rm (x a b c d : Vec) : ℝ := M.g x (M.R x a b d) c

/-- Trace in the coordinate basis of a ↦ R(a,b)c. -/
def ric (x b c : Vec) : ℝ := ∑ i, M.R x (axis i) b c i

/-- The vacuum Einstein equations with zero cosmological constant. -/
def IsVacuum : Prop := ∀ x ∈ M.domain, ∀ b c, M.ric x b c = 0

@[simp] theorem flat_R (x a b c : Vec) : flat.R x a b c = 0 := by
  have h : flat.Γ = fun _ => 0 := funext flat_Γ
  simp [R, h]

theorem flat_vacuum : flat.IsVacuum := by
  intro x _ b c
  simp [ric]

theorem R_skew (x a b c : Vec) : M.R x a b c = - M.R x b a c := by
  unfold R
  abel

@[simp] theorem R_refl (x a c : Vec) : M.R x a a c = 0 := by
  simp [R]

theorem rm_skew (x a b c d : Vec) : M.rm x a b c d = - M.rm x b a c d := by
  unfold rm
  rw [M.R_skew, map_neg, neg_apply]

/-- The first Bianchi identity uses torsion freedom, including its derivative. -/
theorem first_bianchi (hx : x ∈ M.domain) (a b c : Vec) :
    M.R x a b c + M.R x b c a + M.R x c a b = 0 := by
  unfold R
  rw [M.DΓ_symm hx a b c, M.DΓ_symm hx b c a, M.DΓ_symm hx c a b,
    M.Γ_symm hx a b, M.Γ_symm hx b c, M.Γ_symm hx c a]
  abel

section Pullback

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {σ : P → Vec} {p : P}

/-- All coefficient and variation terms in a second covariant derivative. -/
theorem cov_cov (hx : σ p ∈ M.domain) (hσ : ContDiffAt ℝ 2 σ p)
    {Y : P → Vec} (hY : ContDiffAt ℝ 2 Y p) (a b : P) :
    M.cov σ a (M.cov σ b Y) p =
      D a (D b Y) p +
      (D (D a σ p) M.Γ (σ p) (D b σ p) (Y p) +
       M.Γ (σ p) (D a (D b σ) p) (Y p) +
       M.Γ (σ p) (D b σ p) (D a Y p)) +
      (M.Γ (σ p) (D a σ p) (D b Y p) +
       M.Γ (σ p) (D a σ p) (M.Γ (σ p) (D b σ p) (Y p))) := by
  have hs := hσ.differentiableAt (by norm_num)
  have hy := hY.differentiableAt (by norm_num)
  have hG := (M.Γ_diff hx).comp p hs
  have ht := D_diff b hσ
  let A := M.Γ ∘ σ
  change D a (fun q => D b Y q + A q (D b σ q) (Y q)) p +
    M.Γ (σ p) (D a σ p) (D b Y p + A p (D b σ p) (Y p)) = _
  rw [D_add a (D_diff b hY) ((hG.clm_apply ht).clm_apply hy),
    D_apply₂ a hG ht hy, D_comp a (M.Γ_diff hx) hs, map_add]
  rfl

/-- Commutation for sections of the pullback tangent bundle. -/
theorem cov_comm (hx : σ p ∈ M.domain) (hσ : ContDiffAt ℝ 2 σ p)
    {Y : P → Vec} (hY : ContDiffAt ℝ 2 Y p) (a b : P) :
    M.cov σ a (M.cov σ b Y) p - M.cov σ b (M.cov σ a Y) p =
      M.R (σ p) (D a σ p) (D b σ p) (Y p) := by
  rw [M.cov_cov hx hσ hY, M.cov_cov hx hσ hY,
    D_swap a b hσ, D_swap a b hY]
  unfold R
  abel

/-- Jacobi equation from an affine family. No hypothesis on the curvature
or on the rank of the angular differential is needed. -/
theorem jacobi (hx : σ p ∈ M.domain) (hσ : ContDiffAt ℝ 3 σ p) (a b : P)
    (ha : ∀ᶠ q in 𝓝 p, M.cov σ a (D a σ) q = 0) :
    M.cov σ a (M.cov σ a (D b σ)) p =
      - M.R (σ p) (D b σ p) (D a σ p) (D a σ p) := by
  have h₂ := hσ.of_le (m := 2) (by norm_num)
  have hK := D_regular a hσ (m := 2) (by norm_num)
  have hswap : M.cov σ a (D b σ) =ᶠ[𝓝 p] M.cov σ b (D a σ) := by
    filter_upwards [hσ.continuousAt.eventually (M.isOpen.eventually_mem hx),
      h₂.eventually (by simp)] with q hq hσq
    exact M.cov_torsion hq hσq a b
  have hzero : M.cov σ b (M.cov σ a (D a σ)) p = 0 :=
    (M.cov_congr b (σ := σ) (Y := M.cov σ a (D a σ)) (Z := fun _ => 0) ha).trans
      (M.cov_zero σ b p)
  have h := M.cov_comm hx h₂ hK a b
  rw [hzero, sub_zero] at h
  rw [M.cov_congr a hswap, h, M.R_skew]

end Pullback
end Vacuum.Geometry.Lorentz
