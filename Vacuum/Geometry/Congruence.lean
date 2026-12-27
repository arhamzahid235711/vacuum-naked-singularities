module

public import Vacuum.Geometry.NullFrame
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Sachs transport in angular generator labels, including the contribution of
the variation of the angular metric. The hypotheses are stated directly for
a map into an open coordinate chart, before taking any curvature traces.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Lorentz

open Filter
open scoped Topology

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (M : Lorentz) (σ : P → Vec) (k : P) (a : Fin 2 → P)

/-- The two angular variation fields. -/
def variations (σ : P → Vec) (a : Fin 2 → P) (p : P) : Fin 2 → Vec :=
  fun i => D (a i) σ p

/-- The cut metric in labels on the parameter domain. -/
def cut (p : P) : Screen := M.gram (σ p) (variations σ a p)

/-- The covariant optical tensor. We prove symmetry, rather than
symmetrizing in the definition. -/
def shape (p : P) : Screen := fun i j =>
  M.pair σ (D (a i) σ) (M.cov σ k (D (a j) σ)) p

/-- The curvature signal in the two variation fields. -/
def extreme (p : P) : Screen :=
  M.block (σ p) (D k σ p) (variations σ a p)

/-- A local family of affinely parametrized geodesics. -/
structure AffineAt (p : P) : Prop where
  inside : σ p ∈ M.domain
  regular : ContDiffAt ℝ 3 σ p
  geodesic : ∀ᶠ q in 𝓝 p, M.cov σ k (D k σ) q = 0

/-- Orthogonality on the null sheet, including nearby angular cuts. -/
def NormalAt (p : P) : Prop :=
  ∀ i, ∀ᶠ q in 𝓝 p, M.pair σ (D (a i) σ) (D k σ) q = 0

/-- An ordinary immersed cut, with no prior optical equations. -/
structure CutAt (p : P) : Prop extends M.AffineAt σ k p where
  normal : M.NormalAt σ k a p
  nz : D k σ p ≠ 0
  null : M.pair σ (D k σ) (D k σ) p = 0
  positive : 0 < (M.cut σ a p).det

variable {M σ k a} {p : P}

theorem AffineAt.c2 (h : M.AffineAt σ k p) : ContDiffAt ℝ 2 σ p :=
  h.regular.of_le (by norm_num)

theorem AffineAt.diff (h : M.AffineAt σ k p) : DifferentiableAt ℝ σ p :=
  h.regular.differentiableAt (by norm_num)

theorem AffineAt.D_c2 (h : M.AffineAt σ k p) (v : P) : ContDiffAt ℝ 2 (D v σ) p :=
  D_regular v h.regular (by norm_num)

theorem AffineAt.D_diff (h : M.AffineAt σ k p) (v : P) :
    DifferentiableAt ℝ (D v σ) p := Geometry.D_diff v h.c2

theorem AffineAt.zero (h : M.AffineAt σ k p) : M.cov σ k (D k σ) p = 0 :=
  h.geodesic.self_of_nhds

theorem AffineAt.jacobi (h : M.AffineAt σ k p) (v : P) :
    M.cov σ k (M.cov σ k (D v σ)) p =
      -M.R (σ p) (D v σ p) (D k σ p) (D k σ p) :=
  M.jacobi h.inside h.regular k v h.geodesic

theorem AffineAt.orth_deriv (h : M.AffineAt σ k p) (hn : M.NormalAt σ k a p)
    (i : Fin 2) (b : P) :
    M.pair σ (M.cov σ b (D (a i) σ)) (D k σ) p +
    M.pair σ (D (a i) σ) (M.cov σ b (D k σ)) p = 0 := by
  rw [← M.D_pair h.inside h.diff (h.D_diff _) (h.D_diff _) b,
    D_congr (g := fun _ => 0) (hn i) b, D_const]

theorem CutAt.screen (h : M.CutAt σ k a p) :
    M.IsScreen (σ p) (D k σ p) (variations σ a p) :=
  ⟨h.inside, h.nz, h.null, fun i => (h.normal i).self_of_nhds, h.positive.ne'⟩

theorem CutAt.shape_symm (h : M.CutAt σ k a p) (i j : Fin 2) :
    M.shape σ k a p i j = M.shape σ k a p j i := by
  have u := h.orth_deriv h.normal i (a j)
  have v := h.orth_deriv h.normal j (a i)
  unfold pair at u v
  rw [M.cov_torsion h.inside h.c2 (a j) (a i),
    M.cov_torsion h.inside h.c2 (a j) k] at u
  rw [M.cov_torsion h.inside h.c2 (a i) k] at v
  unfold shape pair
  linear_combination u - v

theorem CutAt.optical_normal (h : M.CutAt σ k a p) (i : Fin 2) :
    M.g (σ p) (D k σ p) (M.cov σ k (D (a i) σ) p) = 0 := by
  have H := h.orth_deriv h.normal i k
  unfold pair at H
  rw [h.zero, map_zero, add_zero, M.g_symm h.inside] at H
  exact H

theorem CutAt.cut_diff (h : M.CutAt σ k a p) (i j : Fin 2) :
    DifferentiableAt ℝ (fun q => M.cut σ a q i j) p :=
  M.pair_diff h.inside h.diff (h.D_diff (a i)) (h.D_diff (a j))

theorem CutAt.shape_diff (h : M.CutAt σ k a p) (i j : Fin 2) :
    DifferentiableAt ℝ (fun q => M.shape σ k a q i j) p :=
  M.pair_diff h.inside h.diff (h.D_diff (a i))
    (M.cov_diff h.inside h.c2 (h.D_c2 (a j)) k)

theorem CutAt.D_cut (h : M.CutAt σ k a p) (i j : Fin 2) :
    D k (fun q => M.cut σ a q i j) p = 2 * M.shape σ k a p i j := by
  have e := M.D_pair h.inside h.diff (h.D_diff (a i)) (h.D_diff (a j)) k
  rw [show M.pair σ (M.cov σ k (D (a i) σ)) (D (a j) σ) p =
        M.shape σ k a p j i from M.g_symm h.inside _ _] at e
  exact e.trans (by rw [h.shape_symm j i, two_mul]; rfl)

theorem CutAt.quadratic (h : M.CutAt σ k a p) (i j : Fin 2) :
    M.pair σ (M.cov σ k (D (a i) σ)) (M.cov σ k (D (a j) σ)) p =
      (M.shape σ k a p * ((M.cut σ a p)⁻¹ * M.shape σ k a p)) i j := by
  rw [pair, h.screen.pair_project (h.optical_normal i) (h.optical_normal j),
    Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [M.g_symm h.inside, ← h.shape_symm l i, Matrix.mul_apply, screenDual_apply]
  rfl

theorem CutAt.D_shape (h : M.CutAt σ k a p) (i j : Fin 2) :
    D k (fun q => M.shape σ k a q i j) p =
      (M.shape σ k a p * ((M.cut σ a p)⁻¹ * M.shape σ k a p) -
        M.extreme σ k a p) i j := by
  have e := M.D_pair h.inside h.diff (h.D_diff (a i))
    (M.cov_diff h.inside h.c2 (h.D_c2 (a j)) k) k
  rw [h.quadratic] at e
  apply e.trans
  simp only [pair, h.jacobi, map_neg, Matrix.sub_apply, sub_eq_add_neg]
  rw [M.g_symm h.inside (D (a i) σ p)]
  rfl

end Vacuum.Geometry.Lorentz
