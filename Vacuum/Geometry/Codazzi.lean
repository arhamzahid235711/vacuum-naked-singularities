module

public import Vacuum.Geometry.NullGeometry
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Codazzi and transport of the normal connection on an affine null sheet.
The final torsion equation has no ambient curvature term. Its source uses
only the angular geometry of the cut and the direct second form.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Filter
open scoped Topology
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Angular covariant derivative of a one-form. -/
def cutD1 (a : Fin 2 → P) (G : P → Screen) (W : Fin 2 → P → ℝ)
    (i j : Fin 2) (p : P) : ℝ :=
  D (a i) (W j) p - ∑ l, W l p * cutΓ a G i j l p

/-- Angular covariant derivative of a covariant 2-tensor. -/
def cutD2 (a : Fin 2 → P) (G H : P → Screen) (i j m : Fin 2) (p : P) : ℝ :=
  D (a i) (fun q => H q j m) p - (∑ l, H p l m * cutΓ a G i j l p) -
    ∑ l, H p j l * cutΓ a G i m l p

/-- div H − d tr H in a coordinate cut. -/
def torsionSource (a : Fin 2 → P) (G H : P → Screen) (i : Fin 2) (p : P) : ℝ :=
  ∑ j, ∑ l, (G p)⁻¹ j l * (cutD2 a G H j l i p - cutD2 a G H i l j p)

theorem D_mul_const_left {f : P → ℝ} {p : P} (a : P) (hf : DifferentiableAt ℝ f p)
    (s : ℝ) : D a (fun q => s * f q) p = s * D a f p := by
  rw [D, fderiv_const_mul hf]
  rfl

namespace Lorentz

variable {M : Lorentz} {σ : P → Vec} {k : P} {a : Fin 2 → P} {p : P}

local notation "K" => D k σ
local notation "N" => M.normalField σ k a
local notation "G" => M.cut σ a
local notation "H" => M.shape σ k a
local notation "B" => M.incoming σ k a
local notation "Z" => M.torsion σ k a
local notation "g" => M.g (σ p)

theorem CutAt.cutΓ_symm (h : M.CutAt σ k a p) (i j l : Fin 2) :
    cutΓ a G i j l p = cutΓ a G j i l p := by
  rw [← h.hess_dual, ← h.hess_dual, M.cov_torsion h.inside h.c2]

theorem CutAt.hess_X (h : M.CutAt σ k a p) (j l i : Fin 2) :
    g (M.cov σ (a j) (D (a l) σ) p) (M.cov σ k (D (a i) σ) p) =
      Z i p * H p j l + ∑ m, H p m i * cutΓ a G j l m p := by
  rw [M.g_symm h.inside, h.screen.pair_full h.partner,
    M.g_symm h.inside (M.cov σ k (D (a i) σ) p) (K p),
    h.optical_normal, h.torsion_pair, M.g_symm h.inside (K p), h.hess_K]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro m _
    rw [h.hess_dual, M.g_symm h.inside]
    rfl

theorem CutAt.angular_shape (h : M.CutAt σ k a p) (j l i : Fin 2) :
    g (D (a l) σ p) (M.cov σ (a j) (M.cov σ k (D (a i) σ)) p) =
      cutD2 a G H j l i p - Z i p * H p j l +
        ∑ m, H p l m * cutΓ a G j i m p := by
  have e := M.D_pair h.inside h.diff (h.D_diff (a l)) (h.hess_diff k (a i)) (a j)
  change D (a j) (fun q => H q l i) p =
    g (M.cov σ (a j) (D (a l) σ) p) (M.cov σ k (D (a i) σ) p) +
    g (D (a l) σ p) (M.cov σ (a j) (M.cov σ k (D (a i) σ)) p) at e
  rw [h.hess_X] at e
  rw [cutD2, e]
  ring

namespace SheetAt

theorem variation_comm (h : M.SheetAt σ k a p) (j i : Fin 2) :
    M.cov σ (a j) (M.cov σ k (D (a i) σ)) p -
      M.cov σ (a i) (M.cov σ k (D (a j) σ)) p =
      M.R (σ p) (D (a j) σ p) (D (a i) σ p) (K p) := by
  have e (l : Fin 2) : M.cov σ k (D (a l) σ) =ᶠ[𝓝 p] M.cov σ (a l) K :=
    h.near.mono fun _ hq => M.cov_torsion hq.inside hq.c2 k (a l)
  rw [M.cov_congr _ (e i), M.cov_congr _ (e j)]
  exact M.cov_comm h.cut.inside h.cut.c2 (h.cut.D_c2 k) _ _

/-- Uncontracted Codazzi, with the two torsion corrections. -/
theorem codazzi (h : M.SheetAt σ k a p) (j i l : Fin 2) :
    g (D (a l) σ p) (M.R (σ p) (D (a j) σ p) (D (a i) σ p) (K p)) =
      cutD2 a G H j l i p - cutD2 a G H i l j p - Z i p * H p j l + Z j p * H p i l := by
  rw [← h.variation_comm, map_sub, h.cut.angular_shape, h.cut.angular_shape]
  simp_rw [h.cut.cutΓ_symm j i]
  ring

theorem D_torsion (h : M.SheetAt σ k a p) (b : P) (i : Fin 2) :
    D b (Z i) p = (1/2:ℝ) * (g (M.cov σ b N p) (M.cov σ k (D (a i) σ) p) +
      g (N p) (M.cov σ b (M.cov σ k (D (a i) σ)) p)) := by
  unfold torsion
  rw [D_mul_const_left b
    (M.pair_diff h.cut.inside h.cut.diff h.cut.normal_diff (h.cut.hess_diff _ _)),
    M.D_pair h.cut.inside h.cut.diff h.cut.normal_diff (h.cut.hess_diff _ _)]
  rfl

/-- The unreduced affine torsion law before using the Ricci equation. -/
theorem torsion_transport (h : M.SheetAt σ k a p) (i : Fin 2) :
    D k (Z i) p = -M.beta σ k a i p - ∑ l, Z l p * mixed (G p) (H p) l i := by
  rw [h.D_torsion, h.normal_k_X, h.cut.jacobi, map_neg, M.g_symm h.cut.inside (N p),
    beta, rm]
  ring

theorem torsion_ricci (h : M.SheetAt σ k a p) (i : Fin 2) :
    M.ric (σ p) (D (a i) σ p) (K p) = M.beta σ k a i p +
      ∑ j, ∑ l, (G p)⁻¹ j l * g (D (a l) σ p)
        (M.R (σ p) (D (a j) σ p) (D (a i) σ p) (K p)) := by
  change ∑ j, M.REnd (σ p) (D (a i) σ p) (K p) (axis j) j = _
  rw [h.cut.screen.trace h.cut.partner, REnd_apply, REnd_apply,
    M.g_symm h.cut.inside (K p), M.R_radial_zero h.cut.inside,
    M.R_skew _ (K p), map_neg, M.g_symm h.cut.inside (N p)]
  congr 1
  · rw [beta, rm]
    ring

/-- The contracted Codazzi equation, still allowing matter. -/
theorem contracted_codazzi (h : M.SheetAt σ k a p) (i : Fin 2) :
    M.ric (σ p) (D (a i) σ p) (K p) = M.beta σ k a i p +
      (torsionSource a G H i p - Z i p * (mixed (G p) (H p)).trace +
        ∑ j, Z j p * mixed (G p) (H p) j i) := by
  have eh := h.cut.shape_symm
  rw [h.torsion_ricci]
  simp_rw [h.codazzi]
  rw [torsionSource, Matrix.trace, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.diag_apply, mixed, Matrix.mul_apply, Matrix.mul_apply,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [eh j l, eh i l]
  ring

/-- Affine GC-001. The vacuum equation Ric(Jᵢ,K)=0 is used once.
No lapse, ambient curvature derivative or angular derivative of ζ occurs. -/
theorem vacuum_torsion (h : M.SheetAt σ k a p) (hv : M.IsVacuum) (i : Fin 2) :
    D k (Z i) p = torsionSource a G H i p - (mixed (G p) (H p)).trace * Z i p := by
  have e := h.contracted_codazzi i
  rw [hv _ h.cut.inside] at e
  rw [h.torsion_transport]
  linear_combination e

end SheetAt
end Lorentz
end Vacuum.Geometry
