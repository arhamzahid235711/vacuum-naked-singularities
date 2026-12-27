module

public import Vacuum.Geometry.Codazzi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The angular Riemann tensor is computed intrinsically from first and
second angular derivatives of γ. The Gauss equation relates it to the
ambient spacetime tensor without extending the null frame off the sheet.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Filter
open scoped Topology
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Intrinsic angular curvature with all indices lowered.
The index order matches the ambient convention for rm. -/
def cutRm (a : Fin 2 → P) (G : P → Screen) (l i m j : Fin 2) (p : P) : ℝ :=
  D (a l) (cutLower a G i j m) p - D (a i) (cutLower a G l j m) p -
    (∑ n, cutLower a G l m n p * cutΓ a G i j n p) +
    ∑ n, cutLower a G i m n p * cutΓ a G l j n p

def cutRic (a : Fin 2 → P) (G : P → Screen) (p : P) : Screen := fun i j =>
  ∑ l, ∑ m, (G p)⁻¹ l m * cutRm a G l i m j p

/-- Gauss curvature in oriented or unoriented commuting angular labels. -/
def gauss (a : Fin 2 → P) (G : P → Screen) (p : P) : ℝ :=
  cutRm a G 0 1 0 1 p / (G p).det

namespace Lorentz

variable (M : Lorentz) (σ : P → Vec) (k : P) (a : Fin 2 → P)

def angularRic (p : P) : Screen := fun i j =>
  ∑ l, ∑ m, (M.cut σ a p)⁻¹ l m *
    M.rm (σ p) (D (a l) σ p) (D (a i) σ p) (D (a m) σ p) (D (a j) σ p)

def normalBlock (p : P) : Screen := fun i j =>
  M.rm (σ p) (D k σ p) (D (a i) σ p) (M.normalField σ k a p) (D (a j) σ p)

variable {M σ k a} {p : P}
local notation "K" => D k σ
local notation "N" => M.normalField σ k a
local notation "G" => M.cut σ a
local notation "H" => M.shape σ k a
local notation "B" => M.incoming σ k a
local notation "g" => M.g (σ p)

theorem CutAt.hess_hess (h : M.CutAt σ k a p) (l m i j : Fin 2) :
    g (M.cov σ (a l) (D (a m) σ) p) (M.cov σ (a i) (D (a j) σ) p) =
      -(H p l m * B p i j + B p l m * H p i j) / 2 +
        ∑ n, cutLower a G l m n p * cutΓ a G i j n p := by
  rw [h.screen.pair_full h.partner, M.g_symm h.inside (N p), M.g_symm h.inside (K p),
    h.hess_K, h.hess_N, h.hess_K, h.hess_N]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro n _
    rw [h.hess_dual, variations, h.hess_J]

namespace SheetAt

theorem D_cutLower (h : M.SheetAt σ k a p) (l i j m : Fin 2) :
    D (a l) (cutLower a G i j m) p =
      g (M.cov σ (a l) (D (a m) σ) p) (M.cov σ (a i) (D (a j) σ) p) +
      g (D (a m) σ p) (M.cov σ (a l) (M.cov σ (a i) (D (a j) σ)) p) := by
  have e : cutLower a G i j m =ᶠ[𝓝 p]
      M.pair σ (D (a m) σ) (M.cov σ (a i) (D (a j) σ)) := by
    filter_upwards [h.near] with q hq
    rw [← hq.hess_J, M.g_symm hq.inside]
    rfl
  rw [D_congr e]
  exact M.D_pair h.cut.inside h.cut.diff (h.cut.D_diff _) (h.cut.hess_diff _ _) _

/-- Gauss in physical angular coordinates, before any trace. -/
theorem gauss_equation (h : M.SheetAt σ k a p) (l i m j : Fin 2) :
    M.rm (σ p) (D (a l) σ p) (D (a i) σ p) (D (a m) σ p) (D (a j) σ p) =
      cutRm a G l i m j p +
        (H p l m * B p i j + B p l m * H p i j -
          H p i m * B p l j - B p i m * H p l j) / 2 := by
  rw [rm, M.g_symm h.cut.inside,
    ← M.cov_comm h.cut.inside h.cut.c2 (h.cut.D_c2 (a j)), map_sub,
    cutRm, h.D_cutLower, h.D_cutLower, h.cut.hess_hess, h.cut.hess_hess]
  ring

/-- Tangential Ricci with both normal terms accounted for. -/
theorem contracted_gauss (h : M.SheetAt σ k a p) (i j : Fin 2) :
    M.angularRic σ a p i j =
      cutRic a G p i j + ((mixed (G p) (H p)).trace * B p i j +
      (mixed (G p) (B p)).trace * H p i j - (H p * mixed (G p) (B p)) i j -
      (B p * mixed (G p) (H p)) i j) / 2 := by
  have e (A T : Screen) :
      ∑ l, ∑ m, (G p)⁻¹ l m * (A i m * T l j) = (A * mixed (G p) T) i j := by
    rw [Finset.sum_comm, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro m _
    rw [mixed, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [h.cut.inv_symm l m]
    ring
  have d (A : Screen) (hA : ∀ l m, A l m = A m l) (b : ℝ) :
      ∑ l, ∑ m, (G p)⁻¹ l m * (A l m * b) = (mixed (G p) A).trace * b := by
    rw [Matrix.trace, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    rw [mixed, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [hA l m, mul_assoc]
  have sdiv (f : Fin 2 → ℝ) : (∑ m, f m / 2) = (∑ m, f m) / 2 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, add_div]
  unfold angularRic
  simp only [h.gauss_equation, mul_add, ← mul_div_assoc, mul_sub]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sdiv]
  rw [e, e, d _ h.cut.shape_symm, d _ h.cut.incoming_symm]
  rfl

theorem cutRm_skew (h : M.SheetAt σ k a p) (l i m j : Fin 2) :
    cutRm a G l i m j p = -cutRm a G i l m j p := by
  have e := M.rm_skew (σ p) (D (a l) σ p) (D (a i) σ p) (D (a m) σ p) (D (a j) σ p)
  rw [h.gauss_equation, h.gauss_equation] at e
  linear_combination e

theorem cutRm_skew_last (h : M.SheetAt σ k a p) (l i m j : Fin 2) :
    cutRm a G l i m j p = -cutRm a G l i j m p := by
  have e := M.rm_skew_last h.cut.inside (D (a l) σ p) (D (a i) σ p)
    (D (a m) σ p) (D (a j) σ p)
  rw [h.gauss_equation, h.gauss_equation] at e
  linear_combination e

/-- In dimension two the intrinsic Ricci tensor is Kγ. -/
theorem cutRic_eq_gauss (h : M.SheetAt σ k a p) :
    cutRic a G p = gauss a G p • G p := by
  have ha (u v w : Fin 2) : cutRm a G u u v w p = 0 := by
    linear_combination (h.cutRm_skew u u v w) / 2
  have hb (u v w : Fin 2) : cutRm a G v w u u p = 0 := by
    linear_combination (h.cutRm_skew_last v w u u) / 2
  have hc := h.cutRm_skew 1 0
  have hd (u v : Fin 2) := h.cutRm_skew_last u v 1 0
  have hg : G p 0 1 = G p 1 0 := M.g_symm h.cut.inside _ _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cutRic, gauss, Fin.sum_univ_two, ha, hb, hc, hd, Matrix.inv_def,
      Matrix.adjugate_fin_two, Ring.inverse_eq_inv', hg, div_eq_mul_inv] <;> ring

/-- The normal components of the ambient Ricci tensor are the symmetric
part of the mixed normal block, with this order of curvature indices. -/
theorem angular_ricci (h : M.SheetAt σ k a p) (i j : Fin 2) :
    M.ric (σ p) (D (a i) σ p) (D (a j) σ p) =
      -(M.normalBlock σ k a p i j + M.normalBlock σ k a p j i) / 2 +
        M.angularRic σ a p i j := by
  change ∑ l, M.REnd (σ p) (D (a i) σ p) (D (a j) σ p) (axis l) l = _
  rw [h.cut.screen.trace h.cut.partner, REnd_apply, REnd_apply,
    M.g_symm h.cut.inside (N p), M.g_symm h.cut.inside (K p)]
  congr 1
  · have e := M.rm_exchange h.cut.inside (N p) (D (a i) σ p) (K p) (D (a j) σ p)
    unfold normalBlock rm
    unfold rm at e
    rw [e]
    ring
  · apply Finset.sum_congr rfl
    intro l _
    rw [screenDual_apply]
    apply Finset.sum_congr rfl
    intro m _
    rw [M.g_symm h.cut.inside]
    rfl

theorem normal_symmetric (h : M.SheetAt σ k a p) (hv : M.IsVacuum) (i j : Fin 2) :
    M.normalBlock σ k a p i j + M.normalBlock σ k a p j i =
      2 * gauss a G p * G p i j + (mixed (G p) (H p)).trace * B p i j +
      (mixed (G p) (B p)).trace * H p i j - (H p * mixed (G p) (B p)) i j -
      (B p * mixed (G p) (H p)) i j := by
  have e := h.angular_ricci i j
  rw [hv _ h.cut.inside, h.contracted_gauss, h.cutRic_eq_gauss, Matrix.smul_apply,
    smul_eq_mul] at e
  linear_combination 2 * e

end SheetAt
end Lorentz
end Vacuum.Geometry
