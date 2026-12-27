module

public import Vacuum.Geometry.Conjugate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Geometry of angular cuts in constant parameter labels. The conjugate
normal and both second forms are determined by the parameter map. The
torsion convention is ζᵢ = g(N,∇ᵢK)/2 and g(K,N) = −2.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Filter
open scoped Topology

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Angular Christoffel symbols of the first kind, directly from γ. -/
def cutLower (a : Fin 2 → P) (G : P → Screen) (i j m : Fin 2) (p : P) : ℝ :=
  (D (a i) (fun q => G q j m) p + D (a j) (fun q => G q i m) p -
   D (a m) (fun q => G q i j) p) / 2

/-- Angular Christoffel symbols with final index raised. -/
def cutΓ (a : Fin 2 → P) (G : P → Screen) (i j l : Fin 2) (p : P) : ℝ :=
  ∑ m, (G p)⁻¹ l m * cutLower a G i j m p

namespace Lorentz

variable (M : Lorentz) (σ : P → Vec) (k : P) (a : Fin 2 → P)

/-- A neighborhood of regular cuts. -/
def SheetAt (p : P) : Prop :=
  ∀ᶠ q in 𝓝 p, M.CutAt σ k a q

/-- Affine torsion one-form in commuting parameter labels. -/
def torsion (i : Fin 2) (p : P) : ℝ :=
  (1/2:ℝ) * M.pair σ (M.normalField σ k a) (M.cov σ k (D (a i) σ)) p

/-- Second form of the other null normal, defined using the Hessian.
The derivative definition is a consequence. -/
def incoming (p : P) : Screen := fun i j =>
  -M.pair σ (M.normalField σ k a) (M.cov σ (a i) (D (a j) σ)) p

/-- The curvature component β in the g(K,N) = −2 convention. -/
def beta (i : Fin 2) (p : P) : ℝ :=
  (1/2:ℝ) * M.rm (σ p) (D (a i) σ p) (D k σ p) (M.normalField σ k a p) (D k σ p)

variable {M σ k a} {p : P}

theorem SheetAt.cut (h : M.SheetAt σ k a p) : M.CutAt σ k a p := h.self_of_nhds

theorem SheetAt.near (h : M.SheetAt σ k a p) : ∀ᶠ q in 𝓝 p, M.CutAt σ k a q := h

theorem CutAt.inv_symm (h : M.CutAt σ k a p) (i j : Fin 2) :
    (M.cut σ a p)⁻¹ i j = (M.cut σ a p)⁻¹ j i := by
  change (M.cut σ a p)⁻¹.transpose j i = _
  rw [Matrix.transpose_nonsing_inv, cut, M.gram_symm h.inside]

theorem CutAt.incoming_symm (h : M.CutAt σ k a p) (i j : Fin 2) :
    M.incoming σ k a p i j = M.incoming σ k a p j i := by
  rw [incoming, incoming, pair, pair, M.cov_torsion h.inside h.c2]

theorem CutAt.hess_diff (h : M.CutAt σ k a p) (b c : P) :
    DifferentiableAt ℝ (M.cov σ b (D c σ)) p :=
  M.cov_diff h.inside h.c2 (h.D_c2 c) b

theorem CutAt.torsion_diff (h : M.CutAt σ k a p) (i : Fin 2) :
    DifferentiableAt ℝ (M.torsion σ k a i) p :=
  (differentiableAt_const _).mul (M.pair_diff h.inside h.diff h.normal_diff (h.hess_diff _ _))

theorem CutAt.incoming_diff (h : M.CutAt σ k a p) (i j : Fin 2) :
    DifferentiableAt ℝ (fun q => M.incoming σ k a q i j) p :=
  (M.pair_diff h.inside h.diff h.normal_diff (h.hess_diff _ _)).neg

theorem IsScreen.pair_full {x K N : Vec} {J : Fin 2 → Vec}
    (s : M.IsScreen x K J) (n : M.IsPartner x K N J) (X Y : Vec) :
    M.g x X Y = -M.g x X K * M.g x N Y / 2 - M.g x X N * M.g x K Y / 2 +
      ∑ i, M.g x X (J i) * M.screenDual x J i Y := by
  have e := congrArg (M.g x X) (s.expand n Y)
  apply e.trans
  simp only [map_add, map_smul, smul_eq_mul, project, map_sum]
  simp_rw [mul_comm (M.screenDual x J _ Y)]
  ring

namespace CutAt

local notation "K" => D k σ
local notation "N" => M.normalField σ k a
local notation "G" => M.cut σ a
local notation "H" => M.shape σ k a
local notation "B" => M.incoming σ k a
local notation "Z" => M.torsion σ k a
local notation "g" => M.g (σ p)

theorem torsion_pair (h : M.CutAt σ k a p) (i : Fin 2) :
    g (M.cov σ k (D (a i) σ) p) (N p) = 2 * Z i p := by
  rw [M.g_symm h.inside]
  unfold torsion pair
  ring

theorem hess_K (h : M.CutAt σ k a p) (i j : Fin 2) :
    g (M.cov σ (a i) (D (a j) σ) p) (K p) = -H p i j := by
  have e := h.orth_deriv h.normal j (a i)
  unfold pair at e
  rw [M.cov_torsion h.inside h.c2 (a i) k] at e
  rw [h.shape_symm i j]
  exact eq_neg_of_add_eq_zero_left e

theorem hess_N (h : M.CutAt σ k a p) (i j : Fin 2) :
    g (M.cov σ (a i) (D (a j) σ) p) (N p) = -B p i j := by
  rw [M.g_symm h.inside, incoming, neg_neg]
  rfl

theorem hess_pair (h : M.CutAt σ k a p) (i j m : Fin 2) :
    D (a i) (fun q => G q j m) p =
      g (M.cov σ (a i) (D (a j) σ) p) (D (a m) σ p) +
      g (M.cov σ (a i) (D (a m) σ) p) (D (a j) σ p) := by
  rw [M.g_symm h.inside (M.cov σ (a i) (D (a m) σ) p)]
  exact M.D_pair h.inside h.diff (h.D_diff _) (h.D_diff _) _

theorem hess_J (h : M.CutAt σ k a p) (i j m : Fin 2) :
    g (M.cov σ (a i) (D (a j) σ) p) (D (a m) σ p) = cutLower a G i j m p := by
  rw [cutLower, h.hess_pair, h.hess_pair, h.hess_pair,
    M.cov_torsion h.inside h.c2 (a j) (a i), M.cov_torsion h.inside h.c2 (a m) (a i),
    M.cov_torsion h.inside h.c2 (a m) (a j)]
  ring

theorem hess_dual (h : M.CutAt σ k a p) (i j l : Fin 2) :
    M.screenDual (σ p) (variations σ a p) l (M.cov σ (a i) (D (a j) σ) p) =
      cutΓ a G i j l p := by
  rw [screenDual_apply, cutΓ]
  apply Finset.sum_congr rfl
  intro m _
  rw [M.g_symm h.inside, variations, h.hess_J]
  rfl

theorem hess_raising (_h : M.CutAt σ k a p) (i l : Fin 2) :
    M.screenDual (σ p) (variations σ a p) l (M.cov σ k (D (a i) σ) p) =
      mixed (G p) (H p) l i := by
  rw [screenDual_apply, mixed, Matrix.mul_apply]
  rfl

end CutAt

namespace SheetAt

local notation "K" => D k σ
local notation "N" => M.normalField σ k a
local notation "G" => M.cut σ a
local notation "H" => M.shape σ k a
local notation "B" => M.incoming σ k a
local notation "Z" => M.torsion σ k a
local notation "g" => M.g (σ p)

theorem normal_N (h : M.SheetAt σ k a p) (b : P) :
    g (M.cov σ b N p) (N p) = 0 := by
  have hz : M.pair σ N N =ᶠ[𝓝 p] fun _ => 0 := h.near.mono fun _ hq => hq.partner.null
  have e := M.D_pair h.cut.inside h.cut.diff h.cut.normal_diff h.cut.normal_diff b
  rw [D_congr hz b, D_const] at e
  unfold pair at e
  rw [M.g_symm h.cut.inside (N p)] at e
  linear_combination -e / 2

theorem normal_K (h : M.SheetAt σ k a p) (b : P) :
    g (M.cov σ b N p) (K p) = -g (M.cov σ b K p) (N p) := by
  have hz : M.pair σ K N =ᶠ[𝓝 p] fun _ => -2 := h.near.mono fun _ hq => hq.partner.paired
  have e := M.D_pair h.cut.inside h.cut.diff (h.cut.D_diff k) h.cut.normal_diff b
  rw [D_congr hz b, D_const] at e
  unfold pair at e
  rw [M.g_symm h.cut.inside (K p)] at e
  exact eq_neg_of_add_eq_zero_right e.symm

theorem normal_J (h : M.SheetAt σ k a p) (b : P) (j : Fin 2) :
    g (M.cov σ b N p) (D (a j) σ p) = -g (M.cov σ b (D (a j) σ) p) (N p) := by
  have hz : M.pair σ (D (a j) σ) N =ᶠ[𝓝 p] fun _ => 0 :=
    h.near.mono fun _ hq => hq.partner.orth j
  have e := M.D_pair h.cut.inside h.cut.diff (h.cut.D_diff (a j)) h.cut.normal_diff b
  rw [D_congr hz b, D_const] at e
  unfold pair at e
  rw [M.g_symm h.cut.inside (D (a j) σ p)] at e
  exact eq_neg_of_add_eq_zero_right e.symm

theorem incoming_pair (h : M.SheetAt σ k a p) (i j : Fin 2) :
    g (M.cov σ (a i) N p) (D (a j) σ p) = B p i j := by
  rw [h.normal_J, h.cut.hess_N, neg_neg]

theorem normal_k_K (h : M.SheetAt σ k a p) : g (M.cov σ k N p) (K p) = 0 := by
  rw [h.normal_K, h.cut.zero, map_zero, zero_apply, neg_zero]

theorem normal_k_J (h : M.SheetAt σ k a p) (j : Fin 2) :
    g (M.cov σ k N p) (D (a j) σ p) = -2 * Z j p := by
  rw [h.normal_J, h.cut.torsion_pair, neg_mul]

theorem normal_i_K (h : M.SheetAt σ k a p) (i : Fin 2) :
    g (M.cov σ (a i) N p) (K p) = -2 * Z i p := by
  rw [h.normal_K, M.cov_torsion h.cut.inside h.cut.c2 (a i) k,
    h.cut.torsion_pair, neg_mul]

/-- Paired constraint needed for the torsion law. -/
theorem normal_k_X (h : M.SheetAt σ k a p) (i : Fin 2) :
    g (M.cov σ k N p) (M.cov σ k (D (a i) σ) p) =
      -2 * ∑ l, Z l p * mixed (G p) (H p) l i := by
  rw [h.cut.screen.pair_full h.cut.partner, h.normal_k_K, h.normal_N]
  simp only [neg_zero, zero_mul, zero_div, sub_zero, zero_add,
    variations, h.normal_k_J, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [← mul_assoc]
  exact congrArg (_ * ·) (h.cut.hess_raising i l)

/-- Paired constraint needed for propagation of the incoming form. -/
theorem normal_i_X (h : M.SheetAt σ k a p) (i j : Fin 2) :
    g (M.cov σ (a i) N p) (M.cov σ k (D (a j) σ) p) =
      2 * Z i p * Z j p + (B p * mixed (G p) (H p)) i j := by
  rw [h.cut.screen.pair_full h.cut.partner, h.normal_i_K, h.normal_N, zero_mul,
    zero_div, sub_zero, M.g_symm h.cut.inside (N p), h.cut.torsion_pair, Matrix.mul_apply]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro l _
    rw [h.cut.hess_raising, variations, h.incoming_pair]

theorem normal_k_hess (h : M.SheetAt σ k a p) (i j : Fin 2) :
    g (M.cov σ k N p) (M.cov σ (a i) (D (a j) σ) p) =
      -2 * ∑ l, Z l p * cutΓ a G i j l p := by
  rw [h.cut.screen.pair_full h.cut.partner, h.normal_k_K, h.normal_N]
  simp only [neg_zero, zero_mul, zero_div, sub_zero, zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [h.cut.hess_dual, variations, h.normal_k_J, mul_assoc]

end SheetAt
end Lorentz
end Vacuum.Geometry
