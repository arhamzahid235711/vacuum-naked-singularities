module

public import Vacuum.Geometry.Gauss
public import Vacuum.Geometry.OpticalEquations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Transport of the other null second form in an affine foliation. First
derive the equation by varying the cut Hessian. Gauss and the three
tangential vacuum equations then eliminate the mixed normal curvature.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Filter
open scoped Topology

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Covariant symmetric derivative without dividing by two. -/
def symmetricD (a : Fin 2 → P) (G : P → Screen) (Z : Fin 2 → P → ℝ) (p : P) : Screen :=
  fun i j => cutD1 a G Z i j p + cutD1 a G Z j i p

/-- Square of a covector, with both indices down. -/
def covectorSquare (Z : Fin 2 → P → ℝ) (p : P) : Screen := fun i j => Z i p * Z j p

/-- The full right side of the affine incoming form law in vacuum. -/
def incomingSource (a : Fin 2 → P) (G H B : P → Screen) (Z : Fin 2 → P → ℝ)
    (p : P) : Screen :=
  -symmetricD a G Z p + (2:ℝ) • covectorSquare Z p - gauss a G p • G p +
    B p * mixed (G p) (H p) + H p * mixed (G p) (B p) -
    rate (mixed (G p) (H p)) • B p - rate (mixed (G p) (B p)) • H p

namespace Lorentz

variable {M : Lorentz} {σ : P → Vec} {k : P} {a : Fin 2 → P} {p : P}
local notation "K" => D k σ
local notation "N" => M.normalField σ k a
local notation "G" => M.cut σ a
local notation "H" => M.shape σ k a
local notation "B" => M.incoming σ k a
local notation "Z" => M.torsion σ k a
local notation "g" => M.g (σ p)

theorem CutAt.mixed_transpose (h : M.CutAt σ k a p) (i j : Fin 2) :
    (B p * mixed (G p) (H p)) j i = (H p * mixed (G p) (B p)) i j := by
  simp only [mixed, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  rw [h.inv_symm m l, h.incoming_symm j m, h.shape_symm l i]
  ring

namespace SheetAt

theorem D_incoming (h : M.SheetAt σ k a p) (b : P) (i j : Fin 2) :
    D b (fun q => B q i j) p =
      -(g (M.cov σ b N p) (M.cov σ (a i) (D (a j) σ) p) +
      g (N p) (M.cov σ b (M.cov σ (a i) (D (a j) σ)) p)) := by
  change D b (fun q => -M.pair σ N (M.cov σ (a i) (D (a j) σ)) q) p = _
  rw [D, fderiv_fun_neg, neg_apply]
  exact congrArg Neg.neg
    (M.D_pair h.cut.inside h.cut.diff h.cut.normal_diff (h.cut.hess_diff _ _) _)

/-- No curvature elimination has been used in this ordered equation. -/
theorem incoming_transport (h : M.SheetAt σ k a p) (i j : Fin 2) :
    D k (fun q => B q i j) p =
      -2 * cutD1 a G Z i j p + 2 * Z i p * Z j p +
        (B p * mixed (G p) (H p)) i j - M.normalBlock σ k a p i j := by
  have e := h.D_torsion (a i) j
  rw [h.normal_i_X] at e
  have ec := M.cov_comm h.cut.inside h.cut.c2 (h.cut.D_c2 (a j)) k (a i)
  rw [h.D_incoming, h.normal_k_hess, sub_eq_iff_eq_add.mp ec, map_add,
    M.g_symm h.cut.inside (N p) (M.R _ _ _ _), normalBlock, rm, cutD1]
  linear_combination 2 * e

/-- Antisymmetric normal curvature equals the curl of torsion plus the
commutator of the two second forms. -/
theorem normal_curl (h : M.SheetAt σ k a p) (i j : Fin 2) :
    M.normalBlock σ k a p i j - M.normalBlock σ k a p j i =
      -2 * (D (a i) (Z j) p - D (a j) (Z i) p) +
      (B p * mixed (G p) (H p)) i j - (H p * mixed (G p) (B p)) i j := by
  have es : (fun q => B q i j) =ᶠ[𝓝 p] fun q => B q j i :=
    h.near.mono fun _ hq => hq.incoming_symm i j
  have e := D_congr es k
  rw [h.incoming_transport, h.incoming_transport, h.cut.mixed_transpose i j,
    cutD1, cutD1] at e
  simp_rw [h.cut.cutΓ_symm j i] at e
  linear_combination -e

/-- Vacuum cross transport of the entire covariant second form, in
commuting angular coordinates. -/
theorem vacuum_incoming (h : M.SheetAt σ k a p) (hv : M.IsVacuum) (i j : Fin 2) :
    D k (fun q => B q i j) p = incomingSource a G H B Z p i j := by
  have es : (fun q => B q j i) =ᶠ[𝓝 p] fun q => B q i j :=
    h.near.mono fun _ hq => hq.incoming_symm j i
  have e := h.incoming_transport j i
  rw [D_congr es, h.cut.mixed_transpose i j] at e
  simp only [incomingSource, symmetricD, covectorSquare, rate, Matrix.add_apply, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
  linear_combination (h.incoming_transport i j + e - h.normal_symmetric hv i j) / 2

variable {r : ℝ → P} {s : ℝ}

theorem incoming_deriv (h : M.SheetAt σ k a (r s)) (hv : M.IsVacuum)
    (hr : HasDerivAt r k s) :
    HasScreenDerivAt (B ∘ r) (incomingSource a G H B Z (r s)) s := by
  intro i j
  rw [← h.vacuum_incoming hv i j]
  exact (h.cut.incoming_diff i j).hasFDerivAt.comp_hasDerivAt s hr

theorem torsion_deriv (h : M.SheetAt σ k a (r s)) (hv : M.IsVacuum)
    (hr : HasDerivAt r k s) (i : Fin 2) :
    HasDerivAt (Z i ∘ r)
      (torsionSource a G H i (r s) - (mixed (G (r s)) (H (r s))).trace * Z i (r s)) s := by
  rw [← h.vacuum_torsion hv]
  exact (h.cut.torsion_diff i).hasFDerivAt.comp_hasDerivAt s hr

end SheetAt
end Lorentz

def cutDivergence (a : Fin 2 → P) (G : P → Screen) (Z : Fin 2 → P → ℝ) (p : P) : ℝ :=
  ∑ i, ∑ j, (G p)⁻¹ i j * cutD1 a G Z i j p

def covectorNormSq (G : P → Screen) (Z : Fin 2 → P → ℝ) (p : P) : ℝ :=
  (mixed (G p) (covectorSquare Z p)).trace

theorem trace_symmetricD {a : Fin 2 → P} {G : P → Screen} {p : P}
    (hg : ∀ i j, (G p)⁻¹ i j = (G p)⁻¹ j i) (Z : Fin 2 → P → ℝ) :
    (mixed (G p) (symmetricD a G Z p)).trace = 2 * cutDivergence a G Z p := by
  simp only [mixed, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, symmetricD,
    mul_add, Finset.sum_add_distrib, two_mul, cutDivergence]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hg]

theorem trace_cross_algebra (G H B W T : Screen) (c : ℝ) (hd : G.det ≠ 0) :
    (G⁻¹ * (-W + (2:ℝ) • T - c • G + B * mixed G H + H * mixed G B -
      rate (mixed G H) • B - rate (mixed G B) • H - (2:ℝ) • H * (G⁻¹ * B))).trace =
    -(mixed G W).trace + 2 * (mixed G T).trace - 2 * c -
      (mixed G H).trace * (mixed G B).trace := by
  simp only [mixed, rate, mul_sub, mul_add, mul_neg, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.nonsing_inv_mul G (IsUnit.mk0 _ hd), Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
  rw [← mul_assoc G⁻¹ B, ← mul_assoc G⁻¹ H, Matrix.trace_mul_comm (G⁻¹ * B),
    show (1:Screen).trace = 2 by simp]
  ring

/-- The cross focusing law for the conjugate expansion in affine
commuting coordinates. The derivative of γ⁻¹ is included when
differentiating the trace of the mixed form. -/
theorem Lorentz.SheetAt.cross_expansion {M : Lorentz} {σ : P → Vec}
    {k : P} {a : Fin 2 → P} {r : ℝ → P} {s : ℝ}
    (h : M.SheetAt σ k a (r s)) (hv : M.IsVacuum) (hr : HasDerivAt r k s) :
    let γ := M.cut σ a
    let H := M.shape σ k a
    let B := M.incoming σ k a
    let Z := M.torsion σ k a
    let θ := fun t => (mixed (γ (r t)) (H (r t))).trace
    let θ' := fun t => (mixed (γ (r t)) (B (r t))).trace
    HasDerivAt θ' (-2 * gauss a γ (r s) - 2 * cutDivergence a γ Z (r s) +
      2 * covectorNormSq γ Z (r s) - θ s * θ' s) s := by
  have hd := ((h.cut.metric_deriv hr).inv_mul (h.incoming_deriv hv hr) h.cut.positive.ne').trace
  simp only [incomingSource, Function.comp_apply] at hd
  rw [trace_cross_algebra _ _ _ _ _ _ h.cut.positive.ne',
    trace_symmetricD h.cut.inv_symm] at hd
  convert hd using 1 <;> try rfl
  unfold covectorNormSq
  ring

end Vacuum.Geometry
