module

public import Vacuum.Geometry.Riemann
public import Vacuum.Geometry.Screen
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Null frames with arbitrary angular basis. We normalize the conjugate null
normal by g(K,N) = -2. It is constructed from K and the two angular vectors.
The trace here is a change of basis from the coordinate trace.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Lorentz

variable (M : Lorentz) {x K N : Vec} {J : Fin 2 → Vec}

/-- The Gram matrix in two arbitrary angular directions. -/
def gram (x : Vec) (J : Fin 2 → Vec) : Screen := fun i j => M.g x (J i) (J j)

/-- The extreme curvature with both angular slots down. -/
def block (x K : Vec) (J : Fin 2 → Vec) : Screen :=
  fun i j => M.rm x (J j) K (J i) K

theorem gram_symm (hx : x ∈ M.domain) (J : Fin 2 → Vec) :
    (M.gram x J).transpose = M.gram x J :=
  Matrix.ext fun _ _ => M.g_symm hx _ _

theorem block_symm (hx : x ∈ M.domain) (J : Fin 2 → Vec) (K : Vec) :
    (M.block x K J).transpose = M.block x K J :=
  Matrix.ext fun _ _ => M.rm_exchange hx _ _ _ _

/-- Dual angular covectors of any nondegenerate cut. -/
def screenDual (x : Vec) (J : Fin 2 → Vec) (i : Fin 2) : Covec :=
  ∑ j, (M.gram x J)⁻¹ i j • M.g x (J j)

theorem screenDual_apply (x : Vec) (J : Fin 2 → Vec) (i : Fin 2) (Z : Vec) :
    M.screenDual x J i Z = ∑ j, (M.gram x J)⁻¹ i j * M.g x (J j) Z := by
  simp [screenDual]

theorem screenDual_tangent (h : (M.gram x J).det ≠ 0) (i j : Fin 2) :
    M.screenDual x J i (J j) = if i = j then 1 else 0 := by
  rw [screenDual_apply]
  change ((M.gram x J)⁻¹ * M.gram x J) i j = _
  rw [Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ h), Matrix.one_apply]

theorem screenDual_normal (h : ∀ i, M.g x (J i) K = 0) (i : Fin 2) :
    M.screenDual x J i K = 0 := by simp [screenDual_apply, h]

/-- Projection on the cut. -/
def project (x : Vec) (J : Fin 2 → Vec) (Z : Vec) : Vec :=
  ∑ i, M.screenDual x J i Z • J i

theorem project_pair (h : (M.gram x J).det ≠ 0) (i : Fin 2) (Z : Vec) :
    M.g x (J i) (M.project x J Z) = M.g x (J i) Z := by
  have e (j : Fin 2) :
      ∑ k, (M.gram x J) i k * (M.gram x J)⁻¹ k j = if i = j then 1 else 0 := by
    change (M.gram x J * (M.gram x J)⁻¹) i j = _
    rw [Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ h), Matrix.one_apply]
  simp only [project, map_sum, map_smul, smul_eq_mul, screenDual_apply]
  calc
    _ = ∑ k, ∑ j, (M.gram x J) i k * (M.gram x J)⁻¹ k j * M.g x (J j) Z := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      unfold gram
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, e]
      simp

/-- A null normal and a nondegenerate cut orthogonal to it. -/
structure IsScreen (x K : Vec) (J : Fin 2 → Vec) : Prop where
  at_point : x ∈ M.domain
  nz : K ≠ 0
  null : M.g x K K = 0
  orth : ∀ i, M.g x (J i) K = 0
  regular : (M.gram x J).det ≠ 0

/-- A second null normal in the physical normalization. -/
structure IsPartner (x K N : Vec) (J : Fin 2 → Vec) : Prop where
  paired : M.g x K N = -2
  null : M.g x N N = 0
  orth : ∀ i, M.g x (J i) N = 0

variable {M}

theorem IsScreen.partner (s : M.IsScreen x K J) : ∃ N, M.IsPartner x K N J := by
  obtain ⟨i,hi⟩ : ∃ i, K i ≠ 0 := by
    by_contra! h
    exact s.nz (funext h)
  let W := M.sharp x ((-2 / K i) • coord i)
  have hW : M.g x K W = -2 := by
    rw [M.g_symm s.at_point]
    unfold W
    rw [M.lower_sharp s.at_point, smul_apply, smul_eq_mul, coord_apply]
    field_simp
  let V := W - M.project x J W
  have hV : M.g x K V = -2 := by
    have hk (j : Fin 2) : M.g x K (J j) = 0 :=
      (M.g_symm s.at_point _ _).trans (s.orth j)
    simp [V, project, hW, hk]
  have hJV (j : Fin 2) : M.g x (J j) V = 0 := by
    unfold V
    rw [map_sub, M.project_pair s.regular, sub_self]
  refine ⟨V + (M.g x V V / 4) • K, ?_, ?_, ?_⟩
  · simp [s.null, hV]
  · have hvk := (M.g_symm s.at_point V K).trans hV
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, s.null, hV, hvk]
    ring
  · intro j
    simp [hJV, s.orth]

def frame (K N : Vec) (J : Fin 2 → Vec) : Vec →ₗ[ℝ] Vec where
  toFun := fun t => t 0 • K + t 1 • N + t 2 • J 0 + t 3 • J 1
  map_add' := by
    intro u v
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' := by
    intro a u
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]

theorem frame_apply (t : Vec) :
    frame K N J t = t 0 • K + t 1 • N + t 2 • J 0 + t 3 • J 1 := rfl

theorem IsScreen.frame_components (s : M.IsScreen x K J) (n : M.IsPartner x K N J)
    (t : Vec) :
    -M.g x N (frame K N J t) / 2 = t 0 ∧ -M.g x K (frame K N J t) / 2 = t 1 ∧
    M.screenDual x J 0 (frame K N J t) = t 2 ∧
    M.screenDual x J 1 (frame K N J t) = t 3 := by
  have hnk := (M.g_symm s.at_point N K).trans n.paired
  have hnj (i : Fin 2) := (M.g_symm s.at_point N (J i)).trans (n.orth i)
  have hkj (i : Fin 2) := (M.g_symm s.at_point K (J i)).trans (s.orth i)
  simp [frame_apply, hnk, hnj, hkj, s.null, n.null, n.paired, M.screenDual_normal s.orth,
    M.screenDual_normal n.orth, M.screenDual_tangent s.regular]

theorem IsScreen.frame_surjective (s : M.IsScreen x K J) (n : M.IsPartner x K N J) :
    Function.Surjective (frame K N J) := by
  apply LinearMap.surjective_of_injective
  intro u v h
  obtain ⟨a,b,c,d⟩ := s.frame_components n u
  rw [h] at a b c d
  obtain ⟨a',b',c',d'⟩ := s.frame_components n v
  ext i
  fin_cases i
  · exact a.symm.trans a'
  · exact b.symm.trans b'
  · exact c.symm.trans c'
  · exact d.symm.trans d'

theorem IsScreen.expand (s : M.IsScreen x K J) (n : M.IsPartner x K N J) (Z : Vec) :
    Z = (-M.g x N Z / 2) • K + (-M.g x K Z / 2) • N + M.project x J Z := by
  obtain ⟨t,rfl⟩ := s.frame_surjective n Z
  obtain ⟨a,b,c,d⟩ := s.frame_components n t
  rw [a,b, project, Fin.sum_univ_two, c,d, frame_apply, add_assoc _ (_ • J 0) (_ • J 1)]

/-- Quadratic terms can be computed on the screen quotient without a choice
of extension of its angular representatives. -/
theorem IsScreen.pair_project (s : M.IsScreen x K J) {X Y : Vec}
    (hX : M.g x K X = 0) (hY : M.g x K Y = 0) :
    M.g x X Y = ∑ i, M.g x X (J i) * M.screenDual x J i Y := by
  obtain ⟨N,n⟩ := s.partner
  have h := congrArg (M.g x X) (s.expand n Y)
  have hxk := (M.g_symm s.at_point X K).trans hX
  simpa [project, hxk, hY, mul_comm] using h

theorem sum_diagonal (d : Covec) (Z : Vec) : ∑ i, d (axis i) * Z i = d Z := by
  conv_rhs => rw [← vec_expand Z, map_sum]
  simp [mul_comm]

/-- Full change-of-frame trace formula, including the two null terms. -/
theorem IsScreen.trace (s : M.IsScreen x K J) (n : M.IsPartner x K N J)
    (T : Vec →ₗ[ℝ] Vec) :
    ∑ i, T (axis i) i = -M.g x N (T K) / 2 - M.g x K (T N) / 2 +
      ∑ j, M.screenDual x J j (T (J j)) := by
  calc
    _ = ∑ i, ((-M.g x N (axis i) / 2) * T K i +
        (-M.g x K (axis i) / 2) * T N i +
        ∑ j, M.screenDual x J j (axis i) * T (J j) i) := by
      apply Finset.sum_congr rfl
      intro i _
      conv_lhs => rw [s.expand n (axis i)]
      simp [project]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have ha (a b : ℝ) : -a / 2 * b = -(a * b) * (2:ℝ)⁻¹ := by ring
      simp_rw [ha, ← Finset.sum_mul, Finset.sum_neg_distrib, sum_diagonal]
      rw [Finset.sum_comm]
      simp_rw [sum_diagonal]
      ring

/-- The trace of the raised angular block is exactly Ric(K,K). -/
theorem IsScreen.ric_eq (s : M.IsScreen x K J) :
    M.ric x K K = (tidal (M.gram x J) (M.block x K J)).trace := by
  obtain ⟨N,n⟩ := s.partner
  change ∑ i, M.REnd x K K (axis i) i = _
  rw [s.trace n]
  have h := (M.g_symm s.at_point K (M.R x N K K)).trans
    (M.R_radial_zero s.at_point N K K)
  simp only [REnd_apply, R_refl, map_zero, h, neg_zero, zero_div, sub_zero, zero_add]
  unfold tidal Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  simp only [screenDual_apply, Matrix.diag_apply, Matrix.mul_apply, block, rm]
  apply Finset.sum_congr rfl
  intro j _
  rw [M.g_symm s.at_point (J j)]

theorem IsScreen.tidal_trace (s : M.IsScreen x K J) (hv : M.IsVacuum) :
    (tidal (M.gram x J) (M.block x K J)).trace = 0 :=
  s.ric_eq.symm.trans (hv x s.at_point K K)

end Vacuum.Geometry.Lorentz
