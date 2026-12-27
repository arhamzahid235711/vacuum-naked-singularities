module

public import Vacuum.Geometry.Congruence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
A canonical second null normal, including its differentiability in families.
The auxiliary coordinate pairing used in the construction disappears by
pointwise uniqueness. The two-dimensional Gram inverse is only used where
the angular determinant is nonzero.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Filter
open scoped Topology

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem det_diff {G : P → Screen} {p : P}
    (h : ∀ i j, DifferentiableAt ℝ (fun q => G q i j) p) :
    DifferentiableAt ℝ (fun q => (G q).det) p := by
  simp only [Matrix.det_fin_two]
  exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

theorem inv_diff {G : P → Screen} {p : P}
    (h : ∀ i j, DifferentiableAt ℝ (fun q => G q i j) p)
    (hd : (G p).det ≠ 0) (i j : Fin 2) :
    DifferentiableAt ℝ (fun q => (G q)⁻¹ i j) p := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  refine ((det_diff h).inv hd).mul ?_
  simp only [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact h 1 1
  · exact (h 0 1).neg
  · exact (h 1 0).neg
  · exact h 0 0

namespace Lorentz

variable (M : Lorentz) {x K N N' : Vec} {J : Fin 2 → Vec}

/-- A smooth covector which takes the value −2 on the nonzero vector K. -/
def seed (K : Vec) : Covec :=
  (-2 * (∑ j, K j * K j)⁻¹) • (∑ i, K i • coord i)

theorem seed_denom (hnz : K ≠ 0) : 0 < ∑ j, K j * K j := by
  obtain ⟨i,hi⟩ : ∃ i, K i ≠ 0 := by
    by_contra! h
    exact hnz (funext h)
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

theorem seed_apply (hnz : K ≠ 0) : seed K K = -2 := by
  simp only [seed, smul_apply, smul_eq_mul, sum_apply, coord_apply, mul_assoc,
    inv_mul_cancel₀ (seed_denom hnz).ne', mul_one]

theorem seed_diff (hnz : K ≠ 0) : DifferentiableAt ℝ seed K := by
  have h (i : Fin 4) : DifferentiableAt ℝ (fun v : Vec => v i) K := (coord i).differentiableAt
  exact ((differentiableAt_const (-2:ℝ)).mul
    ((DifferentiableAt.fun_sum fun i _ => (h i).mul (h i)).inv (seed_denom hnz).ne')).smul
    (DifferentiableAt.fun_sum fun i _ => (h i).smul (differentiableAt_const (coord i)))

def transverse (x K : Vec) (J : Fin 2 → Vec) : Vec :=
  M.sharp x (seed K) - M.project x J (M.sharp x (seed K))

/-- The unique null partner with g(K,N) = −2 and N normal to the cut. -/
def conjugate (x K : Vec) (J : Fin 2 → Vec) : Vec :=
  let V := M.transverse x K J
  V + (M.g x V V * (4:ℝ)⁻¹) • K

variable {M}

theorem IsScreen.conjugate_partner (s : M.IsScreen x K J) :
    M.IsPartner x K (M.conjugate x K J) J := by
  let V := M.transverse x K J
  have hV : M.g x K V = -2 := by
    have hk (j : Fin 2) : M.g x K (J j) = 0 :=
      (M.g_symm s.at_point _ _).trans (s.orth j)
    have hW : M.g x K (M.sharp x (seed K)) = -2 := by
      rw [M.g_symm s.at_point, M.lower_sharp s.at_point, seed_apply s.nz]
    simp [V, transverse, project, hW, hk]
  have hJV (j : Fin 2) : M.g x (J j) V = 0 := by
    unfold V transverse
    rw [map_sub, M.project_pair s.regular, sub_self]
  change M.IsPartner x K (V + (M.g x V V * (4:ℝ)⁻¹) • K) J
  refine ⟨?_, ?_, ?_⟩
  · simp [s.null, hV]
  · have hvk := (M.g_symm s.at_point V K).trans hV
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, s.null, hV, hvk]
    ring
  · intro j
    simp [hJV, s.orth]

theorem IsScreen.partner_unique (s : M.IsScreen x K J)
    (hn : M.IsPartner x K N J) (hn' : M.IsPartner x K N' J) : N = N' := by
  have e : N' = (-M.g x N N' / 2) • K + N := by
    have h := s.expand hn N'
    simpa [project, M.screenDual_normal hn'.orth, hn'.paired] using h
  have h := hn'.null
  have hnk := (M.g_symm s.at_point N K).trans hn.paired
  rw [e] at h
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, s.null, hn.null,
    hn.paired, hnk] at h
  have hv : M.g x N N' = 0 := by linear_combination h / 2
  simpa [hv] using e.symm

variable {σ : P → Vec} {k : P} {a : Fin 2 → P} {p : P}

/-- Conjugate null normal along the parameter map. -/
def normalField (M : Lorentz) (σ : P → Vec) (k : P) (a : Fin 2 → P) (p : P) : Vec :=
  M.conjugate (σ p) (D k σ p) (variations σ a p)

theorem CutAt.partner (h : M.CutAt σ k a p) :
    M.IsPartner (σ p) (D k σ p) (M.normalField σ k a p) (variations σ a p) :=
  h.screen.conjugate_partner

theorem CutAt.proj_diff (h : M.CutAt σ k a p) {Y : P → Vec}
    (hY : DifferentiableAt ℝ Y p) :
    DifferentiableAt ℝ (fun q => M.project (σ q) (variations σ a q) (Y q)) p := by
  unfold project
  apply DifferentiableAt.fun_sum
  intro i _
  refine DifferentiableAt.smul (c := fun q => M.screenDual (σ q) (variations σ a q) i (Y q)) ?_ (h.D_diff (a i))
  simp only [screenDual_apply]
  apply DifferentiableAt.fun_sum
  intro j _
  exact (inv_diff h.cut_diff h.positive.ne' i j).mul
    (M.pair_diff h.inside h.diff (h.D_diff (a j)) hY)

theorem CutAt.normal_diff (h : M.CutAt σ k a p) :
    DifferentiableAt ℝ (M.normalField σ k a) p := by
  have hs := (M.sharp_regular h.inside (M.regular _ h.inside)).differentiableAt
    (by norm_num)
  have hw := (hs.comp p h.diff).clm_apply ((seed_diff h.nz).comp p (h.D_diff k))
  have hv := hw.fun_sub (h.proj_diff hw)
  exact hv.fun_add (((M.pair_diff h.inside h.diff hv hv).mul
    (differentiableAt_const ((4:ℝ)⁻¹))).smul (h.D_diff k))

end Lorentz
end Vacuum.Geometry
