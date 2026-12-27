module

public import Vacuum.Geometry.OpticalEquations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The scalar tr(S²) in Raychaudhuri is nonnegative, although the mixed
endomorphism S need not be symmetric for the round metric.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

theorem tf_selfadjoint {G H : Screen} (hg : G.transpose = G) (hh : H.transpose = H)
    (hn : G.det ≠ 0) :
    (G * tf (mixed G H)).transpose = G * tf (mixed G H) := by
  rw [tf, mul_sub, mixed_cancel hn, Matrix.mul_smul, mul_one, Matrix.transpose_sub,
    Matrix.transpose_smul, hg, hh]

theorem pivot_ne_zero {G : Screen} (hg : G.transpose = G) (hp : 0 < G.det) :
    G 0 0 ≠ 0 := by
  have hs : G 1 0 = G 0 1 := congrArg (fun A : Screen => A 0 1) hg
  intro hz
  rw [Matrix.det_fin_two, hz, hs] at hp
  nlinarith [sq_nonneg (G 0 1)]

theorem shear_energy_identity {G S : Screen}
    (hg : G.transpose = G) (hs : (G*S).transpose = G*S) (ht : S.trace = 0) :
    G 0 0 ^ 2 * rate (S * S) =
      (G 0 0 * S 0 0 + G 0 1 * S 1 0) ^ 2 + G.det * (S 1 0) ^ 2 := by
  have ht' : S 1 1 = - S 0 0 := by rw [Matrix.trace_fin_two] at ht; linarith
  have hg' : G 1 0 = G 0 1 := congrArg (fun A : Screen => A 0 1) hg
  have h : (G*S) 0 1 = (G*S) 1 0 := congrArg (fun A : Screen => A 1 0) hs
  simp only [Matrix.mul_apply, Fin.sum_univ_two, ht', hg'] at h
  simp only [rate, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.det_fin_two, ht', hg']
  linear_combination (G 0 0 * S 1 0) * h

theorem shear_energy_nonneg {G S : Screen}
    (hg : G.transpose = G) (hp : 0 < G.det)
    (hs : (G*S).transpose = G*S) (ht : S.trace = 0) : 0 ≤ (S*S).trace := by
  have h : 0 ≤ G 0 0 ^ 2 * rate (S*S) := by
    rw [shear_energy_identity hg hs ht]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hp.le (sq_nonneg _))
  have e := nonneg_of_mul_nonneg_right h (sq_pos_of_ne_zero (pivot_ne_zero hg hp))
  unfold rate at e
  linarith

theorem shear_energy_zero {G S : Screen}
    (hg : G.transpose = G) (hp : 0 < G.det)
    (hs : (G*S).transpose = G*S) (ht : S.trace = 0) :
    (S*S).trace = 0 ↔ S = 0 := by
  refine ⟨fun hz => ?_, fun h => by simp [h]⟩
  have h := shear_energy_identity hg hs ht
  rw [rate, hz, zero_div, mul_zero] at h
  have hw : S 1 0 = 0 := by
    by_contra w
    linarith [sq_nonneg (G 0 0 * S 0 0 + G 0 1 * S 1 0), mul_pos hp (sq_pos_of_ne_zero w)]
  have ha := pivot_ne_zero hg hp
  have hu : S 0 0 = 0 := by
    simp [hw] at h
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp h.symm)).resolve_left ha
  have ht' : S 1 1 = 0 := by simpa [Matrix.trace_fin_two, hu] using ht
  have hv : S 0 1 = 0 := by
    have e : (G*S) 0 1 = (G*S) 1 0 := congrArg (fun A : Screen => A 1 0) hs
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hu, ht', hw, ha] using e
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

namespace Lorentz

open Filter
open scoped Topology

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {M : Lorentz} {σ : P → Vec} {k : P} {a : Fin 2 → P}
    {r : ℝ → P} {s : ℝ}

theorem CutAt.energy (h : M.CutAt σ k a (r s)) (hr : HasDerivAt r k s) :
    let S := cutShear (M.cut σ a ∘ r) s
    0 ≤ (S*S).trace ∧ ((S*S).trace = 0 ↔ S = 0) := by
  have hg := M.gram_symm h.inside (variations σ a (r s))
  have hh : (M.shape σ k a (r s)).transpose = M.shape σ k a (r s) :=
    Matrix.ext fun i j => h.shape_symm j i
  have hself := tf_selfadjoint hg hh h.positive.ne'
  dsimp only
  rw [cutShear_eq (h.metric_deriv hr) h.positive]
  exact ⟨shear_energy_nonneg hg h.positive hself (trace_tf _),
    shear_energy_zero hg h.positive hself (trace_tf _)⟩

theorem vacuum_concavity (hv : M.IsVacuum)
    (hr : ∀ᶠ t in 𝓝 s, HasDerivAt r k t)
    (hcut : ∀ᶠ t in 𝓝 s, M.CutAt σ k a (r t)) :
    let γ := M.cut σ a ∘ r
    let φ := area ∘ γ
    deriv (deriv φ) s ≤ 0 ∧ (deriv (deriv φ) s = 0 ↔ cutShear γ s = 0) := by
  obtain ⟨_,hp,_,_,hdd,_⟩ := M.vacuum_optics hv hr hcut
  obtain ⟨hn,hz⟩ := hcut.self_of_nhds.energy hr.self_of_nhds
  dsimp only
  rw [hdd.deriv]
  constructor
  · exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hn) hp.le
  · rw [mul_eq_zero, or_iff_left hp.ne', mul_eq_zero, or_iff_right (by norm_num)]
    exact hz

end Lorentz
end Vacuum.Geometry
