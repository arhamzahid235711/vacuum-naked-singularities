module

public import Vacuum.Fixed.Radii
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/- Independent audit model for 75bcb67. Round chart and exact linear cut
response. No vacuum realizability is claimed. -/
@[expose] public section
noncomputable section
open Filter Topology
namespace Vacuum.Fixed.Audit

def round : Charts where
  A := {
    toFun := roundA
    map_add' := by
      intro x y
      apply lp.ext
      funext i
      cases i with
      | zero => exact (add_zero (0 : ℝ)).symm
      | succ i => simp only [roundA, map_add]; rfl
    map_smul' := by
      intro a x
      apply lp.ext
      funext i
      cases i with
      | zero => exact (mul_zero a).symm
      | succ i => simp only [roundA, map_smul]; rfl }
  B := {
    toFun := roundB
    map_add' := roundB_add
    map_smul' := roundB_smul }
  back := LinearEquiv.refl ℝ _

theorem control (S : Set Inputs) : Charts.Control (fun _ ↦ round) S := by
  constructor
  · refine ⟨⟨1, fun _ _ v ↦ ?_⟩, fun _ ↦ continuousOn_const⟩
    change ‖lower 0 (roundA v)‖ ≤ _
    rw [one_mul, roundA]
    apply le_trans (norm_diag_le _ _ _ _ _)
    rw [one_mul, norm_addMeanZero]
    apply le_trans (norm_diag_le _ _ _ _ _)
    exact (one_mul _).le
  · refine ⟨⟨2, fun _ _ v ↦ ?_⟩, fun _ ↦ continuousOn_const⟩
    change ‖lower 0 (roundB v)‖ ≤ _
    suffices he : lower 0 (roundB v) = roundB (lower 1 v) by
      rw [he]
      exact roundB_bound _
    apply lp.ext
    funext i
    cases i with
    | zero => simp
    | succ i => simp only [lower_apply, Nat.add_zero, roundB_succ]; ring

def cut (k : ℕ) (x : Coeff) : Coeff :=
  diagonal (fun i ↦ (shift i)⁻¹) (7/4) (by norm_num) shift_inv_bound
    ((1/2 : ℝ) • unweight k x)

theorem cut_exact (k : ℕ) (c : Coeff) :
    cutLinear (cut k (lower 0 c)) = unweight (k+1) c := by
  apply lp.ext
  funext i
  change 2 * (shift i * ((shift i)⁻¹ * (1/2 * unweight k (lower 0 c) i))) = _
  rw [mul_inv_cancel_left₀ (shift_nonzero _)]
  simp only [unweight_apply, lower_apply, Nat.add_zero, pow_succ, mul_inv_rev]
  ring

def model (k : ℕ) : Family := fun _ _ x ↦ ⟨0, cut k x.2, round, 0, 0, 0⟩

theorem exact_cut (k : ℕ) (v c : Coeff) (d ε : ℝ) :
    (model k d ε (inputs v c)).displacement = 0 ↔ c = 0 := by
  change cut k (lower 0 c) = 0 ↔ c = 0
  constructor
  · intro h
    apply unweight_injective (k+1)
    rw [← cut_exact, h, cutLinear, map_zero, map_zero, smul_zero]
  · intro h
    simp [h, cut]

theorem atAmplitude (k n : ℕ) (z : Coeff) (r d ε : ℝ) (he : 0 < ε) :
    AtAmplitude k n (model k d ε) z r d ‖z‖ 0 ε := by
  refine ⟨⟨?_, ?_, ?_, control _⟩, fun _ ↦ continuousOn_const, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg he.le, mul_comm]
  · intro x _
    change round.Near n 0 0
    refine ⟨le_rfl, le_rfl, ?_, ?_, ?_, ?_⟩
    · intro h
      change ‖roundB h - roundB h‖ ≤ (0:ℝ) * ‖h‖
      simp
    · intro h
      change ‖project n (roundA h - roundA h)‖ ≤ (0:ℝ) * ‖h‖
      rw [project_sub, sub_self, norm_zero, zero_mul]
    · intro h
      change ‖project n (roundA h - roundA h)‖ ≤ (0:ℝ) * ‖h‖
      rw [project_sub, sub_self, norm_zero, zero_mul]
    · intro l
      change ‖extend l - extend l‖ ≤ (0:ℝ) * ‖l‖
      simp
  · intro x _
    simp [Charts.TargetBound, model, round]
  · intro v c _
    change CutRemainder k c 0 (cut k (lower 0 c)) 0
    simp only [CutRemainder, cut_exact, zero_sub, map_neg, neg_add_cancel, norm_zero, zero_mul]
    exact le_rfl
  · intro _ _
    norm_num [model]
  · intro _ _
    simp [model]

theorem rayLimits (k : ℕ) (z : Coeff) (r : ℝ) : RayLimits (model k) z r := by
  refine ⟨⟨fun _ ↦ 0, tendsto_const_nhds, ?_⟩, ?_⟩
  · exact Eventually.of_forall fun d b hb ↦ Eventually.of_forall fun _ _ _ ↦ by
      simpa [model] using hb.le
  · exact Eventually.of_forall fun _ b hb ↦ Eventually.of_forall fun _ _ _ ↦ hb.le

theorem nonvacuity (k n : ℕ) (z : Coeff) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      Both n (model k d ε) (ε • z) (r*ε) d :=
  all_small_amplitudes (k := k) hr (norm_nonneg z) le_rfl
    (Eventually.of_forall fun d ↦ eventually_mem_nhdsWithin.mono fun ε he ↦
      atAmplitude k n z r d ε he) (rayLimits k z r)

theorem unique_projected {n : ℕ} {z x : Coeff}
    (hp : round.Prescribed n z x) : x = z := by
  obtain ⟨l, hl⟩ := (round.rows_iff x z).mpr hp
  have h : roundRows (x,l) = roundRows (roundSeed n z) := by
    apply Prod.ext
    · have h := congrArg Prod.fst hl
      exact h
    · change low n x = low n z
      rw [← project_roundA n x]
      exact congrArg Prod.snd hl
  exact congrArg Prod.fst ((roundIso n).injective h)

theorem coincident (k n : ℕ) (d ε : ℝ) (z v c : Coeff)
    (hp : (model k d ε (inputs v c)).charts.Prescribed n (ε • z) v)
    (he : (model k d ε (inputs v c)).expansion = c) :
    v = ε • z ∧ c = 0 := ⟨unique_projected hp, he.symm⟩

end Vacuum.Fixed.Audit
