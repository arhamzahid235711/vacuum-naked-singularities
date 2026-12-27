module

public import Vacuum.Geometry.RoundForwardBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A uniform integral estimate for a finite expansion. The constants
are allowed to depend on the word, never on the regularization or
the cut. The auxiliary predicate P identifies the desired family
of actual spacetime fields and the right-hand side d.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Set MeasureTheory

variable {f g : Section} {K : Set Vec}

theorem patch_add (hf : ContinuousOn f disk) (hg : ContinuousOn g disk) :
    patch (fun z => f z + g z) ≤ 2 * patch f + 2 * patch g := by
  have hi : IntegrableOn (fun z => ‖f z‖^2) disk volume :=
    (hf.norm.pow 2).integrableOn_Icc
  have hj : IntegrableOn (fun z => ‖g z‖^2) disk volume :=
    (hg.norm.pow 2).integrableOn_Icc
  rw [patch,patch,patch,← integral_const_mul,← integral_const_mul,
    ← integral_add (hi.const_mul _) (hj.const_mul _)]
  apply setIntegral_mono_on (((hf.fun_add hg).norm.pow 2).integrableOn_Icc)
    ((hi.const_mul _).add (hj.const_mul _)) disk_measurable
  intro z _
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  change _ ≤ 2 * ‖f z‖ ^ 2 + 2 * ‖g z‖ ^ 2
  nlinarith [sq_nonneg (‖f z‖-‖g z‖)]

theorem patch_mul {B : ℝ} (hf : ContinuousOn f disk) (hg : ContinuousOn g disk)
    (hb : ∀ z ∈ disk, ‖f z‖ ≤ B) :
    patch (fun z => f z * g z) ≤ B^2 * patch g := by
  have hi : IntegrableOn (fun z => ‖g z‖^2) disk volume :=
    (hg.norm.pow 2).integrableOn_Icc
  rw [patch,patch,← integral_const_mul]
  apply setIntegral_mono_on (((hf.fun_mul hg).norm.pow 2).integrableOn_Icc)
    (hi.const_mul _) disk_measurable
  intro z hz
  change ‖f z * g z‖ ^ 2 ≤ _
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb z hz) 2) (sq_nonneg _)

theorem patch_congr (he : EqOn f g disk) : patch f = patch g :=
  setIntegral_congr_fun disk_measurable fun _ hz => congrArg (fun w : ℂ => ‖w‖ ^ 2) (he hz)

namespace Transfer

abbrev Claim := Scalar → ℝ → ℝ → ℝ → Prop

def Measured (n : ℕ) (K : Set Vec) (P : Claim) (F : Family Scalar) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f u v d, onTile K u v → sliceReg (n+1) f u v → P f u v d →
    ContinuousOn (F f ∘ place u v) disk ∧ patch (F f ∘ place u v) ≤ C*d

variable {n : ℕ} {P : Claim} {A : Atoms Scalar} {F : Family Scalar}

theorem span_measured (hc : IsCompact K) (hk : K ⊆ Calc.patch)
    (h : Span (Repair.test n) A F) (ha : ∀ G, A G → Measured n K P G) :
    Measured n K P F := by
  induction h with
  | basic h => exact ha _ h
  | zero =>
    refine ⟨0,le_rfl,fun _ _ _ _ _ _ _ => ⟨continuousOn_const,?_⟩⟩
    simp [patch]
  | add _ _ h j =>
    obtain ⟨C,hC,hh⟩ := h
    obtain ⟨B,hB,hj⟩ := j
    refine ⟨2*C+2*B,by positivity,fun f u v d ht hf hp => ?_⟩
    obtain ⟨hg,hG⟩ := hh f u v d ht hf hp
    obtain ⟨hl,hL⟩ := hj f u v d ht hf hp
    refine ⟨hg.fun_add hl,(patch_add hg hl).trans ?_⟩
    rw [add_mul,mul_assoc,mul_assoc 2 B]
    exact add_le_add (mul_le_mul_of_nonneg_left hG (by norm_num))
      (mul_le_mul_of_nonneg_left hL (by norm_num))
  | @mul a _ hh _ h =>
    have he : ContinuousOn a K := fun x hx => (hh x (hk hx)).continuousAt.continuousWithinAt
    obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn he
    obtain ⟨C,hC,hc⟩ := h
    refine ⟨B^2*C,by positivity,fun f u v d ht hf hp => ?_⟩
    obtain ⟨hg,hG⟩ := hc f u v d ht hf hp
    have hw : ContinuousOn (a ∘ place u v) disk :=
      he.comp (fun z _ => (place_regular u v z 1).continuousAt.continuousWithinAt) (fun z => ht z)
    refine ⟨hw.fun_mul hg,(patch_mul hw hg (fun z hz => hB _ (ht z hz))).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hG (sq_nonneg _)
  | @eq L G _ he h =>
    obtain ⟨C,hC,hc⟩ := h
    refine ⟨C,hC,fun f u v d ht hf hp => ?_⟩
    obtain ⟨hg,hG⟩ := hc f u v d ht hf hp
    have hw : EqOn (G f ∘ place u v) (L f ∘ place u v) disk :=
      fun z hz => (he f _ (hk (ht z hz)) (hf z)).symm
    exact ⟨hg.congr hw,(patch_congr hw).trans_le hG⟩

end Transfer
end Vacuum.Geometry.Spin.Spherical.Round
