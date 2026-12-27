module

public import Vacuum.Repair.WaveWindow

/-!
# Classical derivative bounds on normalized windows in physical coordinates
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

open Einstein

variable {ι : Type} [Fintype ι] {m : ℕ} {p x : Space} {ℓ e M : ℝ} {f : Scalar}

def shiftScale (p : Space) (ℓ : ℝ) (x : Space) := p+ℓ • x

lemma shiftScale_smooth (p : Space) (ℓ : ℝ) : ContDiff ℝ ∞ (shiftScale p ℓ) :=
  contDiff_const.add (contDiff_const_smul _)

lemma shiftScale_diff (hf : DifferentiableAt ℝ f (shiftScale p ℓ x)) (i : Index) :
    diff i (f ∘ shiftScale p ℓ) x = ℓ * diff i f (shiftScale p ℓ x) := by
  have hh := hf.hasFDerivAt.comp (f:=shiftScale p ℓ) x
    (((hasFDerivAt_id (𝕜:=ℝ) x).const_smul ℓ).const_add p)
  rw [diff,hh.fderiv,ContinuousLinearMap.comp_apply]
  exact map_smul _ ℓ _

lemma shiftScale_jet (hf : ContDiffAt ℝ m f (shiftScale p ℓ x)) (w : Word)
    (hw : w.length ≤ m) :
    jet w (f ∘ shiftScale p ℓ) x = ℓ^w.length * jet w f (shiftScale p ℓ x) := by
  induction w generalizing x with
  | nil => simp
  | cons i w ih =>
    rw [List.length_cons] at hw
    have he : jet w (f ∘ shiftScale p ℓ) =ᶠ[𝓝 x]
        (ℓ^w.length) • (jet w f ∘ shiftScale p ℓ) := by
      filter_upwards [((shiftScale_smooth p ℓ).continuous.tendsto x).eventually
        (hf.eventually (by simp))] with y hy
      exact ih hy (by omega)
    have hd := jet_differentiable_at hf w hw
    have hs := (hd.comp x (((shiftScale_smooth p ℓ).differentiable (by simp)) x)).hasFDerivAt
    rw [jet_cons,diff,he.fderiv_eq,(hs.const_smul (ℓ^w.length)).fderiv]
    change ℓ^w.length * diff i (jet w f ∘ shiftScale p ℓ) x = _
    rw [shiftScale_diff hd,List.length_cons,
      pow_succ,mul_assoc]
    rfl

lemma normalized (hℓ : 0 < ℓ) (hx : ‖x-p‖ < 2*ℓ) :
    ∃ y, ‖y‖ < 2 ∧ shiftScale p ℓ y = x := by
  refine ⟨ℓ⁻¹ • (x-p),?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hℓ),inv_mul_lt_iff₀ hℓ,mul_comm]
    exact hx
  simp [shiftScale,smul_inv_smul₀ hℓ.ne']

lemma window.bound {U : Wave.Field ι} (h : window m p ℓ M U) (hℓ : 0 < ℓ)
    (hx : ‖x-p‖ < 2*ℓ) {i : ι} (hf : ContDiffAt ℝ ∞ (U i) x) (w : Word)
    (hw : w.length+2 ≤ m) : ℓ^w.length * |jet w (U i) x| ≤ embedding 4 * M := by
  obtain ⟨V,hv,he,ha⟩ := h
  obtain ⟨y,hy,rfl⟩ := normalized hℓ hx
  have heq : V i =ᶠ[𝓝 y] U i ∘ shiftScale p ℓ :=
    (continuous_norm.continuousAt.eventually (gt_mem_nhds hy)).mono fun _ ht => ha _ ht i
  have hh := (hv.sup (by norm_num) w hw i y).trans
    (mul_le_mul_of_nonneg_left he (embedding_nonneg _))
  rw [(jet_local heq w).eq_of_nhds,shiftScale_jet (contDiffAt_infty.mp hf m) w
    (by omega),abs_mul,abs_of_pos (pow_pos hℓ _)] at hh
  exact hh

def localJet (m : ℕ) (p : Space) (ℓ e : ℝ) (U : Wave.Field ι) : Prop :=
  ∀ x, ‖x-p‖ < 3*ℓ → ∀ i, ContDiffAt ℝ ∞ (U i) x ∧ AtMost m e x (U i)

def clipped (p : Space) (ℓ : ℝ) (U : Wave.Field ι) : Wave.Field ι :=
  fun i => gate 2 * (U i ∘ shiftScale p ℓ)

omit [Fintype ι] in
lemma localJet.scale {U : Wave.Field ι} (h : localJet m p ℓ e U)
    (hℓ : 0 < ℓ) (hl : ℓ ≤ 1) (he : 0 ≤ e) (hx : ‖x‖ ≤ 5/4*2) (i : ι) :
    ContDiffAt ℝ ∞ (U i ∘ shiftScale p ℓ) x ∧ AtMost m e x (U i ∘ shiftScale p ℓ) := by
  have hx' : ‖shiftScale p ℓ x-p‖ < 3*ℓ := by
    rw [shiftScale,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hℓ,mul_comm]
    exact mul_lt_mul_of_pos_right (by linarith) hℓ
  obtain ⟨hu,hv⟩ := h _ hx' i
  refine ⟨hu.comp _ (shiftScale_smooth p ℓ).contDiffAt,fun w hw => ?_⟩
  rw [shiftScale_jet (contDiffAt_infty.mp hu m) w hw,abs_mul,abs_of_pos (pow_pos hℓ _)]
  exact (mul_le_mul_of_nonneg_left (hv w hw) (pow_pos hℓ _).le).trans
    (mul_le_of_le_one_left he (pow_le_one₀ hℓ.le hl))

end LocalWave
end Vacuum.Repair
