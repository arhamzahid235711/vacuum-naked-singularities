module

public import Vacuum.Repair.Spatial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The exact repaired data on the launch balls. The core estimate
is uniform on the full ball of radius L/(2a), even when the number
of participating annuli diverges. No Hölder loss at this step. -/
@[expose] public section
noncomputable section

namespace Vacuum.Repair

open Set Metric

structure LaunchJets (m : ℕ) (C r : ℝ) (s : Set Space) (R : Data) : Prop where
  g : ∀ i j (w : Word), w.length ≤ m+2 → ∀ x ∈ s,
    |jet w (dilate r 1 ((R-Data.flat).met i j)) x| ≤ C
  K : ∀ i j (w : Word), w.length ≤ m+1 → ∀ x ∈ s,
    |jet w (dilate r r ((R-Data.flat).curv i j)) x| ≤ C

variable {m : ℕ} {a L C d α r : ℝ} {D R : Data}

private theorem jet_tighten {f : Scalar} {c c' : ℝ} {x y : Space}
    (hf : ContDiff ℝ m f) (ha : 0 < a) (hr : a ≤ r) (hc : 0 ≤ c) (hcc : c ≤ c')
    (hxy : r • y = a • x) (w : Word) (hw : w.length ≤ m) :
    |jet w (dilate a c f) x| ≤ |jet w (dilate r c' f) y| := by
  rw [jet_dilate hf _ _ w hw,jet_dilate hf _ _ w hw]
  unfold dilate
  rw [hxy,abs_mul,abs_mul (c'*_),abs_of_nonneg (mul_nonneg hc (pow_nonneg ha.le _)),
    abs_of_nonneg (mul_nonneg (hc.trans hcc) (pow_nonneg (ha.le.trans hr) _))]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hcc (pow_le_pow_left₀ ha.le hr _) (pow_nonneg ha.le _) (hc.trans hcc))
    (abs_nonneg _)

private theorem core_scale (ha : 0 < a) {x : Space} (hx : a*‖x‖ < L/2)
    (h : ¬‖x‖ < 2) :
    ∃ r : ℝ, a ≤ r ∧ r < L/2 ∧ ∃ y ∈ annulus, r • y = a • x := by
  have hx' : 0 < ‖x‖ := by linarith
  refine ⟨a*‖x‖,le_mul_of_one_le_right ha.le (by linarith),hx,‖x‖⁻¹ • x,?_,?_⟩
  · unfold annulus
    rw [Set.mem_ofPred_eq,inverse_norm hx' x,div_self hx'.ne']
    norm_num
  rw [smul_smul,mul_assoc,mul_inv_cancel₀ hx'.ne',mul_one]

namespace SpatialRepair

variable (h : SpatialRepair m α d a L C D R)
include h

theorem core_region (ha : 0 < a) :
    LaunchJets m C a {x | a*‖x‖ < L/2} R := by
  have hf := (h.smooth.sub Data.smooth_flat).regular m
  constructor <;> intro i j w hw x hx
  · by_cases hx' : ‖x‖ < 2
    · exact (h.core.g i j).bound w hw x (by simpa using hx')
    obtain ⟨r,hr,hr',y,hy,hxy⟩ := core_scale ha hx hx'
    apply (jet_tighten (hf.g i j) ha hr zero_le_one le_rfl hxy w hw).trans
    exact ((h.annular r hr hr').g i j).bound w hw y hy
  by_cases hx' : ‖x‖ < 2
  · exact (h.core.K i j).bound w hw x (by simpa using hx')
  obtain ⟨r,hr,hr',y,hy,hxy⟩ := core_scale ha hx hx'
  apply (jet_tighten (hf.K i j) ha hr ha.le hr hxy w hw).trans
  exact ((h.annular r hr hr').K i j).bound w hw y hy

theorem core_ball (ha : 0 < a) {B : ℝ} (hB : a*B ≤ L/2) :
    LaunchJets m C a {x | ‖x‖ < B} R :=
  let h' := h.core_region ha
  ⟨fun i j w hw x hx => h'.g i j w hw x ((mul_lt_mul_of_pos_left hx ha).trans_le hB),
   fun i j w hw x hx => h'.K i j w hw x ((mul_lt_mul_of_pos_left hx ha).trans_le hB)⟩

theorem centered (hr : a ≤ r) (hr' : r < L/2) {x₀ : Space} (hx₀ : ‖x₀‖ = 1) :
    LaunchJets m C r {x | ‖x-x₀‖ < 1/4} R := by
  have hm : ∀ x : Space, ‖x-x₀‖ < 1/4 → x ∈ annulus := by
    intro x hx
    have ht := abs_le.mp (abs_norm_sub_norm_le x x₀)
    constructor <;> linarith
  exact ⟨fun i j w hw x hx => ((h.annular r hr hr').g i j).bound w hw x (hm x hx),
    fun i j w hw x hx => ((h.annular r hr hr').K i j).bound w hw x (hm x hx)⟩

end SpatialRepair
end Vacuum.Repair
