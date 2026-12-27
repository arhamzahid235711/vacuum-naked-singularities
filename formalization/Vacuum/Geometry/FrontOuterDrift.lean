module

public import Vacuum.Geometry.FrontDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The nonlinear drift expansion is small right out to the edge
of each enlarged square, with no bootstrap there. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Set Filter Complex
open scoped Topology

def rim : Set Point := square 2 ∩ {y | 1 ≤ radialSq y}

def partner (z : Point) := cutoff z • fderiv ℝ invert (invert z)

def localCut (z : Point) := cutoff z • ContinuousLinearMap.id ℝ Point

variable {z : Point} {E L : Tetrad} {v : ℝ}

theorem rim_compact : IsCompact rim :=
  isCompact_Icc.inter_right (isClosed_le continuous_const
    (continuous_iff_continuousAt.mpr fun y => (radialSq_reg y 1).continuousAt))

theorem rim_punctured (hz : z ∈ rim) : z ∈ punctured := zero_lt_one.trans_le (show 1 ≤ radialSq z from hz.2)

theorem partner_reg (hz : z ∈ rim) : ContDiffAt ℝ 1 partner z := by
  have he := rim_punctured hz
  exact (cutoff_reg z).smul (((invert_reg (invert_mem he) 2).fderiv_right
    (by norm_num)).comp z (invert_reg he 1))

theorem Crosses.velocity_switch (h : Crosses E L) (hv : v ∈ doubled)
    (hz : z ∈ punctured) :
    velocity L v (invert z) = D (velocity E v z) invert z := by
  have he := h _ hv _ hz
  have ht : angles (place 0 v z) ∈ punctured := by rw [angle_place]; exact hz
  rw [transition,chart_derivative ht,angle_place] at he
  rw [velocity,he,map_add]
  change angles (axial _) + angles (place 0 0 _) = _
  rw [angle_place]
  have h0 (a : Vec) : angles (axial a) = 0 := by
    ext i; fin_cases i <;> rfl
  rw [h0,zero_add]
  rfl

theorem Crosses.drift_partner (h : Crosses E L) (hv : v ∈ doubled)
    (hz : z ∈ punctured) :
    drift E v =ᶠ[𝓝 z] pull partner invert (velocity L v) := by
  filter_upwards [punctured_open.eventually_mem hz] with a ha
  have he : invert ∘ invert =ᶠ[𝓝 a] id :=
    (punctured_open.eventually_mem ha).mono fun _ hy => invert_involutive hy
  have hh := D_congr he (velocity E v a)
  rw [D_comp _ ((invert_reg (invert_mem ha) 1).differentiableAt one_ne_zero)
    ((invert_reg ha 1).differentiableAt one_ne_zero),D_id] at hh
  rw [pull,partner,h.velocity_switch hv ha,drift]
  exact congrArg (cutoff a • ·) hh.symm

def Mild (E : Tetrad) (B : ℝ) :=
  ∀ v ∈ doubled, ∀ z ∈ disk, Slow (velocity E v) z B

theorem drift_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B E L, 0 ≤ B → Crosses E L → Mild E B → Mild L B →
      ∀ t ∈ doubled, (∀ z ∈ disk, DifferentiableAt ℝ (velocity E t) z) →
      (∀ z ∈ disk, DifferentiableAt ℝ (velocity L t) z) →
      ∀ z ∈ square 2, div (drift E t) z ≤ C*B := by
  have ha : ∀ y ∈ square 2, ContDiffAt ℝ 1 localCut y :=
    fun y _ => (cutoff_reg y).smul contDiffAt_const
  obtain ⟨C,hC,hc⟩ := pull_bound (Φ:=id) (S:=square 2) isCompact_Icc ha
    (fun _ _ => contDiffAt_id)
  obtain ⟨D,hD,hd⟩ := pull_bound rim_compact (fun _ h => partner_reg h)
    (fun _ h => invert_reg (rim_punctured h) 1)
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro B E L hB h he hl t ht hf hg y hy
  rw [add_mul]
  by_cases h₀ : y ∈ disk
  · exact (hc y hy B _ (hf y h₀) (he _ ht _ h₀)).trans (le_add_of_nonneg_right
      (mul_nonneg hD hB))
  obtain ⟨hz,hi⟩ := invert_disk_compl (z:=y) h₀
  have hr : y ∈ rim := ⟨hy,le_of_not_ge (fun h => h₀ (disk_of_sq h))⟩
  have ht' : div (drift E t) y = div (pull partner invert (velocity L t)) y :=
    Finset.sum_congr rfl fun i _ => congrFun (D_congr (h.drift_partner ht hz) (dir i)) i
  rw [ht']
  exact (hd y hr B _ (hg _ hi) (hl _ ht _ hi)).trans (le_add_of_nonneg_left
    (mul_nonneg hC hB))

end Vacuum.Geometry.Spin.Spherical.Round.Front
