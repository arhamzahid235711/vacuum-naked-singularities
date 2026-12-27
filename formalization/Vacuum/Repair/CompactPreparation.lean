module

public import Vacuum.Repair.SpatialTruncation

/-!
# Smooth compact preparation at a fixed physical scale from local classical data
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

open Einstein

variable {ι κ : Type} [Fintype ι] [Fintype κ] {m : ℕ} {R S ℓ e M : ℝ}
    {p : Space} {U : Wave.Field ι} {f : κ → Base ι → ℝ}

def classicalBall (m : ℕ) (R e : ℝ) (U : Wave.Field ι) : Prop :=
  ∀ x, ‖x‖ < R → ∀ i, ContDiffAt ℝ ∞ (U i) x ∧ AtMost m e x (U i)

def compactMap (R : ℝ) (f : κ → Base ι → ℝ) (U : Wave.Field ι) : Wave.Field κ :=
  fun i x => scalarCut R (f i) ((0,x),atPoint U x)

theorem Profile.of_windows (hl : 0 < ℓ) (h : ∀ p, window m p ℓ M U) :
    Profile m ℓ M U := by
  refine ⟨fun i => contDiff_iff_contDiffAt.mpr fun p => ?_,h⟩
  obtain ⟨V,hv,_,ha⟩ := h p
  let F (x : Space) := ℓ⁻¹ • (x-p)
  have hs : ContDiff ℝ ∞ F := by unfold F; fun_prop
  apply ((hv.smooth i).comp hs).contDiffAt.congr_of_eventuallyEq
  have hh : ∀ᶠ y in 𝓝 p, ‖F y‖ < 2 :=
    (hs.continuous.norm.tendsto p).eventually (gt_mem_nhds (by simp [F]))
  filter_upwards [hh] with x hx
  have he := (ha _ hx i).symm
  rw [show p+ℓ • F x=x by simp [F,smul_inv_smul₀ hl.ne']] at he
  exact he

theorem zero_window (he : 0 ≤ M)
    (hu : ∀ x, ‖x‖ < 2 → ∀ i, U i (p+ℓ • x) = 0) : window m p ℓ M U := by
  refine ⟨0,⟨fun _ => contDiff_const,fun _ _ _ => rfl⟩,?_,fun x hx i => (hu x hx i).symm⟩
  obtain ⟨K,hK,h⟩ := budget_cost ι m
  simpa using (h _ le_rfl _ (budget_zero _)).trans (show K*0 ≤ M by simpa)

omit [Fintype κ] in
lemma cut_applicable {p : Event} (h : applicable f p) (R : ℝ) :
    applicable (fun j => scalarCut R (f j)) p :=
  ⟨h.1.mono fun _ hw j => scalarCut_reg (hw j),
    h.2.mono fun z hz j => by simp [scalarCut,hz]⟩

omit [Fintype ι] in
lemma classicalBall.local (h : classicalBall m (2*R) e U) (hl : ℓ ≤ R/8)
    (hp : ‖p‖ ≤ 3/2*R) : localJet m p ℓ e U := by
  intro x hx
  exact h x (by linarith [norm_sub_norm_le x p,norm_nonneg p])


theorem preparation (hr : 0 < R) (hm : 7 ≤ m)
    (h : ∀ p ∈ boxSet 0 (3/2*R), applicable f p) :
    ∃ b > (0:ℝ), ∃ C > (0:ℝ), ∀ ℓ, 0 < ℓ → ℓ ≤ b → ∀ e > (0:ℝ), e ≤ b →
      ∀ U, classicalBall m (2*R) e U → Profile m ℓ (C*e) (compactMap R f U) := by
  obtain ⟨d,hd,A,hA,go⟩ := uniform_cost (compact_box 0 (3/2*R))
    (f:=fun j => scalarCut R (f j)) (fun p hp => cut_applicable (h p hp) R) hm
  obtain ⟨K,hK,hk⟩ := classical_cost ι m
  let b := min (min 1 (R/8)) (min d (d/K))
  have hb : 0 < b := lt_min (lt_min one_pos (by positivity)) (lt_min hd (div_pos hd hK))
  refine ⟨b,hb,A*K,mul_pos hA hK,fun ℓ hℓ hl e he he' U hu =>
    Profile.of_windows hℓ (fun p => ?_)⟩
  have hl' : ℓ ≤ R/8 := hl.trans ((min_le_left ..).trans (min_le_right ..))
  rcases le_or_gt ‖p‖ (3/2*R) with hp|hp
  · have hw := hk p ℓ hℓ (hl.trans ((min_le_left ..).trans (min_le_left ..))) e he.le _
      (hu.local hl' hp)
    rw [mul_assoc]
    refine mapped_window (q:=(0,p)) (go (0,p) (box_mem.mpr ⟨⟨le_rfl,le_rfl⟩,hp⟩)) hw ?_
      hℓ (hl.trans ((min_le_right ..).trans (min_le_left ..))) hA.le (fun _ _ _ => rfl)
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (he'.trans ((min_le_right ..).trans (min_le_right ..)))
  apply zero_window (by positivity)
  intro x hx i
  apply scalarCut_out hr
  change 5/4*R < ‖p+ℓ • x‖
  have hh : ‖ℓ • x‖ < 2*ℓ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hℓ,mul_comm]
    exact mul_lt_mul_of_pos_right hx hℓ
  linarith [norm_sub_norm_le p (p+ℓ • x),norm_sub_rev p (p+ℓ • x),
    show ‖p+ℓ • x-p‖ = ‖ℓ • x‖ by rw [add_sub_cancel_left]]

end LocalWave
end Vacuum.Repair

