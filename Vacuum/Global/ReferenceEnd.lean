module

public import Vacuum.Global.OpticalStrip

/-!
# The bounded lengths of the late optical cuts in MS-R1

Only the late regular tail is used. The fixed affine parameter of the
marking is the radial parameter in each cut chart. The optical clock
may have angular dependence. A maximum of that clock suffices on each
compact cut; no common maximizing direction is assumed.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global.Ambient
open Geometry
variable {Y J Dir : Type*} [TopologicalSpace Y] {N : Ambient Y J}

namespace OpticalStrip

/-- A regular piece of the marked cone read in the optical chart. The
angular vectors are arbitrary directions yielding the pointwise screen.
The radial parameter is affine in the physical metric. -/
structure CutChart (R : N.OpticalStrip) (clock : ℝ → Dir → ℝ) (s : ℝ) (ξ : Dir) where
  X : Pars → R4
  label : Label → Dir
  center : label 0 = ξ
  base : X (s,0) = R.x
  regular : ContDiffAt ℝ 2 X (s,0)
  affine : ∀ᶠ p in 𝓝 (s,(0 : Label)), (N.data R.i).cov X radial (D radial X) p = 0
  generator : D radial X (s,0) = R.screen.L
  first : ∃ a : Label, D (angular a) X (s,0) = R.screen.e₁
  second : ∃ a : Label, D (angular a) X (s,0) = R.screen.e₂
  read : ∀ᶠ p in 𝓝 (s,(0 : Label)), R.v (X p) = clock p.1 (label p.2)

namespace CutChart
variable {R : N.OpticalStrip} {clock : ℝ → Dir → ℝ} {s : ℝ} {ξ : Dir}
  (h : R.CutChart clock s ξ)
include h

theorem diff : DifferentiableAt ℝ (R.v ∘ h.X) (s,(0 : Label)) := by
  have hv : DifferentiableAt ℝ R.v (h.X (s,0)) := by
    rw [h.base]
    exact R.initial.regular.differentiableAt (by norm_num)
  exact hv.comp _ (h.regular.differentiableAt (by norm_num))

theorem read_diff (b : Pars) :
    D b (R.v ∘ h.X) (s,(0 : Label)) =
      fderiv ℝ R.v R.x (D b h.X (s,0)) := by
  have hv : DifferentiableAt ℝ R.v (h.X (s,0)) := by
    rw [h.base]
    exact R.initial.regular.differentiableAt (by norm_num)
  rw [D_comp b hv (h.regular.differentiableAt (by norm_num)),h.base]
  rfl

/-- dv(L) is the actual clock rate along the marked generator. -/
theorem rate_deriv : HasDerivAt (fun t => clock t ξ) R.k s := by
  have hd : HasDerivAt ((R.v ∘ h.X) ∘ ray 0)
      (D radial (R.v ∘ h.X) (s,0)) s :=
    h.diff.hasFDerivAt.comp_hasDerivAt (f := ray 0) s (ray_deriv _ _)
  rw [h.read_diff,h.generator] at hd
  apply hd.congr_of_eventuallyEq
  have he : Tendsto (ray 0) (𝓝 s) (𝓝 (s,(0 : Label))) := (ray_deriv 0 s).continuousAt
  filter_upwards [he.eventually h.read] with u hu
  simpa [ray,h.center] using hu.symm

theorem stationary (hm : ∀ η, clock s η ≤ clock s ξ) (a : Label) :
    fderiv ℝ R.v R.x (D (angular a) h.X (s,0)) = 0 := by
  have he : Tendsto (slice s) (𝓝 0) (𝓝 (s,(0 : Label))) := (slice_diff s 0).continuousAt
  have hmax : IsLocalMax ((R.v ∘ h.X) ∘ slice s) (0 : Label) := by
    filter_upwards [he.eventually h.read] with y hy
    change R.v (h.X (s,y)) ≤ R.v (h.X (s,0))
    rw [show R.v (h.X (s,y)) = clock s (h.label y) from hy,h.read.self_of_nhds,h.center]
    exact hm _
  have hd : D a ((R.v ∘ h.X) ∘ slice s) 0 = 0 := by
    rw [D,hmax.fderiv_eq_zero]
    rfl
  rw [D_comp (f := slice s) a h.diff (slice_diff s 0),D_slice] at hd
  rw [← h.read_diff]
  exact hd

theorem exact_length [T2Space Y] (hm : ∀ η, clock s η ≤ clock s ξ) :
    R.normalLength = ENNReal.ofReal (R.k * R.d) := by
  obtain ⟨a,ha⟩ := h.first
  obtain ⟨b,hb⟩ := h.second
  exact R.length_at_stationary (ha ▸ h.stationary hm a) (hb ▸ h.stationary hm b)

end CutChart
end OpticalStrip

/-- The geometric inputs for late cuts. The two upper bounds concern
the physical clock derivative and the coordinate width separately. -/
structure OpticalTail (N : Ambient Y J) (Dir : Type*) [TopologicalSpace Dir] where
  first : ℝ
  positive : 0 < first
  clock : ℝ → Dir → ℝ
  cont : ∀ s ≥ first, Continuous (clock s)
  strip : ∀ s : ℝ, first ≤ s → Dir → N.OpticalStrip
  cut : ∀ s hs ξ, (strip s hs ξ).CutChart clock s ξ
  rate_bound : ∃ C, ∀ s ≥ first, ∀ ξ, deriv (fun t => clock t ξ) s ≤ C
  width_bound : ∃ B, ∀ s hs ξ, (strip s hs ξ).d ≤ B

namespace OpticalTail
variable [TopologicalSpace Dir] (R : N.OpticalTail Dir)

/-- No assertion on early lengths is required. -/
def Represents (L : EndLength Dir) : Prop :=
  ∀ s hs ξ, L s ξ = (R.strip s hs ξ).normalLength

theorem bounded [T2Space Y] :
    ∃ D : ℝ, ∀ s hs ξ, (∀ η, R.clock s η ≤ R.clock s ξ) →
      (R.strip s hs ξ).normalLength ≤ ENNReal.ofReal D := by
  obtain ⟨C,hC⟩ := R.rate_bound
  obtain ⟨B,hB⟩ := R.width_bound
  refine ⟨C * B,fun s hs ξ hm => ?_⟩
  rw [(R.cut s hs ξ).exact_length hm]
  have hk := hC s hs ξ
  rw [(R.cut s hs ξ).rate_deriv.deriv] at hk
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul hk (hB s hs ξ) (R.strip s hs ξ).depth.le ((R.strip s hs ξ).k_pos.le.trans hk))

theorem incomplete [T2Space Y] [CompactSpace Dir] [Nonempty Dir]
    {L : EndLength Dir} (h : R.Represents L) : IncompleteEnd L := by
  obtain ⟨D,hD⟩ := R.bounded
  exact incompleteEnd_of_clock_maximum (C := D) R.clock R.cont
    (fun s hs ξ hm => (h s hs ξ).trans_le (hD s hs ξ hm))

theorem not_complete [T2Space Y] [CompactSpace Dir] [Nonempty Dir]
    {L : EndLength Dir} (h : R.Represents L) : ¬ CompleteEnd L :=
  (incompleteEnd_iff_not_completeEnd _).mp (R.incomplete h)

end OpticalTail
end Vacuum.Global.Ambient
