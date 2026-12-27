module

public import Vacuum.Geometry.FrontShift
import Mathlib.Tactic.FinCases

/-! Compare pure angular jets at a seam of two scaled annuli. The
hypothesis is equality of the scalar fields on the common cut, with
the appropriate physical scaling. Time and affine jets on either
side are not part of the comparison. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open MeasureTheory Filter Set Calc Shell Complex
open scoped Topology

variable {F G : Scalar} {z : Point} {u v p q : ℝ} {n : ℕ} {I : List Slot}

theorem word_cut_congr (hI : I ∈ cutWords n)
    (hf : ContDiffAt ℝ n F (place u v z)) (hg : ContDiffAt ℝ n G (place p q z))
    (he : F ∘ place u v =ᶠ[𝓝 z] G ∘ place p q) :
    iter I F (place u v z) = iter I G (place p q z) := by
  induction I generalizing z with
  | nil => exact he.self_of_nhds
  | cons i I ih =>
    obtain ⟨hi,h₀,h₁⟩ := cutWords_mem hI
    have hl : I.length < n := hi
    simp only [List.mem_cons,not_or] at h₀ h₁
    have hh : I ∈ cutWords n := Finset.mem_filter.mpr
      ⟨(mem_bundle ..).mpr hl.le,h₀.2,h₁.2⟩
    have eq : iter I F ∘ place u v =ᶠ[𝓝 z] iter I G ∘ place p q := by
      filter_upwards [(place_deriv _ _ z).continuousAt.eventually
        (hf.eventually (Inputs.finite _)),(place_deriv _ _ z).continuousAt.eventually
        (hg.eventually (Inputs.finite _)),eventually_eventually_nhds.mpr he] with y hy hy' hy''
      exact ih hh hy hy' hy''
    obtain ⟨ha,hb⟩ := d_angled (iter_diff I hf hl)
    obtain ⟨hc,hd⟩ := d_angled (iter_diff I hg hl)
    have hs : i = 2 ∨ i = 3 := by
      have := h₀.1
      have := h₁.1
      fin_cases i <;> simp_all
    rcases hs with rfl|rfl
    · exact ha.symm.trans ((D_congr eq _).trans hc)
    · exact hb.symm.trans ((D_congr eq _).trans hd)

def ScaledCut (F G : Scalar) (c : ℂ) (v q : ℝ) : Prop :=
  ∀ z ∈ disk, ∀ᶠ y in 𝓝 z, F (place 0 v y) = c * G (place 0 q y)

theorem ScaledCut.square {c : ℂ} (h : ScaledCut F G c v q)
    (hf : ∀ z ∈ disk, ContDiffAt ℝ n F (place 0 v z))
    (hg : ∀ z ∈ disk, ContDiffAt ℝ n G (place 0 q z)) :
    slice 0 v (cutSq n F) = normSq c * slice 0 q (cutSq n G) := by
  unfold slice
  rw [← integral_const_mul]
  apply setIntegral_congr_fun disk_measurable
  intro z hz
  simp only [cutSq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  have ht := word_cut_congr (G:=fun x => c * G x) (p:=0) (q:=q) hI (hf z hz)
    (contDiffAt_const.mul (hg z hz)) (h z hz)
  have hu : iter I (fun x => c * G x) (place 0 q z) = c * iter I G (place 0 q z) :=
    iter_linear (c • ContinuousLinearMap.id ℝ ℂ) (hg z hz) (cutWords_mem hI).1
  rw [ht,hu,normSq_mul]

end Vacuum.Geometry.Spin.Spherical.Round
