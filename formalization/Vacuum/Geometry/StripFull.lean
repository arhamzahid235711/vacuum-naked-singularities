module

public import Vacuum.Geometry.FrontDyadic
public import Vacuum.Geometry.FullBox
import Mathlib.Tactic.FinCases

/-! Endpoints of a signed ratio strip are recovered from its
interior. Pass an almost-everywhere inequality between continuous
quantities to the angular seams and shifted null front. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.RatioBand

open Shell Set Filter MeasureTheory
open scoped Topology

variable {x : Vec} {a b : ℝ}

theorem interior_map (h : x ∈ interior (Icc (start a) (stop b))) :
    Wedge.ratio.map x ∈ interior (strip a b) := by
  let y := Wedge.ratio.map x
  let m (z : Vec) : Vec := ![z 0/z 1,z 1,z 2,z 3]
  have hp : 0 < x 1 := zero_lt_one.trans_le
    (show (1:ℝ) ≤ x 1 from (interior_subset h).1 1)
  have hy : y 1 ≠ 0 := hp.ne'
  have hm : ContinuousAt m y := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact (continuous_apply 0).continuousAt.div (continuous_apply 1).continuousAt hy
    · exact (continuous_apply 1).continuousAt
    · exact (continuous_apply 2).continuousAt
    · exact (continuous_apply 3).continuousAt
  have he : m y = x := by
    funext i
    fin_cases i
    · change Wedge.ratio.map x 0 / Wedge.ratio.map x 1 = x 0
      rw [Wedge.map_one,Wedge.map_zero,width,mul_div_cancel_right₀ _ hp.ne']
    · rfl
    · rfl
    · rfl
  apply mem_interior_iff_mem_nhds.mpr
  have hh : Icc (start a) (stop b) ∈ 𝓝 (m y) := he.symm ▸ mem_interior_iff_mem_nhds.mp h
  filter_upwards [hm hh] with z hz
  exact strip_iff.mpr ⟨⟨hz.1 1,hz.2 1⟩,⟨hz.1 0,hz.2 0⟩,⟨hz.1 2,hz.2 2⟩,hz.1 3,hz.2 3⟩

theorem full_interior (h : a < b) : strip a b ⊆ closure (interior (strip a b)) := by
  have hi : ∀ i, start a i < stop b i := by
    intro i
    fin_cases i <;> norm_num [start,stop,h]
  have ht : Icc (start a) (stop b) ⊆ Wedge.ratio.map ⁻¹' closure (interior (strip a b)) := by
    rw [← closure_box hi]
    exact closure_minimal (fun _ hx => subset_closure (interior_map hx))
      (isClosed_closure.preimage Wedge.ratio.map_cont)
  exact image_subset_iff.mpr ht

theorem pointwise_le {f g : Vec → ℝ} (h : a < b) (hf : ContinuousOn f (strip a b))
    (hg : ContinuousOn g (strip a b)) (he : ∀ᵐ x ∂volume.restrict (strip a b), f x ≤ g x)
    (hx : x ∈ strip a b) : f x ≤ g x := by
  have ht : (fun x => max (f x) (g x)) =ᵐ[volume.restrict (strip a b)] g :=
    he.mono fun _ h' => max_eq_right h'
  exact (le_max_left _ _).trans_eq
    (Measure.eqOn_of_ae_eq ht (hf.sup hg) hg (full_interior h) hx)

end Vacuum.Geometry.Spin.Spherical.Calc.RatioBand
