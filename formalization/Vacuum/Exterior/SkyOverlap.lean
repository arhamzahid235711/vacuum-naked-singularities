module

public import Vacuum.Exterior.TraceInput

/-!
Every marked sky frame and the two physical disks
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Latitude
open Axial Fixed Meridian Rotation
open Vacuum.Instability

namespace Frame
variable {o p ξ : Sky} {x : Label}

theorem reflection (o : Sky) (v : Vec) : o.reflect (o.reflect v) = v := by
  rw [o.reflect_apply,o.reflect_apply,map_sub,map_smul,smul_eq_mul]
  by_cases hw : o.w = 0
  · simp [hw]
  have hn := Global.Sky.w_ne hw
  rw [show 2 / minkowski o.w o.w * (minkowski o.w v -
        2 / minkowski o.w o.w * minkowski o.w v * minkowski o.w o.w) =
        -(2 / minkowski o.w o.w * minkowski o.w v) by field_simp;ring,neg_smul]
  abel

def D (o ξ : Sky) := 1 + o.reflect ξ.val 3
def domain (o : Sky) : Set Sky := {ξ | 0 < D o ξ}

theorem D_chart (o : Sky) (x : Label) : D o (skyChart o x) = 8/FlatCone.den x := by
  change 1 + o.reflect (o.reflect (FlatCone.sky x)) 3 = _
  have hn := FlatCone.den_pos x
  rw [reflection]
  change 1 + (4 - (x 0)^2 - (x 1)^2) / FlatCone.den x = _
  field_simp
  unfold FlatCone.den
  ring

theorem mem (o : Sky) (x : Label) : skyChart o x ∈ domain o := by
  change 0 < D _ _
  rw [D_chart]
  exact div_pos (by norm_num) (FlatCone.den_pos x)

theorem regular (o : Sky) (n : WithTop ℕ∞) : ContDiff ℝ n o.sky := by
  refine o.reflect.contDiff.comp ?_
  rw [contDiff_pi]
  have hd : ContDiff ℝ n FlatCone.den := by unfold FlatCone.den;fun_prop
  intro i
  fin_cases i <;> simp [FlatCone.sky] <;> fun_prop (disch := exact fun y => (FlatCone.den_pos y).ne')

theorem coords (o ξ : Sky) :
    (o.reflect ξ.val 1)^2+(o.reflect ξ.val 2)^2 = 1-(o.reflect ξ.val 3)^2 := by
  have hh := (o.reflect_metric ξ.val ξ.val).trans ξ.property.2
  rw [minkowski_eq_mink,mink,o.reflect_time,ξ.property.1] at hh
  linarith

theorem length (h : ξ ∈ domain o) :
    r2 (unchart o ξ) = 4*(1-o.reflect ξ.val 3)/D o ξ := by
  have hp : 0 < D o ξ := h
  change (2*o.reflect ξ.val 1 / D o ξ)^2 + (2*o.reflect ξ.val 2 / D o ξ)^2 = _
  field_simp
  unfold D
  linear_combination 4 * coords o ξ

theorem sky_unchart (h : ξ ∈ domain o) : skyChart o (unchart o ξ) = ξ := by
  have hp : 0 < D o ξ := h
  have he : w (unchart o ξ) = D o ξ / 2 := by
    unfold w
    rw [length h]
    have ht : 4 + 4*(1-o.reflect ξ.val 3) / D o ξ = 8 / D o ξ := by
      field_simp
      unfold D
      ring
    rw [ht]
    field_simp
    ring
  have hf : FlatCone.sky (unchart o ξ) = o.reflect ξ.val := by
    rw [flat_formula,lat,he]
    have hi : o.reflect ξ.val 0 = 1 := (o.reflect_time _).trans ξ.property.1
    ext j
    fin_cases j
    · exact hi.symm
    · change D o ξ / 2 * (2*o.reflect ξ.val 1 / D o ξ) = o.reflect ξ.val 1
      field_simp
    · change D o ξ / 2 * (2*o.reflect ξ.val 2 / D o ξ) = o.reflect ξ.val 2
      field_simp
    · change 1 * (2 * (D o ξ / 2) - 1) = o.reflect ξ.val 3
      unfold D
      ring
  apply Subtype.ext
  change o.reflect (FlatCone.sky _) = _
  rw [hf,reflection]

theorem unchart_sky (o : Sky) (x : Label) : unchart o (skyChart o x) = x := by
  have hn := FlatCone.den_pos x
  have hd := D_chart o x
  change ![2*o.reflect (o.reflect (FlatCone.sky x)) 1/D o (skyChart o x),
    2*o.reflect (o.reflect (FlatCone.sky x)) 2/D o (skyChart o x)] = x
  rw [reflection,hd]
  ext j
  fin_cases j <;> simp [FlatCone.sky] <;> field_simp <;> ring


/-- Each marked direction has a preimage on one of the two *measured*
disks. No open enlargement of either disk is used in this assertion. -/
theorem cover (ξ : Sky) :
    ∃ j, ξ ∈ domain (pole j) ∧ unchart (pole j) ξ ∈ disk := by
  have hc : ∃ j, 0 ≤ (pole j).reflect ξ.val 3 := by
    rcases le_total 0 (ξ.val 3) with h|h
    · exact ⟨true,by simpa [pole,north_id]⟩
    · exact ⟨false,by simpa [pole,south_id]⟩
  obtain ⟨j,hj⟩ := hc
  have hp : 0 < D (pole j) ξ := by unfold D;linarith
  refine ⟨j,hp,?_⟩
  have hr : r2 (unchart (pole j) ξ) ≤ 4 := by
    rw [length hp,(div_le_iff₀ hp)]
    unfold D
    linarith
  rw [disk,Metric.mem_closedBall,dist_zero_right]
  nlinarith [sup_r2 (unchart (pole j) ξ)]

theorem near (h : skyChart o x ∈ domain p) :
    ∀ᶠ y in 𝓝 x, skyChart o y ∈ domain p := by
  have hc : Continuous (fun y => D p (skyChart o y)) := by
    change Continuous (fun y => 1 + p.reflect (o.sky y) 3)
    have he := (regular o 0).continuous
    fun_prop
  exact hc.continuousAt.eventually (lt_mem_nhds (show 0 < D _ _ from h))

theorem change (h : skyChart o x ∈ domain p) :
    skyChart p (transition id o p x) = skyChart o x := sky_unchart h

theorem smooth (h : skyChart o x ∈ domain p) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (transition id o p) x := by
  have hc := regular o n
  have he : 1 + p.reflect (o.sky x) 3 ≠ 0 := ne_of_gt (show 0 < D p _ from h)
  rw [contDiffAt_pi]
  intro i
  fin_cases i <;> simp [transition,unchart,skyChart] <;>
    fun_prop (disch := exact he)

theorem back (h : skyChart o x ∈ domain p) :
    transition id p o ∘ transition id o p =ᶠ[𝓝 x] id := by
  filter_upwards [near h] with y hy
  change unchart o (skyChart p (transition id o p y)) = y
  rw [change hy,unchart_sky]

theorem there (h : skyChart o x ∈ domain p) :
    skyChart p (transition id o p x) ∈ domain o := by
  rw [change h]
  exact mem _ _

theorem cancel (h : skyChart o x ∈ domain p) (v : Label) :
    fderiv ℝ (transition id p o) (transition id o p x)
      (fderiv ℝ (transition id o p) x v) = v := by
  rw [← ContinuousLinearMap.comp_apply,
    ← fderiv_comp x ((smooth (there h) 1).differentiableAt one_ne_zero)
      ((smooth h 1).differentiableAt one_ne_zero),(back h).fderiv_eq,fderiv_id]
  rfl

theorem bijective (h : skyChart o x ∈ domain p) :
    Function.Bijective (fderiv ℝ (transition id o p) x) := by
  have hi := (show Function.LeftInverse
      (fderiv ℝ (transition id p o) (transition id o p x))
      (fderiv ℝ (transition id o p) x) from cancel h).injective
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

end Frame
end Latitude
end Vacuum.Exterior
