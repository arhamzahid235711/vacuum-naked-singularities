module

public import Vacuum.Global.RadialFrame

/-!
# Adapted moving frame at the support

The centre value is prescribed exactly. At this point all the spatial
frame directions annihilate the supporting differential.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Restart
open Geometry

variable {M : Lorentz} {p U : Vec} {E : Matrix4}

theorem frame_exists (hp : p ∈ M.domain) (hr : ContDiffAt ℝ 3 M.g p) (hf : Frame M p E) :
    ∃ F : Vec → Matrix4, ContDiffAt ℝ 1 F p ∧ F p = E ∧ ∀ᶠ y in 𝓝 p, Frame M y (F y) := by
  let z : FrameState := ((p,0),E)
  have hv : ContDiffAt ℝ 1 (frameField M) z :=
    frameField_c1 ((M.Γ_c2 hp hr).of_le (by norm_num))
  obtain ⟨f,hf'⟩ := Paths.smooth_flow (k := 1) (by simpa using hv : ContDiffAt ℝ (↑(1:ℕ))
    (frameField M) z) one_ne_zero
  have hg : ContDiffAt ℝ 1 f (0,z) := by simpa using hf'.regular
  have ht : Tendsto f (𝓝 ((0:ℝ),z)) (𝓝 z) := by
    simpa only [hf'.initial.self_of_nhds] using hg.continuousAt.tendsto
  have hi : ∀ᶠ w in 𝓝 ((0:ℝ),z),
      (f w).1.1 ∈ M.domain ∧ HasDerivAt (fun t => f (t,w.2)) (frameField M (f w)) w.1 :=
    (ht.fst_nhds.fst_nhds.eventually (M.isOpen.eventually_mem hp)).and hf'.deriv
  have hh := (hg.eventually (by norm_num)).and (shrinking_segments hi)
  have hl : Tendsto (fun s : ℝ => (s,z)) (𝓝[>] 0) (𝓝 ((0:ℝ),z)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨s,hs,hb⟩ := (eventually_mem_nhdsWithin.and (hl.eventually hh.eventually_nhds)).exists
  change 0 < s at hs
  let start (y : Vec) : FrameState := ((p,s⁻¹ • (y-p)),E)
  have h₀ : start p = z := by simp [start,z]
  have h₁ : ContDiffAt ℝ 1 start p := by unfold start; fun_prop
  have h₂ : Tendsto start (𝓝 p) (𝓝 z) := h₀ ▸ h₁.continuousAt.tendsto
  have h₃ := (tendsto_const_nhds (x := s) |>.prodMk_nhds h₂).eventually hb
  let F (y : Vec) : Matrix4 := (f (s,start y)).2
  refine ⟨F,?_,?_,?_⟩
  · exact (h₃.self_of_nhds.1.comp (f := fun y => (s,start y)) p
      (contDiffAt_const.prodMk h₁)).snd
  · have h₄ := hb.self_of_nhds.2
    have hz : frameField M z = 0 := by simp [frameField,z]
    have he := ode_match (F := frameField M) (α := fun _ : ℝ => z)
      (β := fun t => f (t,z)) isPreconnected_Icc (left_mem_Icc.mpr hs.le)
      hf'.initial.self_of_nhds.symm (fun _ _ => hv)
      (fun t _ => by rw [hz]; exact (hasDerivAt_const t z).hasDerivWithinAt)
      (fun t ht => (h₄ t ht).2.hasDerivWithinAt)
    rw [show F p = (f (s,start p)).2 from rfl,h₀]
    exact congrArg Prod.snd (he (right_mem_Icc.mpr hs.le)).symm
  filter_upwards [h₂.eventually hf'.initial,h₃] with y hy hk
  let α (t : ℝ) := f (t,start y)
  have hα : α 0 = start y := hy
  have hq : Frame M (α 0).1.1 (α 0).2 := by rw [hα]; exact hf
  obtain ⟨he,hm⟩ := radial_end hs.le hq hk.2
  rw [hα] at he
  have hx : (α s).1.1 = y := by
    rw [he]
    simp [line,start,smul_smul,hs.ne']
  rw [hx] at hm
  exact hm

def column (F : Vec → Matrix4) (i : Fin 4) (x : Vec) : Vec := F x (axis i)

theorem column_c1 {F : Vec → Matrix4} (h : ContDiffAt ℝ 1 F p) (i : Fin 4) :
    ContDiffAt ℝ 1 (column F i) p := h.clm_apply contDiffAt_const

theorem adapted_frame (hp : p ∈ M.domain) (hr : ContDiffAt ℝ 3 M.g p)
    (hu : M.g p U U < 0) :
    ∃ F : Vec → Matrix4, ContDiffAt ℝ 1 F p ∧ (∀ᶠ y in 𝓝 p, Frame M y (F y)) ∧
      M.g p U (column F 0 p) < 0 ∧ ∀ i : Fin 4, i ≠ 0 → M.g p U (column F i p) = 0 := by
  obtain ⟨E,he,c,hc,h⟩ := timelike_frame hp hu
  obtain ⟨F,hF,hh,hg⟩ := frame_exists hp hr he
  refine ⟨F,hF,hg,?_,?_⟩
  · rw [column,hh,h,map_smul,smul_eq_mul]
    exact mul_neg_of_pos_of_neg hc hu
  intro i hi
  have hz := he (axis 0) (axis i)
  rw [h,map_smul,smul_apply,smul_eq_mul,minkowski_axis,
    axis_apply,ite_eq_right hi,mul_zero] at hz
  rw [column,hh]
  exact (mul_eq_zero.mp hz).resolve_left hc.ne'

end Vacuum.Global.Restart
