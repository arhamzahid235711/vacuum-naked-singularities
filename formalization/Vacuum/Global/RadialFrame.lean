module

public import Vacuum.Global.GapDerivative

/-!
# Smooth frame by parallel transport along straight radii

A chosen frame at the center extends to a local orthonormal frame.
The ordinary flow only has to be run for a fixed short time. The
starting velocities depend linearly on the prescribed displacements.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Restart
open Geometry

variable {M : Lorentz} {p U : Vec} {F : Matrix4}

theorem timelike_frame (hp : p ∈ M.domain) (hu : M.g p U U < 0) :
    ∃ E : Matrix4, Frame M p E ∧ ∃ c : ℝ, 0 < c ∧ E (axis 0) = c • U := by
  obtain ⟨A,k,hk,ht,hA⟩ := (lorentz_signature M hp).adapt hu
  let s := Real.sqrt k
  have hs : 0 < s := Real.sqrt_pos.2 hk
  have he : axis 0 = timeAxis := by
    funext i
    fin_cases i <;> simp [timeAxis]
  refine ⟨s⁻¹ • A.toContinuousLinearMap,?_,s⁻¹,inv_pos.mpr hs,?_⟩
  · intro u v
    change M.g p (s⁻¹ • A u) (s⁻¹ • A v) = _
    rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,hA,minkowski_eq_mink]
    have hr : s^2 = k := Real.sq_sqrt hk.le
    rw [← hr]
    field_simp
  · change s⁻¹ • A (axis 0) = _
    rw [he,ht]

abbrev FrameState := (Vec × Vec) × Matrix4

def frameField (M : Lorentz) (z : FrameState) : FrameState :=
  ((z.1.2,0),-((M.Γ z.1.1 z.1.2).comp z.2))

theorem frameField_c1 {z : FrameState} (h : ContDiffAt ℝ 1 M.Γ z.1.1) :
    ContDiffAt ℝ 1 (frameField M) z := by
  have hv : ContDiffAt ℝ 1 (fun y : FrameState => y.1.2) z := contDiffAt_fst.snd
  have hg : ContDiffAt ℝ 1 (fun y : FrameState => M.Γ y.1.1) z :=
    h.comp (f := fun y : FrameState => y.1.1) z contDiffAt_fst.fst
  exact (hv.prodMk contDiffAt_const).prodMk (((hg.clm_apply hv).clm_comp contDiffAt_snd).neg)

theorem radial_metric {α : ℝ → FrameState} {t : ℝ}
    (hx : (α t).1.1 ∈ M.domain) (hd : HasDerivAt α (frameField M (α t)) t) (a b : Vec) :
    HasDerivAt (fun s => M.g (α s).1.1 ((α s).2 a) ((α s).2 b)) 0 t := by
  let x := (α t).1.1
  let v := (α t).1.2
  let E := (α t).2
  have h₁ : HasDerivAt (fun s => (α s).1) (v,(0:Vec)) t :=
    (ContinuousLinearMap.fst ℝ (Vec × Vec) Matrix4).hasFDerivAt.comp_hasDerivAt _ hd
  have h₂ : HasDerivAt (fun s => (α s).1.1) v t :=
    (ContinuousLinearMap.fst ℝ Vec Vec).hasFDerivAt.comp_hasDerivAt _ h₁
  have h₃ : HasDerivAt (fun s => (α s).2) (-((M.Γ x v).comp E)) t :=
    (ContinuousLinearMap.snd ℝ (Vec × Vec) Matrix4).hasFDerivAt.comp_hasDerivAt _ hd
  have h₄ (u : Vec) : HasDerivAt (fun s => (α s).2 u) (-(M.Γ x v (E u))) t := by
    simpa using h₃.clm_apply (hasDerivAt_const t u)
  have h₅ : HasDerivAt (fun s => M.g (α s).1.1) (D v M.g x) t :=
    (M.g_diff hx).hasFDerivAt.comp_hasDerivAt _ h₂
  have hg := (h₅.clm_apply (h₄ a)).clm_apply (h₄ b)
  simp only [add_apply,map_neg,neg_apply] at hg
  dsimp only [x,E] at hg
  convert hg using 1
  simp only [M.compatibility hx]
  abel

variable {s : ℝ} {α : ℝ → FrameState}

theorem radial_end (hs : 0 ≤ s) (hp : Frame M (α 0).1.1 (α 0).2)
    (hh : ∀ t ∈ Icc 0 s, (α t).1.1 ∈ M.domain ∧ HasDerivAt α (frameField M (α t)) t) :
    (α s).1.1 = line (α 0).1.1 (α 0).1.2 s ∧ Frame M (α s).1.1 (α s).2 := by
  constructor
  · have he := ode_match (F := fun z : Vec × Vec => (z.2,(0:Vec)))
      (α := fun t => (α t).1) (β := fun t => (line (α 0).1.1 (α 0).1.2 t,(α 0).1.2))
      isPreconnected_Icc (left_mem_Icc.mpr hs) (by rw [line_zero])
      (fun _ _ => contDiffAt_snd.prodMk contDiffAt_const)
      (fun t ht => ((ContinuousLinearMap.fst ℝ (Vec × Vec) Matrix4).hasFDerivAt.comp_hasDerivAt t
        (hh t ht).2).hasDerivWithinAt)
      (fun t _ => ((line_deriv _ _ t).prodMk (hasDerivAt_const t _)).hasDerivWithinAt)
    exact congrArg Prod.fst (he (right_mem_Icc.mpr hs))
  · intro a b
    exact (constant_of_derivative_zero isPreconnected_Icc
      (fun t ht => (radial_metric (hh t ht).1 (hh t ht).2 a b).hasDerivWithinAt)
      (right_mem_Icc.mpr hs) (left_mem_Icc.mpr hs)).trans (hp _ _)

end Vacuum.Global.Restart
