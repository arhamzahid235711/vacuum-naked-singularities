module

public import Vacuum.Clock.Domain

/-!
# Inverse clock jets at and across both ends of the interval

The derivative of the time change is triangular. Inversion only
divides by the true radial derivative, and the chosen global branch
agrees locally with the inverse given by the inverse function theorem.
-/
@[expose] public section
noncomputable section
open Set Filter Topology

namespace Vacuum.Clock

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {h : ℝ × X → ℝ} {z : ℝ × X}

abbrev Row (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := (ℝ × X) →L[ℝ] ℝ

def forward (L : Row X) := L.prod (ContinuousLinearMap.snd ℝ ℝ X)

def backward (L : Row X) :=
  let π := (ContinuousLinearMap.inr ℝ ℝ X).comp (ContinuousLinearMap.snd ℝ ℝ X)
  ((L (1,0))⁻¹ • (ContinuousLinearMap.fst ℝ ℝ X - L.comp π)).prod
    (ContinuousLinearMap.snd ℝ ℝ X)

theorem forward_apply (L : Row X) (z : ℝ × X) : forward L z = (L z,z.2) := rfl

theorem backward_apply (L : Row X) (z : ℝ × X) :
    backward L z = ((L (1,0))⁻¹ * (z.1 - L (0,z.2)),z.2) := rfl

theorem split (L : Row X) (r : ℝ) (x : X) :
    L (r,x) = r * L (1,0) + L (0,x) := by
  have he : (r,x) = r • ((1:ℝ),(0:X)) + (0,x) := by simp
  rw [he,map_add,map_smul,smul_eq_mul]

def shearMap (L : Row X) (hp : 0 < L (1,0)) : (ℝ × X) ≃L[ℝ] (ℝ × X) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (forward L) (backward L) (by
    apply ContinuousLinearMap.ext
    rintro ⟨r,x⟩
    change forward L (backward L (r,x)) = (r,x)
    rw [backward_apply,forward_apply,split]
    simp only [Prod.mk.injEq,and_true]
    field_simp
    ring)
    (by
      apply ContinuousLinearMap.ext
      rintro ⟨r,x⟩
      change backward L (forward L (r,x)) = (r,x)
      simp only [forward_apply,backward_apply,split L r,add_sub_cancel_right]
      rw [← mul_assoc,mul_comm (L _ )⁻¹,mul_assoc,inv_mul_cancel₀ hp.ne',mul_one])

theorem backward_smooth {L : Row X} (hp : 0 < L (1,0)) :
    ContDiffAt ℝ 2 backward L := by
  let π := (ContinuousLinearMap.inr ℝ ℝ X).comp (ContinuousLinearMap.snd ℝ ℝ X)
  have he : backward (X := X) = fun W : Row X =>
      (ContinuousLinearMap.inl ℝ ℝ X).comp
        ((W (1,0))⁻¹ • (ContinuousLinearMap.fst ℝ ℝ X - W.comp π)) + π := by
    funext W
    apply ContinuousLinearMap.ext
    intro v
    change ((W (1,0))⁻¹ * (v.1 - W (0,v.2)),v.2) =
      (_, (0:X)) + ((0:ℝ),v.2)
    simp
    left
    rfl
  rw [he]
  fun_prop (disch := exact hp.ne')


theorem change_smooth (hz : z ∈ good h) : ContDiffAt ℝ 2 (change h) z :=
  hz.1.prodMk contDiffAt_snd

theorem change_derivative (hz : z ∈ good h) :
    HasFDerivAt (change h) (shearMap (fderiv ℝ h z) hz.2 : (ℝ × X) →L[ℝ] (ℝ × X)) z :=
  (hz.1.differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_snd ..)

variable [CompleteSpace X]

theorem undo_local (hz : z ∈ branch h) :
    ContDiffAt ℝ 2 (undo h) (change h z) ∧
    HasFDerivAt (undo h) (backward (fderiv ℝ h z)) (change h z) ∧
    (∀ᶠ w in 𝓝 (change h z), undo h w ∈ branch h ∧ change h (undo h w) = w) := by
  have hc := change_smooth (branch_good hz)
  have hd := change_derivative (branch_good hz)
  have hl : ∀ᶠ w in 𝓝 z, undo h (change h w) = w :=
    ((branch_open h).eventually_mem hz).mono fun _ hw => undo_change hw
  have hh := hc.hasStrictFDerivAt hd (by simp)
  have hi := hh.to_local_left_inverse hl
  have hb : ∀ᶠ w in 𝓝 (change h z), undo h w ∈ branch h :=
    hi.continuousAt ((branch_open h).mem_nhds (by rwa [undo_change hz]))
  have he : undo h =ᶠ[𝓝 (change h z)] hc.localInverse hd (by simp) := by
    have hloc := hh.to_localInverse.continuousAt.tendsto
    rw [hh.localInverse_apply_image] at hloc
    have hp := hloc.eventually hl
    filter_upwards [hp,hh.eventually_right_inverse] with w hw hew
    rwa [hew] at hw
  refine ⟨(hc.to_localInverse hd (by simp)).congr_of_eventuallyEq he,
    hi.hasFDerivAt,?_⟩
  filter_upwards [hb,he,hh.eventually_right_inverse] with w hw hi he'
  exact ⟨hw,by rw [hi]; exact he'⟩


def second (L : Row X) (H : (ℝ × X) →L[ℝ] Row X) :=
  (fderiv ℝ backward L).comp (H.comp (backward L))

theorem undo_second (hz : z ∈ branch h) :
    fderiv ℝ (fderiv ℝ (undo h)) (change h z) =
      second (fderiv ℝ h z) (fderiv ℝ (fderiv ℝ h) z) := by
  obtain ⟨_,hd,he⟩ := undo_local hz
  have H := branch_good hz
  have hD := (H.1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hB := (backward_smooth H.2).differentiableAt (by simp)
  have heq : fderiv ℝ (undo h) =ᶠ[𝓝 (change h z)]
      backward ∘ fderiv ℝ h ∘ undo h := by
    filter_upwards [he] with w hw
    have hh := (undo_local hw.1).2.1.fderiv
    rw [hw.2] at hh
    exact hh
  rw [heq.fderiv_eq]
  have hD' : DifferentiableAt ℝ (fderiv ℝ h) (undo h (change h z)) := by
    rwa [undo_change hz]
  have hB' : DifferentiableAt ℝ backward ((fderiv ℝ h ∘ undo h) (change h z)) := by
    rwa [Function.comp_apply,undo_change hz]
  rw [fderiv_comp _ hB' (hD'.comp _ hd.differentiableAt),
    fderiv_comp _ hD' hd.differentiableAt,Function.comp_apply,undo_change hz,hd.fderiv]
  rfl

end Vacuum.Clock
