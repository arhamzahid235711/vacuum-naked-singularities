module

public import Vacuum.Analysis.VacuumRow
public import Vacuum.Analysis.JetBound

/-!
# Source and inverse weight in the extreme equation

We estimate the derivatives of each factor at its own scale. The
constants in the resulting inequalities are explicit in the jet order.
-/

@[expose] public section
noncomputable section

open Real

namespace Vacuum.Extreme
open Commutator Axial

variable {z : Chart} {σ H : ℝ} {n : ℕ} {W₀ : Chart → ℂ} {f : Chart → Fields}

def power (p : ℝ) (x : Chart) := exp (x.2.1 * p)

theorem weight_bound {p : ℝ} (hp : |p| ≤ 1) :
    JetBound n (fun y => (power p y : ℂ)) z (power p z) := by
  let T : Chart →L[ℝ] ℝ := p • (ContinuousLinearMap.fst ℝ ℝ Space).comp
    (ContinuousLinearMap.snd ℝ ℝ Cylinder)
  have he : ∀ y : Chart, T y = y.2.1 * p := fun y => mul_comm ..
  have hT : ‖T‖ ≤ 1 := by
    apply T.opNorm_le_bound zero_le_one
    intro y
    rw [he,norm_mul,Real.norm_eq_abs p,one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hp).trans
      ((norm_fst_le _).trans (norm_snd_le y))
  simpa only [he,power] using
    (exp_linear (x := z) (n := n) T hT).of_real

def scaled (W₀ : Chart → ℂ) (y : Chart) := vScale y ^ 2 • W₀ y

theorem remove_weight (hσ : |1-σ| ≤ 1)
    (h : JetBound n (unknown σ W₀) z H) :
    JetBound n (scaled W₀) z (2^n * H * power (-1+σ) z) := by
  have hw := h.mul (weight_bound (p := -1+σ)
    (by rwa [show -1+σ = -(1-σ) by ring,abs_neg]))
  have he : (fun y => unknown σ W₀ y * ↑(power (-1+σ) y)) = scaled W₀ := by
    funext y
    simp only [unknown,scaled,power,wScale,Complex.real_smul]
    rw [mul_right_comm, ← Complex.ofReal_mul, ← exp_add]
    rw [show y.2.1 * (1-σ) + y.2.1 * (-1+σ) = 0 by ring]
    simp
  rw [he,← mul_assoc] at hw
  exact hw

/-- The screen derivative uses one extra derivative of the first
non-extreme curvature component. -/
structure FactorBounds (n : ℕ) (f : Chart → Fields) (z : Chart) (H : ℝ) : Prop where
  screen : JetBound n (fun y => vScale y ^ 3 • (f y).mW₁) z (H * power (-(1/3)) z)
  spin : JetBound n (fun y => vScale y • (4*(f y).BL - 2*(f y).Am)) z (H * power (-(1/6)) z)
  first : JetBound n (fun y => vScale y ^ 2 • (f y).W₁) z (H * power (-(1/6)) z)
  second : JetBound n (fun y => vScale y ^ 2 • (f y).W₂) z (H * power (-(1/6)) z)
  shear : JetBound n (fun y => vScale y • (f y).Bm) z (H * power (-(1/6)) z)

def sourceSize (n : ℕ) (H : ℝ) := 2^n * (H + 4 * 2^n * H^2)

theorem FactorBounds.decay (h : FactorBounds n f z H) (hσ : |1-σ| ≤ 1) :
    JetBound n (lowerSource σ f) z (sourceSize n H * power (2/3-σ) z) := by
  have hp := (h.shear.mul h.second).scale (3:ℂ)
  have hq := (h.screen.sum (h.spin.mul h.first)).sub hp
  have hw := (weight_bound (n := n) (z := z) hσ).mul hq
  simp only [show ‖(3:ℂ)‖ = (3:ℝ) by norm_num] at hw
  have h₁ : power (-(1/3)) z = power (-(1/6)) z * power (-(1/6)) z := by
    rw [power,power, ← exp_add]
    congr 1
    ring
  have h₂ : power (2/3-σ) z = power (1-σ) z * power (-(1/3)) z := by
    rw [power,power,power, ← exp_add]
    congr 1
    ring
  unfold sourceSize
  rw [h₂,h₁]
  rw [h₁] at hw
  convert hw using 1
  · funext y
    simp only [lowerSource,Fields.source,power,wScale,Pi.sub_apply,Pi.add_apply,
      Pi.smul_apply,Complex.real_smul,smul_eq_mul]
    ring
  ring

theorem FactorBounds.uniform (h : FactorBounds n f z H)
    (hH : 0 ≤ H) (hσ : σ ∈ Set.Icc (0:ℝ) (2/3)) (hz : z.2.1 ≤ 0) :
    JetBound n (lowerSource σ f) z (sourceSize n H) := by
  apply (h.decay (σ := σ) (by rw [abs_le]; constructor <;> linarith [hσ.1,hσ.2])).mono
  apply mul_le_of_le_one_right (by unfold sourceSize; positivity)
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz (sub_nonneg.mpr hσ.2))

def regularSpin (f : Chart → Fields) (y : Chart) :=
  vScale y • (4*(f y).AL - (f y).Cm)

theorem coefficient_bound {R : Chart → ℝ} {X : Chart → Chart}
    (hc : JetBound n (regularSpin f) z H) (hx : JetBound n X z H)
    (hσ : |1-σ| ≤ 1)
    (h : ∀ᶠ y in nhds z, (X y).2.1 = R y - 1) :
    JetBound n (mainCoeff σ f R) z (2 + H + H) := by
  let proj := (ContinuousLinearMap.fst ℝ ℝ Space).comp
    (ContinuousLinearMap.snd ℝ ℝ Cylinder)
  have hp : ‖proj‖ ≤ 1 := proj.opNorm_le_bound zero_le_one (by
    intro y
    rw [one_mul]
    exact (norm_fst_le y.2).trans (norm_snd_le y))
  have hh := (hx.map proj hp).of_real.scale (↑(1-σ))
  rw [Complex.norm_real,Real.norm_eq_abs,one_mul] at hh
  have htwo : JetBound n (fun _ : Chart => (2:ℂ)) z 2 := by
    refine ⟨contDiffAt_const,fun i hi => ?_⟩
    rcases i.eq_zero_or_pos with rfl|hp'
    · norm_num
    simp [iteratedFDeriv_const_of_ne hp'.ne']
  have hb := (htwo.sum (hh.mono (mul_le_of_le_one_left hx.nonneg hσ))).sum hc
  generalize he : ((fun _ : Chart => (2:ℂ)) + _ + regularSpin f) = u at hb
  have hu : Filter.EventuallyEq (nhds z) (mainCoeff σ f R) u := by
    rw [← he]
    filter_upwards [h] with y hy
    simp only [mainCoeff,Fields.coeff,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      regularSpin,show proj (X y) = R y - 1 from hy,Complex.ofReal_add,
      Complex.ofReal_mul,Complex.ofReal_ofNat]
  refine ⟨hb.regular.congr_of_eventuallyEq hu,fun i hi => ?_⟩
  rw [(hu.iteratedFDeriv ℝ i).self_of_nhds]
  exact hb.size i hi

end Vacuum.Extreme
