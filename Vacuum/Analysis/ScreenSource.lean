module

public import Vacuum.Analysis.SourceJets

/-!
# The screen derivative of the first non-extreme component

All velocities are real. The complex screen direction is formed only
after taking the two real derivatives. In particular the topology on
the derivative space and the product rule are the real ones.
-/

@[expose] public section
noncomputable section
open Filter Topology Real

namespace Vacuum.Extreme
open Commutator Geometry Geometry.Spin Axial

variable {M : Lorentz} {E : Tetrad} {p : Chart → Vec} {z u : Chart} {i : Fin 4}
    {X A B : Chart → Chart} {W₀ : Chart → ℂ} {f : Chart → Fields} {H : ℝ} {n : ℕ}

def ScreenDir (p : Chart → Vec) (E : Tetrad) (z u : Chart) (i : Fin 4) :=
  u.1 = 0 ∧ fderiv ℝ p z u = vScale z • E i (p z)

theorem ScreenDir.scaled_deriv (h : ScreenDir p E z u i)
    (hf : FrameAt M E (p z)) (h₃ : ContDiffAt ℝ 3 M.g (p z))
    (hp : DifferentiableAt ℝ p z)
    (hw : ∀ᶠ y in 𝓝 z, (f y).W₁ = W M E (p y) 1) :
    D u (scaled (fun y => (f y).W₁)) z =
      vScale z ^ 3 • dW M E (p z) (E i (p z)) 1 := by
  have hW := (hf.W_diff h₃ 1).hasFDerivAt.comp z hp.hasFDerivAt
  have hW' := hW.congr_of_eventuallyEq (f₁ := fun y => (f y).W₁) hw
  have hv := ((ContinuousLinearMap.fst ℝ ℝ Cylinder).hasFDerivAt (x := z)).exp.pow 2
  have hs := (hv.smul hW').fderiv
  change fderiv ℝ (scaled (fun y => (f y).W₁)) z = _ at hs
  rw [D,hs]
  simp [h.1,h.2, dW,D,vScale,smul_smul,mul_assoc,pow_succ _ 2]

/-- Realization on one germ. No global choice of screen frame is required. -/
def Realization (W₀ : Chart → ℂ) (f : Chart → Fields) (X A B : Chart → Chart) (z : Chart) :=
  ∃ (M : Lorentz) (E : Tetrad) (p : Chart → Vec),
    M.IsVacuum ∧ ContDiffAt ℝ 3 M.g (p z) ∧ FrameAt M E (p z) ∧
    DifferentiableAt ℝ p z ∧ fderiv ℝ p z (X z) = vScale z • E 1 (p z) ∧
    ScreenDir p E z (A z) 2 ∧ ScreenDir p E z (B z) 3 ∧
    W₀ =ᶠ[𝓝 z] (fun y => W M E (p y) 0) ∧ f =ᶠ[𝓝 z] (fun y => measured M E (p y))

theorem Realization.bianchi (h : Realization W₀ f X A B z) : MeasuredAt W₀ f X z := by
  obtain ⟨M,E,p,hv,h₃,he,hp,hX,-,-,hw,hf⟩ := h
  exact ⟨M,E,p,hv,h₃,he,hp,hX,hw,hf.self_of_nhds⟩

def firstField (f : Chart → Fields) := scaled (fun y => (f y).W₁)

theorem Realization.screen (h : Realization W₀ f X A B z) :
    vScale z ^ 3 • (f z).mW₁ =
      D (A z) (firstField f) z + Complex.I * D (B z) (firstField f) z := by
  obtain ⟨M,E,p,-,h₃,he,hp,-,ha,hb,-,hf⟩ := h
  have hw : ∀ᶠ y in 𝓝 z, (f y).W₁ = W M E (p y) 1 :=
    hf.mono fun y hy => congrArg Fields.W₁ hy
  rw [firstField,ha.scaled_deriv he h₃ hp hw,hb.scaled_deriv he h₃ hp hw,hf.self_of_nhds]
  simp only [measured,mW,Complex.real_smul]
  ring

theorem screen_bound_one {J : ℝ}
    (hf : JetBound (n+1) (firstField f) z H) (ha : JetBound n A z J) :
    JetBound n (fun y => D (A y) (firstField f) y) z (2^n * (H*J)) := by
  have hd : ContDiffAt ℝ n (fderiv ℝ (firstField f)) z :=
    hf.regular.fderiv_right (by simp)
  refine ⟨hd.clm_apply ha.regular,fun i hi => ?_⟩
  refine (point_application (hd.of_le (by exact_mod_cast hi : (i : WithTop ℕ∞) ≤ ↑n))
    (ha.smooth hi) (M := H*J) ?_).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi)
        (mul_nonneg hf.nonneg ha.nonneg))
  intro k hk
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul (hf.size _ (by omega)) (ha.size _ (by omega)) (norm_nonneg _) hf.nonneg

def factorSize (n : ℕ) (H : ℝ) := H + 2^(n+1) * H^2

structure ScreenBounds (n : ℕ) (f : Chart → Fields) (A B : Chart → Chart)
    (z : Chart) (H : ℝ) : Prop where
  left : JetBound n A z H
  right : JetBound n B z H
  spin : JetBound n (fun y => vScale y • (4*(f y).BL - 2*(f y).Am)) z (H * power (-(1/6)) z)
  first : JetBound (n+1) (firstField f) z (H * power (-(1/6)) z)
  second : JetBound n (fun y => vScale y ^ 2 • (f y).W₂) z (H * power (-(1/6)) z)
  shear : JetBound n (fun y => vScale y • (f y).Bm) z (H * power (-(1/6)) z)

theorem ScreenBounds.factors (h : ScreenBounds n f A B z H) (hz : z.2.1 ≤ 0)
    (hg : ∀ᶠ y in 𝓝 z, Realization W₀ f X A B y) :
    FactorBounds n f z (factorSize n H) := by
  have hl := screen_bound_one h.first h.left
  have hr := (screen_bound_one h.first h.right).scale Complex.I
  rw [Complex.norm_I,one_mul] at hr
  have hsum := hl.sum hr
  have hH := h.left.nonneg
  have hP : 0 < power (-(1/6)) z := exp_pos _
  have hJ : H ≤ factorSize n H := le_add_of_nonneg_right (by positivity)
  have hk := mul_le_mul_of_nonneg_right hJ hP.le
  refine ⟨?_,h.spin.mono hk,?_,h.second.mono hk,h.shear.mono hk⟩
  · have he : (fun y => vScale y ^ 3 • (f y).mW₁) =ᶠ[𝓝 z]
        ((fun y => D (A y) (firstField f) y) +
         Complex.I • (fun y => D (B y) (firstField f) y)) :=
      hg.mono fun _ hy => hy.screen
    refine ⟨hsum.regular.congr_of_eventuallyEq he, fun i hi => ?_⟩
    rw [(he.iteratedFDeriv ℝ i).self_of_nhds]
    apply (hsum.size i hi).trans
    have hq : power (-(1/6)) z ≤ power (-(1/3)) z :=
      exp_le_exp.mpr (by linarith)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (hH.trans hJ))
    unfold factorSize
    rw [pow_succ]
    linarith only [mul_nonneg hH hP.le]
  exact ⟨h.first.smooth (Nat.le_succ n),
    fun i hi => (h.first.size _ (hi.trans (Nat.le_succ n))).trans hk⟩

end Vacuum.Extreme
