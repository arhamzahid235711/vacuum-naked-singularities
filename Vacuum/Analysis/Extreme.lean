module

public import Vacuum.Analysis.Damping
public import Vacuum.Analysis.SignedCoefficient
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FieldSimp

/-!
# Extreme Weyl component along the outgoing field

Use increasing time t = log v. The functions in this file are pulled
back along one characteristic. The signed transverse coordinate is
s = u/v. On either open half the weight on the unscaled curvature is
|s|^(1-σ) v², the absolute value of the signed weight in the paper.
-/

@[expose] public section
noncomputable section
open Filter Set Real

namespace Vacuum.Extreme
open Damping

structure Fields where
  AL : ℂ
  BL : ℂ
  Am : ℂ
  Bm : ℂ
  Cm : ℂ
  W₁ : ℂ
  W₂ : ℂ
  mW₁ : ℂ

/-- The first vacuum Bianchi equation before collecting coefficients.
The coefficient of the connection along the second spinor is subtracted. -/
def Fields.rhs (f : Fields) (W : ℂ) : ℂ :=
  f.mW₁ + (4*f.AL*W + 4*f.BL*f.W₁) -
    (2*f.Am*f.W₁ + 3*f.Bm*f.W₂ + f.Cm*W)

def Fields.coeff (f : Fields) (v r σ : ℝ) : ℂ :=
  ↑(2 + (1 - σ) * (r - 1)) + v • (4*f.AL - f.Cm)

/-- Separating the factors with their scale-invariant normalizations
avoids an estimate that deteriorates as the repair radius tends to zero. -/
def Fields.source (f : Fields) (v : ℝ) : ℂ :=
  v^3 • f.mW₁ + (v • (4*f.BL - 2*f.Am)) * (v^2 • f.W₁) -
    3 * (v • f.Bm) * (v^2 • f.W₂)

def weight (σ s : ℝ) := exp (log s * (1 - σ))

def weighted (σ : ℝ) (v s : ℝ → ℝ) (W : ℝ → ℂ) (t : ℝ) :=
  weight σ (s t) • (v t ^ 2 • W t)

theorem weight_eq {s : ℝ} (σ : ℝ) (hs : s ≠ 0) :
    weight σ s = |s| ^ (1 - σ) := by
  rw [rpow_def_of_pos (abs_pos.mpr hs), log_abs]
  rfl

variable {v u s : ℝ → ℝ} {W : ℝ → ℂ} {t a r σ : ℝ} {f : Fields}

theorem transverse (hv : HasDerivAt v (v t) t) (hu : HasDerivAt u (v t * a) t)
    (hp : 0 < v t) (hs : u t / v t ≠ 0) :
    HasDerivAt (fun x => u x / v x)
      ((a / (u t / v t) - 1) * (u t / v t)) t := by
  have hw := hu.div hv hp.ne'
  rw [sub_mul, div_mul_cancel₀ _ hs, one_mul]
  convert hw using 1
  field_simp

theorem transport (hv : HasDerivAt v (v t) t) (hs : HasDerivAt s ((r-1) * s t) t)
    (hne : s t ≠ 0) (hW : HasDerivAt W (v t • f.rhs (W t)) t) :
    HasDerivAt (weighted σ v s W)
      (f.coeff (v t) r σ * weighted σ v s W t +
        weight σ (s t) • f.source (v t)) t := by
  have hs' := hs.log hne
  rw [mul_div_cancel_right₀ _ hne] at hs'
  have hw := (hs'.mul_const (1-σ)).exp
  have h := hw.fun_smul ((hv.pow 2).fun_smul hW)
  convert h using 1
  · rfl
  simp [weighted, weight, Fields.coeff, Fields.source, Fields.rhs, Complex.real_smul]
  ring

theorem real_coeff (v r σ : ℝ) (f : Fields) :
    (f.coeff v r σ).re =
    2 + (1-σ) * (r-1) + 2 * (2*v*f.AL.re) - (2*v*f.Cm.re)/2 := by
  simp [Fields.coeff, Complex.mul_re]
  ring

/-- The two weakest factors have order −1/6 each. We allow the same
loss for the regular coefficient in the second term. The screen derivative
uses one additional conormal derivative in the shell estimates. -/
structure Rough (f : Fields) (C v w : ℝ) : Prop where
  screen : ‖v^3 • f.mW₁‖ ≤ C * w ^ (-(1/3):ℝ)
  spin : ‖v • (4*f.BL - 2*f.Am)‖ ≤ C * w ^ (-(1/6):ℝ)
  first : ‖v^2 • f.W₁‖ ≤ C * w ^ (-(1/6):ℝ)
  second : ‖v^2 • f.W₂‖ ≤ C * w ^ (-(1/6):ℝ)
  shear : ‖v • f.Bm‖ ≤ C * w ^ (-(1/6):ℝ)

theorem Rough.force {C x y : ℝ} (h : Rough f C x |y|) (hy : y ≠ 0) :
    ‖weight σ y • f.source x‖ ≤ (C + 4*C^2) * |y| ^ (2/3 - σ) := by
  have hp := abs_pos.mpr hy
  let d := |y| ^ (-(1/6):ℝ)
  have hdd : d * d = |y| ^ (-(1/3):ℝ) := by
    unfold d
    rw [← rpow_add hp]
    norm_num
  have bound : ‖f.source x‖ ≤ (C + 4*C^2) * |y| ^ (-(1/3):ℝ) := by
    unfold Fields.source
    apply (norm_sub_le ..).trans
    apply (add_le_add (norm_add_le ..) le_rfl).trans
    rw [norm_mul, norm_mul, norm_mul]
    have s := mul_le_mul h.spin h.first (norm_nonneg _) ((norm_nonneg _).trans h.spin)
    have b := mul_le_mul h.shear h.second (norm_nonneg _) ((norm_nonneg _).trans h.shear)
    rw [mul_assoc ‖(3:ℂ)‖, show ‖(3:ℂ)‖ = (3:ℝ) by norm_num]
    apply (add_le_add (add_le_add h.screen s)
      (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 3))).trans_eq
    rw [← hdd]
    unfold d
    ring
  rw [norm_smul, Real.norm_eq_abs, weight_eq _ hy, abs_of_pos (rpow_pos_of_pos hp _)]
  apply (mul_le_mul_of_nonneg_left bound (rpow_pos_of_pos hp _).le).trans_eq
  rw [← mul_assoc, mul_comm _ (C + 4*C^2), mul_assoc, ← rpow_add hp]
  congr 2
  ring

/-- Data on one punctured characteristic. In the late application r is
a/s, and v = exp t. No bound on the extreme component is postulated. -/
structure Arc (v s : ℝ → ℝ) (W : ℝ → ℂ) (F : ℝ → Fields) (r : ℝ → ℝ)
    (a b C : ℝ) : Prop where
  transverse : ∀ t ∈ Icc a b, s t ≠ 0 ∧ |s t| ≤ 1
  time : ∀ t ∈ Icc a b, HasDerivAt v (v t) t
  speed : ∀ t ∈ Icc a b, HasDerivAt s ((r t - 1) * s t) t
  bianchi : ∀ t ∈ Icc a b, HasDerivAt W (v t • (F t).rhs (W t)) t
  rough : ∀ t ∈ Ico a b, Rough (F t) C (v t) |s t|

variable {b C k : ℝ} {F : ℝ → Fields} {R : ℝ → ℝ}

theorem Arc.control (h : Arc v s W F R a b C) (hC : 0 ≤ C) (hσ : σ ≤ 2/3)
    (hc : ∀ t ∈ Ico a b, ((F t).coeff (v t) (R t) σ).re ≤ k) :
    Transport (weighted σ v s W) a b k (C + 4*C^2) := by
  have d := fun t (ht : t ∈ Icc a b) =>
    transport (σ := σ) (h.time t ht) (h.speed t ht)
      (h.transverse t ht).1 (h.bianchi t ht)
  constructor
  · exact fun t ht => (d t ht).continuousAt.continuousWithinAt
  intro t ht
  obtain ⟨hn, hw⟩ := h.transverse t (Ico_subset_Icc_self ht)
  refine ⟨_, _, d t (Ico_subset_Icc_self ht), hc t ht, ?_⟩
  exact ((h.rough t ht).force hn).trans (mul_le_of_le_one_right (by positivity)
    (rpow_le_one (abs_nonneg _) hw (sub_nonneg.mpr hσ)))

def Transfer (ε r v : ℝ) (f : Fields) :=
  ∃ A q D κ, Boundary ε A q D κ ∧
    |r - 2*κ| ≤ ε^2 / 120 ∧
    |2*v*f.AL.re + 2*κ| ≤ ε^2 / 120 ∧
    |2*v*f.Cm.re - (2 - D)| ≤ ε^2 / 120

/-- A scale-independent bound on the entire characteristic, with a
constant that is allowed to grow as the fixed twist goes to zero. -/
theorem extreme {ε L K d B : ℝ}
    (he : 0 < ε) (hε : ε^2 ≤ 1/4) (hC : 0 ≤ C) (hk : 0 ≤ k)
    (hd : 0 < d) (hL : 0 < L) (hK : 0 < K) (hat : a ≤ t) (htb : t ≤ b)
    (hstart : log (L*d) ≤ a) (hend : t ≤ log (K*d) ∨ t = a)
    (early : Arc v s W F R a t C) (late : Arc v s W F R t b C)
    (hLK : L ≤ K)
    (hB : ‖weighted (ε^2/64) v s W a‖ ≤ B)
    (h₁ : ∀ j ∈ Ico a t, ((F j).coeff (v j) (R j) (ε^2/64)).re ≤ k)
    (h₂ : ∀ j ∈ Ico t b, Transfer ε (R j) (v j) (F j)) :
    ‖v b ^ 2 • W b‖ ≤
      max (gronwallBound B k (C + 4*C^2) (log (K/L))) ((C + 4*C^2)/(ε^2/8)) *
        |s b| ^ (-1 + ε^2/64) := by
  have hσ : ε^2/64 ≤ 2/3 := by linarith
  have ht : t - a ≤ log (K/L) := by
    rcases hend with h | rfl
    · exact launch_duration hd hK hL hstart h
    rw [sub_self]
    exact log_nonneg ((one_le_div hL).mpr hLK)
  have hl := late.control hC hσ (k := -(ε^2/8)) (by
    intro j hj
    obtain ⟨A,q,D,κ,h,hR,hH,hT⟩ := h₂ j hj
    rw [real_coeff]
    exact (h.transfer hR hH hT).2.2)
  have hw := launch_and_decay hat htb ht (by positivity) hk (by positivity)
    hB (early.control hC hσ h₁) hl
  have hp := (late.transverse b (right_mem_Icc.mpr htb)).1
  rw [weighted, norm_smul, Real.norm_eq_abs, weight_eq _ hp,
    abs_of_pos (rpow_pos_of_pos (abs_pos.mpr hp) _), mul_comm] at hw
  rw [show (-1:ℝ) + ε^2/64 = -(1 - ε^2/64) by ring,
    Real.rpow_neg (abs_nonneg _), ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos (abs_pos.mpr hp) _)]
  exact hw

end Vacuum.Extreme
