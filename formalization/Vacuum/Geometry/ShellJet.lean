module

public import Vacuum.Geometry.ShellBounds
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact profile and derivatives of the shell current v·F(s). -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Shell.Cutoff

variable (C : Cutoff)

def k (s : ℝ) : Weights := conformal s 1 (C.increment s)

def dk (s : ℝ) : Weights := ![2*s+C.derivative s,4*s,2*s,0]

def F (s : ℝ) (i : Slot) : ℝ := H s * C.k s i

def dF (s : ℝ) (i : Slot) : ℝ := dH s * C.k s i + H s * C.dk s i

def baseJet (s : ℝ) (i : Slot) : WeightJet :=
  (conformalJet s 1 (C.increment s) (2*C.increment s-s*C.derivative s)
    (C.derivative s) i).rescale (H s) (-H s-s*dH s) (dH s)

variable {s : ℝ}

theorem k_deriv (hs : s ≠ 0) (i : Slot) :
    HasDerivAt (fun x => C.k x i) (C.dk s i) s := by
  have ht := (hasDerivAt_id' s).fun_pow 2
  have h₁ := hasDerivAt_const s ((1:ℝ)^2)
  fin_cases i
  · simpa [k,conformal,dk] using ht.fun_add (C.increment_deriv hs)
  · convert (ht.const_mul 2).fun_add h₁ using 1
    · rfl
    simp [dk]
    ring
  · simpa [k,conformal,dk] using ht.fun_add (h₁.const_mul 2)
  · exact h₁

theorem F_deriv (hs : s ≠ 0) (i : Slot) :
    HasDerivAt (fun x => C.F x i) (C.dF s i) s :=
  (H_deriv hs).fun_mul (C.k_deriv hs i)

theorem jet_value (s : ℝ) (i : Slot) : (C.baseJet s i).value = C.F s i := by
  fin_cases i <;> rfl

theorem jet_L (s : ℝ) (i : Slot) : (C.baseJet s i).L = C.F s i - s*C.dF s i := by
  fin_cases i <;> simp [baseJet,WeightJet.rescale,conformalJet,F,dF,k,dk,conformal] <;> ring

theorem jet_N (s : ℝ) (i : Slot) : (C.baseJet s i).N = C.dF s i := by
  fin_cases i <;> simp [baseJet,WeightJet.rescale,conformalJet,dF,k,dk,conformal] <;> ring

theorem jet_e₁ (s : ℝ) (i : Slot) : (C.baseJet s i).e₁ = 0 := by
  fin_cases i <;> simp [baseJet,WeightJet.rescale,conformalJet]

theorem jet_e₂ (s : ℝ) (i : Slot) : (C.baseJet s i).e₂ = 0 := by
  fin_cases i <;> simp [baseJet,WeightJet.rescale,conformalJet]

theorem k_nonneg (s : ℝ) (i : Slot) : 0 ≤ C.k s i := by
  have h := C.inc_ge s
  fin_cases i <;> simp [k,conformal] <;> positivity

theorem k₀_le (h : Band s) : C.k s 0 ≤ 2 * power s := by
  change s^2+C.increment s ≤ _
  linarith [h.sq_lower,C.inc_weight s]

theorem k₀_singular (h : Band s) : C.k s 0 * singular s ≤ 2 := by
  have he : C.k s 0 ≤ 2 * |s| := by linarith [C.k₀_le h,h.pow_upper]
  nlinarith [h.weak,h.strong]

theorem k_bounds (h : Band s) {i : Slot} (hi : i ≠ 0) :
    1 ≤ C.k s i ∧ C.k s i ≤ 3 := by
  fin_cases i <;> simp_all [k,conformal] <;> constructor <;>
    nlinarith [h.sq_upper,sq_nonneg s]

theorem k_top (h : Band s) (i : Slot) : C.k s i ≤ 3 := by
  by_cases hi : i = 0
  · subst i
    linarith [C.k₀_le h,h.pow_upper,h.unit]
  · exact (C.k_bounds h hi).2

theorem F_lower (h : Band s) (i : Slot) : 31/32 * C.k s i ≤ C.F s i :=
  mul_le_mul_of_nonneg_right h.H_range.1 (C.k_nonneg s i)

theorem F_upper (h : Band s) (i : Slot) : C.F s i ≤ 2 * C.k s i :=
  mul_le_mul_of_nonneg_right (by linarith [h.H_range.2]) (C.k_nonneg s i)

theorem F_nonneg (h : Band s) (i : Slot) : 0 ≤ C.F s i :=
  (mul_nonneg (by norm_num) (C.k_nonneg s i)).trans (C.F_lower h i)

theorem dk_bound (h : Band s) (i : Slot) : |s*C.dk s i| ≤ 3*C.k s i := by
  have ht := abs_le.mp (C.transition h)
  have hn := C.inc_ge s
  rw [abs_le]
  fin_cases i <;> simp [k,dk,conformal] <;>
    constructor <;> nlinarith [ht.1,ht.2,sq_nonneg s]

/-- A displacement of size O(ε|s|) in any frame direction incurs an
O(ε) cost relative to the original quadratic weight, even for i=0. -/
theorem dF_bound (h : Band s) (i : Slot) : |s| * |C.dF s i| ≤ 4*C.k s i := by
  have hh : |s*dH s| ≤ 1/64 := by
    rw [abs_mul,dH,abs_div,abs_neg,abs_of_nonneg (by linarith [h.strong] : 0 ≤ singular s)]
    norm_num
    linarith [h.weak]
  rw [← abs_mul,dF,mul_add,← mul_assoc,
    show s*(H s*C.dk s i) = H s*(s*C.dk s i) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (H s),abs_of_nonneg (C.k_nonneg _ _),
    abs_of_nonneg (by linarith [h.H_range.1] : 0 ≤ H s)]
  have h₁ := mul_le_mul_of_nonneg_right hh (C.k_nonneg s i)
  have h₂ := mul_le_mul h.H_range.2 (C.dk_bound h i) (abs_nonneg _) (by norm_num)
  linarith [C.k_nonneg s i]

end Vacuum.Geometry.Spin.Shell.Cutoff
