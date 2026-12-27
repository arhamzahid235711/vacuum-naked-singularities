module
public import Vacuum.Checks.AngleSpectra
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A nonlinear returning cut on the entire input ball -/

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Vacuum.Fixed.AngularAudit
open Meridian Zonal

variable {k : ℕ} {d a : ℝ} {v c : Coeff}

theorem taylor₂ {f : ℝ → ℝ} (h : Estimate k f a) (hk : 4 ≤ k) :
    Estimate k (fun t => exp (f t)-(1+f t))
      ((a*(productBound k 1*a))*exp (productBound k 1*a)) := by
  have ha := h.nonneg
  have hb := productBound_nonneg k zero_le_one
  let b := productBound k 1*a
  have hb' : 0 ≤ b := mul_nonneg hb ha
  have he (n : ℕ) : Estimate k (fun t => f t^(n+2) / (n+2).factorial)
      (a*b*(b^n/n.factorial)) := by
    apply (h.taylor hk (n+1)).mono
    change a * (b^(n+1)/(n+1).factorial) ≤ _
    rw [pow_succ,← mul_div_assoc,← mul_div_assoc]
    have hh : 0 < (n.factorial : ℝ) := by positivity
    rw [show a*(b^n*b) = a*b*b^n from by ring]
    exact div_le_div_of_nonneg_left (by positivity) hh
      (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))
  rw [Real.exp_eq_exp_ℝ]
  refine Estimate.of_sum (by omega) he
    ((NormedSpace.expSeries_div_hasSum_exp b).mul_left (a*b)) ?_
  intro t _
  simpa [Finset.sum_range_succ] using
    (hasSum_nat_add_iff' 2).mpr (NormedSpace.expSeries_div_hasSum_exp (f t))

def returnFn (q : ℝ) := exp (-2*q) * (2+4*q) - 2
def G (k : ℕ) (d : ℝ) (x : Inputs) := returnFn ∘ W k d x 0

def factor (k : ℕ) (d : ℝ) :=
  16 * productBound (k+1) 1 * d * exp (productBound (k+1) 1*(2*d))

theorem factor_small (k : ℕ) : Tendsto (factor k) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (factor k) := by unfold factor; fun_prop
  simpa [factor] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem W_bound (hk : 8 ≤ k) (v c : Coeff) (hc : ‖c‖ ≤ d) :
    Estimate (k+3) (W k d (inputs v c) 0) d := by
  rw [W_high]
  exact ⟨series_cont (by omega) _,series_invariant _ _,P d c,series_represents (by omega) _,
    (P_bound _ _).trans hc⟩

theorem G_bound (hk : 8 ≤ k) (v c : Coeff) (hc : ‖c‖ ≤ d) :
    Estimate (k+1) (G k d (inputs v c)) (d*factor k d) := by
  have h := ((W_bound hk v c hc).lower_order (by omega : k+1 ≤ k+3)).scale (-2)
  rw [abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  have he := ((taylor₂ h (by omega)).scale 2).add
    (((h.exp_sub_one (by omega)).mul h (by omega)).scale (-2))
  rw [abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  apply (he.mono (b := d*factor k d) (le_of_eq (by unfold factor; ring))).congr
  intro t _
  dsimp only [G,Function.comp,returnFn]
  ring

def array (k : ℕ) (f : ℝ → ℝ) : Coeff := by
  classical
  exact if h : ∃ y : Coeff, Represents k y f then Classical.choose h else 0

theorem array_spec {f : ℝ → ℝ} (h : Estimate k f a) :
    Represents k (array k f) f ∧ ‖array k f‖ ≤ a := by
  obtain ⟨x,hx,ha⟩ := h.coeff
  have he : ∃ y : Coeff, Represents k y f := ⟨x,hx⟩
  rw [array,dite_eq_left he,(Classical.choose_spec he).unique hx]
  exact ⟨hx,ha⟩

end Vacuum.Fixed.AngularAudit
