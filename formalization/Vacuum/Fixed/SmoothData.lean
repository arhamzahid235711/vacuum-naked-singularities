module

public import Vacuum.Fixed.HodgeInverse
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth fixed profiles as data at every finite order

An invariant smooth azimuthal field gives a mean-free target at
every order. The construction uses repeated powers of 1−Δ in the
ordinary height coordinate. Its application to a fixed smooth
cutoff is independent of the support width of that cutoff.
-/

@[expose] public section
noncomputable section
open Set
open scoped ENNReal ContDiff
namespace Vacuum.Fixed.Zonal
open Meridian

theorem l2_record {f : ℝ → ℝ} (hf : ContinuousOn f heights) :
    ∃ v : Coeff, Represents 0 v f := by
  have hi : Function.Injective (fun n : ℕ => 2*n) := fun _ _ he => by dsimp only at he; omega
  have hs : Memℓp (fun n => moment f (2*n)) 2 := by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs]
    exact (parseval hf).summable.comp_injective hi
  refine ⟨⟨_,hs⟩,represents_iff.mpr ?_⟩
  intro i
  rw [pow_zero,one_mul]
  rfl

def radialLaplace (f : ℝ → ℝ) := deriv (fun t => R t*deriv f t)

variable {f : ℝ → ℝ}

theorem smooth_deriv (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (show ContDiff ℝ ((∞:ℕ∞ω)+1) f by simpa).deriv'

theorem smooth_d (h : ContDiff ℝ ∞ f) (t : ℝ) : HasDerivAt f (deriv f t) t :=
  (h.differentiable (by simp) t).hasDerivAt

theorem smooth_laplace (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (radialLaplace f) ∧ Laplace f (deriv f) (radialLaplace f) := by
  have hf := smooth_deriv h
  have hc : ContDiff ℝ ∞ (fun t => R t * deriv f t) := by unfold R; fun_prop
  have hh := smooth_deriv hc
  exact ⟨hh,h.continuous.continuousOn,hf.continuous.continuousOn,hh.continuous.continuousOn,
    fun t _ => smooth_d h t,fun t _ => smooth_d hc t⟩

theorem smooth_even_order (m : ℕ) (h : ContDiff ℝ ∞ f) :
    ∃ v : Coeff, Represents (2*m) v f := by
  induction m generalizing f with
  | zero => simpa only [Nat.mul_zero] using l2_record h.continuous.continuousOn
  | succ m ih =>
    obtain ⟨hl,hd⟩ := smooth_laplace h
    obtain ⟨v,hv⟩ := ih (f := fun t => f t - radialLaplace f t) (h.sub hl)
    refine ⟨v,represents_iff.mpr ?_⟩
    intro i
    rw [hv.coordinate,moment_sub hd.val hd.lap,hd.moment_eq,level_even,
      Nat.mul_succ,pow_add,freq_sq]
    ring

theorem smooth_record (m : ℕ) (h : ContDiff ℝ ∞ f) : ∃ v : Coeff, Represents m v f := by
  obtain ⟨v,hv⟩ := smooth_even_order m h
  refine ⟨unweight m v,represents_iff.mpr ?_⟩
  intro i
  rw [unweight_apply,hv.coordinate,two_mul,pow_add,mul_assoc,inv_mul_cancel_left₀
    (pow_pos (freq_pos i) m).ne']

def smoothTwist (b : ℝ → ℝ) : Twist :=
  ⟨b,deriv b,deriv (deriv b),deriv (deriv (deriv b))⟩

theorem smooth_regular (h : ContDiff ℝ ∞ f) : (smoothTwist f).Regular := by
  have h₁ := smooth_deriv h
  have h₂ := smooth_deriv h₁
  have h₃ := smooth_deriv h₂
  exact ⟨h.continuous.continuousOn,h₁.continuous.continuousOn,h₂.continuous.continuousOn,
    h₃.continuous.continuousOn,fun t _ => smooth_d h t,fun t _ => smooth_d h₁ t,
    fun t _ => smooth_d h₂ t⟩

theorem smooth_target (k : ℕ) (h : ContDiff ℝ ∞ f) (ho : Reflects (-1) f) :
    ∃ v : Coeff, Target k v (smoothTwist f) := by
  have ha : ContDiff ℝ ∞ (smoothTwist f).A := by
    have h₁ := smooth_deriv h
    unfold Twist.A
    dsimp [smoothTwist,R]
    fun_prop
  obtain ⟨v,hv⟩ := smooth_record (k+2) ha
  have he : addMeanZero (dropMean v) = v := by
    apply lp.ext
    funext i
    cases i with
    | zero => rw [addMeanZero_zero,hv.coordinate,Nat.mul_zero,(smooth_regular h).mean,mul_zero]
    | succ i => rfl
  exact ⟨dropMean v,smooth_regular h,ho,by rw [he]; exact hv⟩

end Vacuum.Fixed.Zonal
