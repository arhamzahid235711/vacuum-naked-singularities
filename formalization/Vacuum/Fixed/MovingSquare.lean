module

public import Vacuum.Fixed.MovingJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Control of the low classical jets by the squared coordinate
-/

@[expose] public section
noncomputable section
open Set Real
open scoped ContDiff
namespace Vacuum.Fixed.Zonal.Change

def coordinate (k : ℕ) : Fields k := along k (fun t => t^2)

variable {k m n : ℕ} {c : Axis k → Coeff} {u : Fields k} {f : ℝ → ℝ}

theorem uniform_series (hm : 2*m+3 ≤ k) (hc : ∀ a, ‖c a‖ ≤ a.d) :
    Uniform (fun a => series k m (c a)) := by
  have hp := chartBound_nonneg m
  have he (a) (t) (ht : t ∈ heights) : |series k m (c a) t| ≤ chartBound m * a.d :=
    (series_bound hm _ _ ht).trans (mul_le_mul_of_nonneg_left (hc a) hp)
  refine ⟨fun _ => series_cont hm _,⟨chartBound m,hp,?_⟩,chartBound m,hp,?_⟩
  · intro a t ht
    exact (he _ _ ht).trans ((mul_le_mul_of_nonneg_left a.small hp).trans_eq (mul_one _))
  intro a t ht
  have hz : series k m (c (origin k)) t = 0 :=
    abs_nonpos_iff.mp ((he _ _ ht).trans_eq (mul_zero _))
  rw [diffBase,hz,sub_zero]
  exact he _ _ ht

theorem series_jets (hm : 2*(m+n)+3 ≤ k) (hc : ∀ a, ‖c a‖ ≤ a.d) :
    Jets (fun a => series k m (c a)) n := by
  induction n generalizing m with
  | zero => exact uniform_series hm hc
  | succ n ih =>
    refine ⟨uniform_series (by omega) hc,fun a => series k (m+1) (c a),?_,ih (by omega)⟩
    exact fun _ _ ht => series_deriv (by omega) _ _ ht

theorem coordinate_jets (hn : 2*n+3 ≤ k) : Jets (coordinate k) n := by
  choose c hc hd using fun a : Axis k => a.square.coeff
  have he : Jets (diffBase (coordinate k)) n := by
    apply (series_jets (m := 0) (n := n) (by omega) hd).congr
    exact fun a => ((hc a).recover (by omega) a.square.cont a.square.invariant).symm
  have h₀ := Jets.fixed_profile k n (f := fun t => t^2) (by fun_prop)
  apply (he.add h₀).congr
  exact fun a t _ => sub_add_cancel _ _

theorem Test.chain (hf : Test f) (hu : Derivative (coordinate k) u) :
    Derivative (along k f) (fun a t => along k (D f) a t * u a t) := by
  intro a t ht
  have hd := (a.regular t ht).hasDerivAt
  have he := (hu a t ht).unique (hd.fun_pow 2)
  convert (smooth_d hf.smooth _).comp t hd using 1
  · rfl
  dsimp only [along]
  rw [he,← hf.identity (a.F t)]
  push_cast
  ring

theorem Test.jets_of_coordinate (hf : Test f) (hu : Jets (coordinate k) n) :
    Jets (along k f) n := by
  induction n generalizing f with
  | zero => exact hf.along_uniform k
  | succ n ih =>
    obtain ⟨p,hp,hp'⟩ := hu.next
    exact ⟨hf.along_uniform k,_,hf.chain hp,(ih hf.derivative hu.down).mul hp'⟩

end Vacuum.Fixed.Zonal.Change
