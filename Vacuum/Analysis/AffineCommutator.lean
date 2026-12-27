module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Tactic.Linarith

/-!
# Commuting the affine part of a transport operator

Freezing a first jet, rather than a value, leaves a residual vector
field vanishing to second order. Each derivative slot sees exactly
one copy of the frozen first derivative.
-/

@[expose] public section
noncomputable section
open Set Filter Topology

namespace Vacuum.Commutator

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {n : ℕ}

def linearPart (x u : E) (A : E →L[ℝ] E) (y : E) := u + A (y-x)

theorem linearPart_deriv (x u : E) (A : E →L[ℝ] E) (y : E) :
    HasFDerivAt (linearPart x u A) A y := by
  have h := (A.hasFDerivAt (x := y)).sub_const (A x)
  unfold linearPart
  simpa only [map_sub] using (h.const_add u)

theorem linearPart_smooth (x u : E) (A : E →L[ℝ] E) :
    ContDiff ℝ n (linearPart x u A) :=
  contDiff_const.add (A.contDiff.comp (contDiff_id.sub contDiff_const))

def along (X : E → E) (f : E → F) (y : E) := fderiv ℝ f y (X y)

theorem next_derivative (hf : ContDiffAt ℝ ((n:ℕ) + 2 : ℕ) f x)
    (m : Fin (n+1) → E) (u : E) :
    fderiv ℝ (iteratedFDeriv ℝ (n+1) f) x u m =
      fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ n f)) x (m 0) u (Fin.tail m) := by
  have hf' : ContDiffAt ℝ 2 (iteratedFDeriv ℝ n f) x :=
    hf.iteratedFDeriv_right (by push_cast; exact le_of_eq (add_comm ..))
  have hm := hf'.isSymmSndFDerivAt (by simp)
  have hd := hf'.fderiv_right (m := 1) (by norm_num)
  have h := hd.differentiableAt one_ne_zero
  have h1 := hf.differentiableAt_iteratedFDeriv (m := n+1) (by exact_mod_cast Nat.lt_succ_self _)
  have h2 := h.hasFDerivAt.clm_apply (hasFDerivAt_const (m 0) x)
  rw [← hm (u) (m 0)]
  have h3 := (h2.continuousMultilinear_apply_const (Fin.tail m)).fderiv
  have h4 := fderiv_continuousMultilinear_apply_const h1 m
  simp only [← iteratedFDeriv_succ_apply_left] at h3
  rw [h4] at h3
  exact (congrArg (fun p : E →L[ℝ] F => p u) h3).trans (by simp)

theorem affine (y u : E) (A : E →L[ℝ] E)
    (hf : ContDiffAt ℝ (n+1 : ℕ) f x) (m : Fin n → E) :
    iteratedFDeriv ℝ n (along (linearPart y u A) f) x m =
      fderiv ℝ (iteratedFDeriv ℝ n f) x (linearPart y u A x) m +
      ∑ i, iteratedFDeriv ℝ n f x (Function.update m i (A (m i))) := by
  induction n generalizing x with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty,add_zero,iteratedFDeriv_zero_apply]
    have hd := hf.differentiableAt_iteratedFDeriv (m := 0) (by norm_num)
    have hh := fderiv_continuousMultilinear_apply_const hd m
    simp only [iteratedFDeriv_zero_apply] at hh
    exact congrArg (fun p : E →L[ℝ] F => p (linearPart y u A x)) hh
  | succ n ih =>
    let X := linearPart y u A
    have hf' : ContDiffAt ℝ 2 (iteratedFDeriv ℝ n f) x :=
      hf.iteratedFDeriv_right (by push_cast; exact le_of_eq (by ring))
    have hg := hf'.differentiableAt (by norm_num)
    have hX : ContDiffAt ℝ (n+1 : ℕ) X x := (linearPart_smooth ..).contDiffAt
    have he : ContDiffAt ℝ (n+1 : ℕ) (along X f) x :=
      (hf.fderiv_right (by push_cast; exact le_rfl)).clm_apply hX
    have hs := he.differentiableAt_iteratedFDeriv (m := n) (by exact_mod_cast Nat.lt_succ_self _)
    have hmain := ((hf'.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      |>.hasFDerivAt.clm_apply (linearPart_deriv y u A x)).continuousMultilinear_apply_const
      (Fin.tail m)
    let p := fun i : Fin n => Function.update (Fin.tail m) i (A (m i.succ))
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ)
      (fun (i : Fin n) _ => hg.hasFDerivAt.continuousMultilinear_apply_const (p i))
    have h := (hmain.fun_add hsum).congr_of_eventuallyEq
      (f₁ := fun s => iteratedFDeriv ℝ n (along X f) s (Fin.tail m)) (by
        filter_upwards [hf.eventually (by simp)] with s hs'
        exact ih (hs'.of_le (by exact_mod_cast Nat.le_succ _)) (Fin.tail m))
    rw [hs.iteratedFDeriv_succ_apply_left',h.fderiv,next_derivative hf m,Fin.sum_univ_succ]
    have nz (i : Fin n) : (0 : Fin (n+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    simp [iteratedFDeriv_succ_apply_left,Fin.tail_update_zero,Fin.tail_update_succ,p,
      Function.update_of_ne (nz _),add_assoc,add_left_comm]

end Vacuum.Commutator
