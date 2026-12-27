module

public import Vacuum.Geometry.RoundEquivariant

/-!
Commuting the exact metric Codazzi equation by an arbitrary word
of round rotations. A derivative of the error is differentiated as
the displayed explicit function of the metric fields. Its required
qualitative differentiability follows from the equation itself.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Complex

def lift : List Direction → ℝ → Section → Section
  | [], _, f => f
  | b::J, m, f => lie b m (lift J m f)

def regularThrough (n : ℕ) (m : ℝ) (f : Section) :=
  ∀ I : List Direction, I.length ≤ n → admissible m (lift I m f)

variable {f g r : Section} {z : Point} {m : ℝ} {J : List Direction} {n : ℕ}

theorem lower_diff (m : ℝ) (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (lower m f) z :=
  (ofRealCLM.differentiableAt.comp z ((weight_reg z 1).differentiableAt one_ne_zero)).fun_mul
    ((cov_diff m 0 hf).fun_sub ((differentiableAt_const I).fun_mul (cov_diff m 1 hf)))

theorem raise_diff (hg : ContDiffAt ℝ 2 g z) :
    DifferentiableAt ℝ (raiseScalar g) z :=
  (ofRealCLM.differentiableAt.comp z ((weight_reg z 1).differentiableAt one_ne_zero)).fun_mul
    ((D_diff (dir 0) hg).fun_add ((differentiableAt_const I).fun_mul (D_diff (dir 1) hg)))

theorem lie_add (b : Direction) (m : ℝ) (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    lie b m (f+g) z = lie b m f z + lie b m g z := by
  change lie b m (fun y => f y + g y) z = _
  simp only [lie,D_add _ hf hg]
  ring

theorem rotate_relation (b : Direction) (h : lower 2 f = raiseScalar g + r)
    (hf : ∀ z, ContDiffAt ℝ 2 f z) (hg : ∀ z, ContDiffAt ℝ 2 g z) :
    lower 2 (lie b 2 f) = raiseScalar (lie b 0 g) + lie b 1 r := by
  have he : r = lower 2 f - raiseScalar g := by rw [h,add_sub_cancel_left]
  have hr (z : Point) : DifferentiableAt ℝ r z := by
    rw [he]
    exact (lower_diff _ (hf z)).sub (raise_diff (hg z))
  funext z
  rw [lower_lie b _ (hf z),h,lie_add _ _ (raise_diff (hg z)) (hr z),
    Pi.add_apply,raise_lie b (hg z)]
  norm_num

theorem lift_relation (h : lower 2 f = raiseScalar g + r)
    (hf : regularThrough n 2 f) (hg : regularThrough n 0 g) (hj : J.length ≤ n) :
    lower 2 (lift J 2 f) = raiseScalar (lift J 0 g) + lift J 1 r := by
  induction J with
  | nil => exact h
  | cons b J ih =>
    have ht : J.length ≤ n := (Nat.le_succ J.length).trans hj
    obtain ⟨_,hs⟩ := hf J ht
    obtain ⟨_,hw⟩ := hg J ht
    exact rotate_relation b (ih ht) hs.regular hw.regular

theorem geometric_hierarchy {M : Lorentz} {E : Tetrad} {a : Slot} {u v : ℝ}
    (h : ∀ z, OpticalAt M E (place u v z)) (hv : M.IsVacuum)
    (ha : Normal a) (hu : u < v) (hr : regularThrough n 2 (shear M E a u v))
    (ht : regularThrough n 0 (scalar M E a u v)) (hj : J.length ≤ n) :
    let S := lift J 2 (shear M E a u v)
    let T := lift J 0 (scalar M E a u v)
    let R := lift J 1 (source M E a u v)
    finite R ∧
    energy 2 S + 2*mass S ≤ 2*energy 0 T + 2*mass R ∧
    realEnergy (fun y => (T y).re) + realEnergy (fun y => (T y).im) ≤
      2*(energy 2 S + 2*mass S) + 2*mass R := by
  have he := estimates (hr J hj) (ht J hj)
    (lift_relation (codazzi h hv ha hu) hr ht hj)
  exact ⟨he.1,he.2.1,(split_energy (ht J hj)).symm.trans_le he.2.2⟩

end Vacuum.Geometry.Spin.Spherical.Round
