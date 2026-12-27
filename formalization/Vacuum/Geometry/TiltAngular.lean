module

public import Vacuum.Geometry.TiltPhysical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
One angular derivative of the quadratic physical trace force.
At the highest angular order the weak factor |u/v|^(-1/6)
is allowed on the other factor. Its square is absorbed by
the weight |u/v|^(5/6) of the signed primitive.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Round Complex
open scoped ComplexConjugate

variable {n : ℕ} {x : Vec} {f g : Signal n} {i : Slot}

theorem Site.step_angle (s : Site n) :
    incomingAngular n s.M s.E s.x * s.geom (low n) ≤ s.incoming :=
  le_add_of_nonneg_left (add_nonneg (s.curv_nonneg _)
    (mul_nonneg (by norm_num) s.quadraticCost_nonneg))

theorem Site.product_shape (s : Site n) :
    mag (-(1/3)) s.x * s.geom (low n) * (mag (-(1/3)) s.x * s.geom n) ≤
      mag (-(5/6)) s.x * s.incoming := by
  rw [mul_mul_mul_comm,← mag_add s.annular,mul_comm (s.geom (low n))]
  exact (mul_le_mul_of_nonneg_right (mag_anti s.annular (by norm_num : -(5/6:ℝ) ≤ -(1/3) + -(1/3)))
    (mul_nonneg (s.geom_nonneg _) (s.geom_nonneg _))).trans
      (s.step_quadratic.trans s.step_weight)

theorem Site.product_angle (s : Site n) {A : ℝ} (ha : A ≤ incomingAngular n s.M s.E s.x) :
    A * (mag (-(1/3)) s.x * s.geom (low n)) ≤ mag (-(5/6)) s.x * s.incoming := by
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right ha (s.geom_nonneg _)).trans s.step_angle) (mag_nonneg ..)).trans
  exact mul_le_mul_of_nonneg_right (mag_anti s.annular (by norm_num)) s.step_nonneg

theorem angular_step (hf : CoeffBound f (-(1/3))) (hg : CoeffBound g (-(1/3)))
    (hf' : ∀ s, ContDiffAt ℝ (↑(n+1:ℕ)) (f s) s.x)
    (hg' : ∀ s, ContDiffAt ℝ (↑(n+1:ℕ)) (g s) s.x)
    (ha : ∀ s, sumSq n (du i (f s)) s.x ≤ incomingAngular n s.M s.E s.x)
    (hb : ∀ s, sumSq n (du i (g s)) s.x ≤ incomingAngular n s.M s.E s.x) :
    StepTerm (fun s => du i (fun x => f s x * g s x)) := by
  apply (Control.leibniz hf hg hf' hg' i).le_factor (by norm_num : (0:ℝ) ≤ 4)
  · exact fun s => mul_nonneg (mag_nonneg ..) s.step_nonneg
  · intro s
    linarith only [s.product_shape,s.product_angle (ha s),s.product_angle (hb s)]

theorem step_trace_angle (n : ℕ) (hi : Horizontal i) :
    StepTerm (fun s : Site n => du i (tracePhysical s.M s.E)) := by
  have ht := entry_geometry n .Bbar (a:=-(1/3)) (by norm_num [Entry.exponent])
  have hs : CoeffBound (fun s : Site n => Bm s.M s.E) (-(1/3)) :=
    entry_geometry n .Bm (by norm_num [Entry.exponent])
  have hr (s : Site n) := s.fields.reserve.entry_regular .Bbar
  have hu (s : Site n) := s.fields.reserve.entry_regular .Bm
  have ha (s : Site n) : sumSq n (du i (s.connection .Bbar)) s.x ≤
      incomingAngular n s.M s.E s.x :=
    (angularSum_ge hi ..).trans (le_add_of_nonneg_right (angularSum_nonneg ..))
  have hb (s : Site n) : sumSq n (du i (Bm s.M s.E)) s.x ≤ incomingAngular n s.M s.E s.x :=
    (angularSum_ge hi ..).trans (le_add_of_nonneg_left (angularSum_nonneg ..))
  have hc (s : Site n) :
      sumSq n (du i (fun x => conj (Bm s.M s.E x))) s.x ≤ incomingAngular n s.M s.E s.x := by
    apply (angularSum_ge hi ..).trans
    rw [angularSum_cnj (s.fields.shears.1)]
    exact le_add_of_nonneg_left (angularSum_nonneg ..)
  have h₁ := angular_step ht ht hr hr ha ha
  have h₂ := angular_step hs hs.cnj hu
    (fun s => conjCLE.contDiff.contDiffAt.comp _ (hu s)) hb hc
  apply (Control.add h₁ h₂).congr
  intro s
  filter_upwards [(hr s).eventually (Inputs.finite _),(hu s).eventually (Inputs.finite _)]
    with y hy hy'
  have hd := hy.differentiableAt (by simp)
  have he := hy'.differentiableAt (by simp)
  exact (D_add _ (hd.fun_mul hd) (he.fun_mul (cnj_diff he))).symm

end Vacuum.Geometry.Spin.Spherical.Calc
