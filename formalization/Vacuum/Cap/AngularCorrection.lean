module

public import Vacuum.Cap.NormalCorrection
import Mathlib.Tactic.Linarith

/-! The projected derivative of the correction. The only angular
derivative of the outgoing form used here is that of Cbar, the
symmetric trace-free component. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex

def angular (f : Vec → ℂ) (x : Vec) :=
  normSq (D (axis 2) f x) + normSq (D (axis 3) f x)

theorem angular_nonneg (f : Vec → ℂ) (x : Vec) : 0 ≤ angular f x :=
  add_nonneg (normSq_nonneg _) (normSq_nonneg _)

theorem conormal_decompose (f : Vec → ℂ) (x : Vec) :
    conormalSquare f x = x 0^2*normSq (D (axis 0) f x) + angular f x :=
  add_assoc _ _ _

/-- The single-solution angular estimates. -/
structure Tangent (M : Lorentz) (E : Tetrad) (x : Vec) (s ε : ℝ) : Prop where
  shear : angular (Bm M E) x ≤ ε^2 * weak s
  regular : angular (Cbar M E) x ≤ ε^2

/-- The angular contribution required from Codazzi and transport. -/
def shapeCost (M N : Lorentz) (E F : Tetrad) (x : Vec) (s : ℝ) :=
  angular (Bm M E-Bm N F) x + weak s*angular (Cbar M E-Cbar N F) x

theorem shapeCost_nonneg (M N : Lorentz) (E F : Tetrad) (x : Vec) (s : ℝ) :
    0 ≤ shapeCost M N E F x s :=
  add_nonneg (angular_nonneg _ _) (mul_nonneg (weak_nonneg _) (angular_nonneg _ _))

private theorem product_angular {a b c d : Vec → ℂ} {x : Vec}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hc : DifferentiableAt ℝ c x) (hd : DifferentiableAt ℝ d x) :
    angular (a*b-c*d) x ≤
      4*(angular (a-c) x*normSq (b x) + angular c x*normSq (b x-d x) +
        normSq (a x-c x)*angular b x + normSq (c x)*angular (b-d) x) := by
  have h (u : Vec) : normSq (D u (a*b-c*d) x) ≤
      4*(normSq (D u (a-c) x)*normSq (b x) + normSq (D u c x)*normSq (b x-d x) +
        normSq (a x-c x)*normSq (D u b x) + normSq (c x)*normSq (D u (b-d) x)) := by
    have he : D u (a*b-c*d) x =
        D u (a-c) x*b x - (-(D u c x*(b x-d x))) +
        (a x-c x)*D u b x - (-(c x*D u (b-d) x)) := by
      change D u (fun z => a z*b z-c z*d z) x =
        D u (fun z => a z-c z) x*b x - (-(D u c x*(b x-d x))) +
        (a x-c x)*D u b x - (-(c x*D u (fun z => b z-d z) x))
      rw [D_sub _ (ha.fun_mul hb) (hc.fun_mul hd),D_product ha hb,D_product hc hd,
        D_sub _ ha hc,D_sub _ hb hd]
      ring
    rw [he]
    exact (norm_four _ _ _ _).trans_eq (by rw [normSq_neg,normSq_neg]; simp only [normSq_mul])
  unfold angular
  linarith only [h (axis 2),h (axis 3)]

variable {M N : Lorentz} {E F : Tetrad} {x : Vec} {U : Polar} {A s ε : ℝ}

theorem Two.angular_bound (p : Two M N E F x) (hs : Band s)
    (h : Shape M E x s ε) (g : Shape N F x s ε)
    (ht : Tangent M E x s ε) (gt : Tangent N F x s ε)
    (d : GapSize (gap (deviations M E x U) (deviations N F x U)) A s) :
    angular (correction M E-correction N F) x ≤
      4*ε^2*shapeCost M N E F x s + 8*ε^2*A*envelope s := by
  have h₁ := mul_le_mul_of_nonneg_left h.incoming
    (angular_nonneg (Cbar M E - Cbar N F) x)
  have h₂ := mul_le_mul gt.regular (dBm d) (normSq_nonneg _) (sq_nonneg _)
  have h₃ := mul_le_mul (dCbar d) ht.shear (angular_nonneg _ _) d.nonneg
  have h₄ := mul_le_mul_of_nonneg_right g.outgoing (angular_nonneg (Bm M E-Bm N F) x)
  have h₅ := mul_le_mul_of_nonneg_left (weak_env hs) (mul_nonneg (sq_nonneg ε) d.nonneg)
  refine (product_angular p.optical.Cbar_diff p.optical.Bm_diff
    p.optical'.Cbar_diff p.optical'.Bm_diff).trans ?_
  unfold shapeCost
  linarith only [h₁,h₂,h₃,h₄,h₅]

/-- Control of m applied to the true difference. The last term uses
only the mixed extreme component of the second solution. -/
theorem Two.projected (p : Two M N E F x) (hn : E 0 x = axis 0)
    (hc : ChartAt M E (coord 0) (coord 1) x)
    (he : SmallGeometry M E (coord 0) (coord 1) x U ε) (hε : ε^2 ≤ 1)
    (hs : Band s) (hu : x 0^2 ≤ 4*power s)
    {K : ℝ} (hk : ε ≤ K) (ha : AngularBound E x K)
    (h : Shape M E x s ε) (g : Shape N F x s ε)
    (ht : Tangent M E x s ε) (gt : Tangent N F x s ε)
    (hb : normSq (onBarM N F x Coefficients.B) ≤ 8*weak s)
    (d : GapSize (gap (deviations M E x U) (deviations N F x U)) A s) :
    x 1^2*normSq (mD E x (correction M E-correction N F)) ≤
      16*K^2 * (32*ε^2*density s (W M E x-W N F x) +
        4*ε^2*shapeCost M N E F x s + 10088*ε^2*A*envelope s +
        32*A*power s*normSq (W N F x 0)) := by
  refine (hc.m_bound he hk ha _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [conormal_decompose]
  linarith only [p.conormal_bound hn hs hu h g d hb hε,p.angular_bound hs h g ht gt d]

end Vacuum.Cap.Comparison
