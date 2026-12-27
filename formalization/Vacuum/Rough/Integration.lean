module

public import Vacuum.Rough.Frozen

/-!
# Integration by parts on the stationary polar metric

The same calculation works for the angular shift and the two local
orthonormal frame fields. Only their area-weighted coefficients and the
two diagonal derivatives must extend continuously to the closed strip.
The unweighted divergence is allowed to be singular at a pole.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace Vacuum.Rough.Polar

structure Scalar where
  u : Point → ℝ
  x : Point → ℝ
  y : Point → ℝ
  cont : ContinuousOn u box
  xc : ContinuousOn x box
  yc : ContinuousOn y box
  dx : ∀ p ∈ inside, HasDerivAt (fun z => u (z,p.2)) (x p) p.1
  dy : ∀ p ∈ inside, HasDerivAt (fun z => u (p.1,z)) (y p) p.2
  seam : ∀ t ∈ Ioo 0 Real.pi, u (t,2*Real.pi) = u (t,0)

namespace Scalar

def const (r : ℝ) : Scalar :=
  ⟨fun _ => r, fun _ => 0, fun _ => 0, continuousOn_const, continuousOn_const,
   continuousOn_const, fun _ _ => hasDerivAt_const _ _, fun _ _ => hasDerivAt_const _ _,
   fun _ _ => rfl⟩

def add (f g : Scalar) : Scalar :=
  ⟨fun p => f.u p+g.u p, fun p => f.x p + g.x p, fun p => f.y p + g.y p,
    f.cont.add g.cont, f.xc.add g.xc, f.yc.add g.yc,
    fun p hp => (f.dx p hp).add (g.dx p hp),
    fun p hp => (f.dy p hp).add (g.dy p hp),
    fun _ ht => by rw [f.seam _ ht,g.seam _ ht]⟩

def sub (f g : Scalar) : Scalar :=
  ⟨fun p => f.u p-g.u p, fun p => f.x p - g.x p, fun p => f.y p - g.y p,
    f.cont.sub g.cont, f.xc.sub g.xc, f.yc.sub g.yc,
    fun p hp => (f.dx p hp).sub (g.dx p hp),
    fun p hp => (f.dy p hp).sub (g.dy p hp),
    fun _ ht => by rw [f.seam _ ht,g.seam _ ht]⟩

def mul (f g : Scalar) : Scalar :=
  ⟨fun p => f.u p*g.u p, fun p => f.x p*g.u p+f.u p*g.x p,
    fun p => f.y p*g.u p+f.u p*g.y p,
    f.cont.mul g.cont, (f.xc.mul g.cont).add (f.cont.mul g.xc),
    (f.yc.mul g.cont).add (f.cont.mul g.yc),
    fun p hp => (f.dx p hp).mul (g.dx p hp),
    fun p hp => (f.dy p hp).mul (g.dy p hp),
    fun _ ht => by rw [f.seam _ ht,g.seam _ ht]⟩

end Scalar

variable {a : Area}

namespace Drift
variable (B : Drift a) (f : Scalar)

def act (p : Point) := B.X p*f.x p+B.Y p*f.y p
def divergence (p : Point) := B.D p*f.u p+B.act f p

theorem act_mul (g : Scalar) (p : Point) :
    B.act (f.mul g) p = B.act f p*g.u p+f.u p*B.act g p := by
  simp only [act,Scalar.mul]; ring

theorem act_add (g : Scalar) (p : Point) :
    B.act (f.add g) p = B.act f p+B.act g p := by
  simp only [act,Scalar.add]; ring

theorem act_sub (g : Scalar) (p : Point) :
    B.act (f.sub g) p = B.act f p-B.act g p := by
  simp only [act,Scalar.sub]; ring

theorem green :
    Integrable (B.divergence f) a.vol ∧ (∫ p, B.divergence f p ∂a.vol) = 0 := by
  let X (p : Point) := B.dx p*f.u p+a.w p*B.X p*f.x p
  let Y (p : Point) := B.dy p*f.u p+a.w p*B.Y p*f.y p
  have hc : ContinuousOn X box := (B.dxc.mul f.cont).add (B.xc.mul f.xc)
  have hd : ContinuousOn Y box := (B.dyc.mul f.cont).add (B.yc.mul f.yc)
  have hl : (∫ p, X p ∂cyl) = 0 := by
    apply flux_x (B.xc.mul f.cont) hc
    · exact fun p hp => (B.xd p hp).mul (f.dx p hp)
    · intro y hy
      simp [(B.poles y hy).1,(B.poles y hy).2]
  have hr : (∫ p, Y p ∂cyl) = 0 := by
    apply flux_y (B.yc.mul f.cont) hd
    · exact fun p hp => (B.yd p hp).mul (f.dy p hp)
    · intro x hx
      simp only [Pi.mul_apply,B.seam x hx,f.seam x hx]
  have he : ∀ᵐ p ∂cyl, a.w p * B.divergence f p = X p + Y p := by
    filter_upwards [ae] with p hp
    unfold divergence act X Y
    linear_combination -f.u p * B.div p hp
  constructor
  · apply (integrable_withDensity_iff a.meas.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    refine ((finite hc).add (finite hd)).congr ?_
    filter_upwards [ae,he] with p hp he'
    simp only [ENNReal.toReal_ofReal (a.pos p hp).le,Pi.add_apply,← he',mul_comm]
  rw [a.integral,integral_congr_ae he,integral_add (finite hc) (finite hd),hl,hr,add_zero]

end Drift
end Vacuum.Rough.Polar
