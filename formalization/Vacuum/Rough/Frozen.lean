module

public import Vacuum.Rough.Cylinder
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Exact frozen energy for the exterior shear

The field M is the conormal derivative z ∂z H of the frozen
shear, in a stationary orthonormal angular frame. Its time equation
contains the skew action of both the frame and the angular generator.
The area element below is for the time-independent limiting metric.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace Vacuum.Rough.Polar

/-- Density of angular area in colatitude and azimuth. -/
structure Area where
  w : Point → ℝ
  meas : Measurable w
  cont : ContinuousOn w box
  pos : ∀ p ∈ inside, 0 < w p

namespace Area

def vol (a : Area) := cyl.withDensity (fun p => ENNReal.ofReal (a.w p))

theorem integral (a : Area) (f : Point → ℝ) :
    (∫ p, f p ∂a.vol) = ∫ p, a.w p * f p ∂cyl := by
  rw [vol, integral_withDensity_eq_integral_toReal_smul a.meas.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae.mono fun p hp => by
    simp [ENNReal.toReal_ofReal (a.pos p hp).le])

theorem int (a : Area) {f : Point → ℝ} (h : ContinuousOn f box) : Integrable f a.vol := by
  apply (integrable_withDensity_iff a.meas.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  exact (finite (h.mul a.cont)).congr (ae.mono fun p hp => by
    simp [ENNReal.toReal_ofReal (a.pos p hp).le])

instance vol_finite (a : Area) : IsFiniteMeasure a.vol :=
  ((integrable_const_iff (c := (1:ℝ))).mp (a.int continuousOn_const)).resolve_left one_ne_zero

end Area

/-- The two recorded derivatives are the coordinate derivatives of
the area-weighted drift. Their sum is its invariant divergence density. -/
structure Drift (a : Area) where
  X : Point → ℝ
  Y : Point → ℝ
  dx : Point → ℝ
  dy : Point → ℝ
  D : Point → ℝ
  xc : ContinuousOn (fun p => a.w p * X p) box
  yc : ContinuousOn (fun p => a.w p * Y p) box
  dxc : ContinuousOn dx box
  dyc : ContinuousOn dy box
  xd : ∀ p ∈ inside, HasDerivAt (fun x => a.w (x,p.2)*X (x,p.2)) (dx p) p.1
  yd : ∀ p ∈ inside, HasDerivAt (fun y => a.w (p.1,y)*Y (p.1,y)) (dy p) p.2
  div : ∀ p ∈ inside, dx p + dy p = a.w p * D p
  poles : ∀ y ∈ Ioo 0 (2*Real.pi), a.w (0,y) * X (0,y) = 0 ∧
                                  a.w (Real.pi,y) * X (Real.pi,y) = 0
  seam : ∀ x ∈ Ioo 0 Real.pi,
    a.w (x,2*Real.pi) * Y (x,2*Real.pi) = a.w (x,0) * Y (x,0)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {a : Area} {B : Drift a} {κ : ℝ}

structure Frozen (B : Drift a) (κ : ℝ) (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] where
  M : ℝ → Point → W
  X : ℝ → Point → W
  Y : ℝ → Point → W
  R : ℝ → Point → W
  mc : ∀ b, 0 ≤ b → ContinuousOn (Function.uncurry M) (slab b)
  xc : ∀ b, 0 ≤ b → ContinuousOn (Function.uncurry X) (slab b)
  yc : ∀ b, 0 ≤ b → ContinuousOn (Function.uncurry Y) (slab b)
  seam : ∀ t, 0 ≤ t → ∀ x ∈ Ioo 0 Real.pi, ‖M t (x,2*Real.pi)‖ = ‖M t (x,0)‖
  skew : ∀ t, 0 < t → ∀ p ∈ inside, inner ℝ (M t p) (R t p) = 0
  dx : ∀ t, 0 < t → ∀ p ∈ inside, HasDerivAt (fun x => M t (x,p.2)) (X t p) p.1
  dy : ∀ t, 0 < t → ∀ p ∈ inside, HasDerivAt (fun y => M t (p.1,y)) (Y t p) p.2
  eqn : ∀ t, 0 < t → ∀ p ∈ inside, HasDerivAt (fun s => M s p)
    (B.X p • X t p + B.Y p • Y t p + R t p + (B.D p/2 - 2*κ) • M t p) t

namespace Frozen
variable (f : Frozen B κ W)

def U (t : ℝ) (p : Point) := Real.exp (4*κ*t)*(a.w p*‖f.M t p‖^2)
def V (t : ℝ) (p : Point) := Real.exp (4*κ*t)*(a.w p*B.X p*‖f.M t p‖^2)
def P (t : ℝ) (p : Point) := Real.exp (4*κ*t)*(a.w p*B.Y p*‖f.M t p‖^2)
def L (t : ℝ) (p : Point) :=
  Real.exp (4*κ*t)*(B.dx p*‖f.M t p‖^2 + a.w p*B.X p*(2*inner ℝ (f.M t p) (f.X t p)))
def N (t : ℝ) (p : Point) :=
  Real.exp (4*κ*t)*(B.dy p*‖f.M t p‖^2 + a.w p*B.Y p*(2*inner ℝ (f.M t p) (f.Y t p)))

theorem evolution {t : ℝ} (ht : 0 < t) {p : Point} (hp : p ∈ inside) :
    HasDerivAt (fun s => f.U s p) (f.L t p + f.N t p) t := by
  have e := ((hasDerivAt_id' t).const_mul (4*κ)).exp
  convert e.mul ((f.eqn t ht p hp).norm_sq.const_mul (a.w p)) using 1
  · rfl
  simp only [L,N,inner_add_right,real_inner_smul_right,f.skew t ht p hp,
    real_inner_self_eq_norm_sq]
  linear_combination Real.exp (4*κ*t)*‖f.M t p‖^2 * B.div p hp

theorem area_cylinder {b : ℝ} {v : Point → ℝ} (hv : ContinuousOn v box) :
    ContinuousOn (fun q : ℝ × Point => v q.2) (slab b) :=
  hv.comp continuous_snd.continuousOn fun _ h => h.2

theorem uc (b : ℝ) (hb : 0 ≤ b) : ContinuousOn (Function.uncurry f.U) (slab b) := by
  have e : Continuous (fun p : ℝ × Point => Real.exp (4*κ*p.1)) := by fun_prop
  exact e.continuousOn.mul ((area_cylinder a.cont).mul ((f.mc b hb).norm.pow 2))

theorem lc (b : ℝ) (hb : 0 ≤ b) : ContinuousOn (Function.uncurry f.L) (slab b) := by
  have e : Continuous (fun p : ℝ × Point => Real.exp (4*κ*p.1)) := by fun_prop
  have m := f.mc b hb
  exact e.continuousOn.mul (((area_cylinder B.dxc).mul (m.norm.pow 2)).add
     ((area_cylinder B.xc).mul (continuousOn_const.mul (m.inner (𝕜 := ℝ) (f.xc b hb)))))

theorem nc (b : ℝ) (hb : 0 ≤ b) : ContinuousOn (Function.uncurry f.N) (slab b) := by
  have e : Continuous (fun p : ℝ × Point => Real.exp (4*κ*p.1)) := by fun_prop
  have m := f.mc b hb
  exact e.continuousOn.mul (((area_cylinder B.dyc).mul (m.norm.pow 2)).add
     ((area_cylinder B.yc).mul (continuousOn_const.mul (m.inner (𝕜 := ℝ) (f.yc b hb)))))

theorem flux (t : ℝ) (ht : 0 < t) :
    (∫ p, f.L t p + f.N t p ∂cyl) = 0 := by
  have hm : ContinuousOn (f.M t) box :=
    (f.mc t ht.le).comp (show Continuous (fun p : Point => (t,p)) from by fun_prop).continuousOn
      (fun _ hp => ⟨right_mem_Icc.mpr ht.le,hp⟩)
  have hl := at_time (f.lc t ht.le) (right_mem_Icc.mpr ht.le)
  have hn := at_time (f.nc t ht.le) (right_mem_Icc.mpr ht.le)
  have hc : ContinuousOn (f.V t) box :=
    continuousOn_const.mul (B.xc.mul (hm.norm.pow 2))
  have hd : ContinuousOn (f.P t) box :=
    continuousOn_const.mul (B.yc.mul (hm.norm.pow 2))
  rw [integral_add (finite hl) (finite hn),flux_x hc hl,flux_y hd hn,add_zero]
  · intro p hp
    exact ((B.yd p hp).mul (f.dy t ht p hp).norm_sq).const_mul _
  · intro x hx
    simp only [P,B.seam x hx,f.seam _ ht.le x hx]
  · intro p hp
    exact ((B.xd p hp).mul (f.dx t ht p hp).norm_sq).const_mul _
  · intro y hy
    simp [V,(B.poles y hy).1,(B.poles y hy).2]

theorem exact_energy {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (4*κ*t) * (∫ p, ‖f.M t p‖^2 ∂a.vol) =
      ∫ p, ‖f.M 0 p‖^2 ∂a.vol := by
  have e := total ht (f.uc t ht) (g := fun s p => f.L s p + f.N s p)
    ((f.lc t ht).add (f.nc t ht))
    (fun _ hs _ hp => f.evolution hs.1 hp) (fun s hs => f.flux s hs.1)
  rw [a.integral,a.integral]
  simpa only [U,mul_zero,Real.exp_zero,one_mul,integral_const_mul] using e

def leading (a₀ : ℝ) (q : ℝ × Point) :=
  q.1 ^ (-1+2*κ) • f.M (Real.log (a₀/q.1)) q.2

def coefficient (a₀ : ℝ) := a₀^(-4*κ) * ∫ p, ‖f.M 0 p‖^2 ∂a.vol

/-- Exact power on the entire front. The exponent of the affine speed
has not yet been included. -/
theorem leading_energy {a₀ z : ℝ} (hz : 0 < z) (ha : z ≤ a₀) :
    (∫ y, ‖f.leading a₀ (z,y)‖^2 ∂a.vol) = f.coefficient a₀ * z^(-2+8*κ) := by
  have h₀ := hz.trans_le ha
  have ht := Real.log_nonneg ((one_le_div hz).mpr ha)
  simp only [leading,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul,
    coefficient,← f.exact_energy ht,← Real.rpow_mul_natCast hz.le]
  rw [Real.log_div h₀.ne' hz.ne', Real.rpow_def_of_pos hz,
    Real.rpow_def_of_pos h₀, Real.rpow_def_of_pos hz]
  generalize (∫ p, ‖f.M (Real.log a₀ - Real.log z) p‖^2 ∂a.vol) = A
  rw [← mul_assoc _ _ A, mul_right_comm _ A, ← Real.exp_add, ← Real.exp_add]
  congr 2
  push_cast
  ring

theorem leading_meas {a₀ b : ℝ} (hb : b ≤ a₀) :
    AEStronglyMeasurable (f.leading a₀) ((volume.restrict (Ioo 0 b)).prod a.vol) := by
  have h : ContinuousOn (f.leading a₀) (Ioo 0 b ×ˢ box) := by
    intro p hp
    have hz : 0 < p.1 := hp.1.1
    have ha := (show p.1 < b from hp.1.2).trans_le hb
    have h₀ := hz.trans ha
    let g : ℝ × Point → ℝ × Point := fun q => (Real.log (a₀/q.1),q.2)
    have hg : ContinuousAt g p :=
      ((continuousAt_const.div continuousAt_fst hz.ne').log
        (div_pos h₀ hz).ne').prodMk continuousAt_snd
    have ht : 0 ≤ (g p).1 := Real.log_nonneg ((one_le_div hz).mpr ha.le)
    let r := (g p).1 + 1
    have hr : (g p).1 < r := lt_add_one _
    have hs : ∀ᶠ x in 𝓝[Ioo 0 b ×ˢ box] p, g x ∈ slab r := by
      filter_upwards [self_mem_nhdsWithin,hg.fst.continuousWithinAt
        (gt_mem_nhds hr)] with q hq ht'
      have hq' : q.1 ∈ Ioo 0 b := hq.1
      exact ⟨⟨Real.log_nonneg ((one_le_div hq'.1).mpr (hq'.2.le.trans hb)),le_of_lt ht'⟩,hq.2⟩
    have hm := (f.mc r (ht.trans hr.le)) (g p) ⟨⟨ht,hr.le⟩,hp.2⟩
    have hx : ContinuousWithinAt ((Function.uncurry f.M) ∘ g) (Ioo 0 b ×ˢ box) p :=
      hm.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hg.continuousWithinAt,hs⟩)
    exact (continuousAt_fst.rpow_const (.inl hz.ne')).continuousWithinAt.smul hx
  apply AEStronglyMeasurable.mono_ac
    (Measure.AbsolutelyContinuous.prod (Measure.AbsolutelyContinuous.refl _)
      (withDensity_absolutelyContinuous _ _))
  rw [closed_box,Measure.prod_restrict]
  exact h.aestronglyMeasurable (measurableSet_Ioo.prod (measurableSet_Icc.prod measurableSet_Icc))

end Frozen
end Vacuum.Rough.Polar
