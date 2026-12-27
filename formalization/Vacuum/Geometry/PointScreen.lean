module

public import Vacuum.Geometry.PointControl
import Mathlib.Tactic.Ring

/-!
Horizontal derivatives of rough coefficients at pointwise orders.
The transverse shift is multiplied by the conormal derivative
itself. This avoids differentiating W₀ in the Codazzi estimate.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Round Set Complex Filter
open scoped Topology ComplexConjugate

variable {n : ℕ} {f : Signal (n+1)} {x : Vec} {E : Tetrad} {i : Slot}

theorem speed_coeff : coeff (fun y => (↑(speed y) : ℂ)) :=
  coeff.real (fun _ hy => speed_regular hy.1 _)

theorem physical_screen (hi : Horizontal i) (hu : x 0 ≠ 0) (hv : E i x 1 = 0)
    (F : Scalar) :
    D (E i x) F x = (↑(speed x):ℂ) * du i F x + pushed E i F x := by
  have hh : D (field i x) F x = (↑(speed x) : ℂ) * du i F x := by
    rcases hi with rfl|rfl <;> simp [field,du,conormal,D,Complex.real_smul]
  rw [← hh,← pushed_eq hi hu hv F]
  simp only [D,Pi.sub_apply,map_sub]
  ring

theorem Control.point_push (h : Control (n+1) f Site.shapeRate) (i : Slot) :
    Control n (fun s => pushed s.E i (f s)) Site.deviationRate := by
  have hh (j : Slot) := ((velocity_control (n+1) le_rfl i j).less (Nat.le_succ n)).low_product
    (h.direction j)
  exact ((hh 0).add (hh 2)).add (hh 3)

theorem Control.point_screen (h : Control (n+1) f Site.shapeRate) (hi : Horizontal i) :
    Control n (fun s x => D (s.E i x) (f s) x) Site.deviationRate := by
  apply (((h.direction i).deviation.smooth speed_coeff).add (h.point_push i)).congr
  intro s
  filter_upwards [Round.projected s.fields hi,
    (continuous_apply 0).continuousAt.eventually (eventually_ne_nhds s.fields.off)] with y hv hu
  exact (physical_screen hi hu hv _).symm

theorem Control.point_md (h : Control (n+1) f Site.shapeRate) :
    Control n (fun s x => mD s.E x (f s)) Site.deviationRate :=
  (h.point_screen (.inl rfl)).add ((h.point_screen (.inr rfl)).factor I)

theorem Control.point_bar (h : Control (n+1) f Site.shapeRate) :
    Control n (fun s x => barMD s.E x (f s)) Site.deviationRate :=
  (h.point_screen (.inl rfl)).sub ((h.point_screen (.inr rfl)).factor I)

theorem Control.point_spin (h : Control (n+1) f Site.shapeRate) :
    Control n (fun s x => screenSpin s.M s.E x * f s x) Site.deviationRate := by
  have hh := h.less (Nat.le_succ n)
  have ha := CoeffBound.regular_part (spin_control (n+1))
  apply (((ha.less (Nat.le_succ n)).low_product hh).add (hh.deviation.smooth polarSpin_coeff)).eq
  intro s x
  ring

theorem point_rho (n : ℕ) :
    Control n (fun (s : Site (n+1)) x => mD s.E x rho) Site.deviationRate := by
  have hh := ((CoeffBound.regular_part (c_control (n+1))).less (Nat.le_succ n)).shape.deviation
  apply ((hh.smooth rho_coeff).smooth rho_coeff).congr
  intro s
  filter_upwards [Round.projected s.fields (.inl rfl),Round.projected s.fields (.inr rfl),
    patch_open.eventually_mem s.fields.inside] with y h₂ h₃ hy
  have hc : screenCoord s.E 0 y = ↑(s.E 2 y 0) + I * ↑(s.E 3 y 0) := by
    apply Complex.ext <;> simp [screenCoord]
  rw [mD,rho_derivative hy.1,rho_derivative hy.1,h₂,h₃,ofReal_zero,hc]
  ring

end Vacuum.Geometry.Spin.Spherical.Calc
