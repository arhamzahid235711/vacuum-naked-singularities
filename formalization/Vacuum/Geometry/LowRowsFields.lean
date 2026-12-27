module

public import Vacuum.Geometry.LowRowsCost
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Pointwise conormal costs of the principal, model and algebraic terms
in the three corrected second rows. Here the conormal commutations
are applied to the actual right hand sides of the transport laws.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Round Shell Complex Filter
open scoped ComplexConjugate

variable {n : ℕ} {f : Signal (n+1)} {i : Slot}

theorem Control.row_push (h : Control (n+1) f Site.lightRate) (i : Slot) :
    Control n (fun s => pushed s.E i (f s)) Site.rowRate := by
  have hh (j : Slot) := ((velocity_control (n+1) le_rfl i j).less
    (Nat.le_succ n)).shape.as_force.row_times (h.direction j)
  exact ((hh 0).add (hh 2)).add (hh 3)

theorem Control.row_screen (h : Control (n+1) f Site.lightRate) (hi : Horizontal i) :
    Control n (fun s x => D (s.E i x) (f s) x) Site.rowRate := by
  apply (((h.direction i).as_row.smooth speed_coeff).add (h.row_push i)).congr
  intro s
  filter_upwards [Round.projected s.fields hi,
    (continuous_apply 0).continuousAt.eventually (eventually_ne_nhds s.fields.off)] with y hv hu
  exact (physical_screen hi hu hv _).symm

theorem Control.row_bar (h : Control (n+1) f Site.lightRate) :
    Control n (fun s x => barMD s.E x (f s)) Site.rowRate :=
  (h.row_screen (.inl rfl)).sub ((h.row_screen (.inr rfl)).factor I)

theorem light_second (n : ℕ) (i : Slot) :
    Control n (fun s : Site n => right (W s.M s.E) (correction s.M s.E) i) Site.lightRate := by
  have hh := light_control n i.succ (by simp)
  by_cases hi : i = 1
  · exact (hh.sub (light_correction n)).eq fun s x => by simp [right,hi,Site.curvature]
  exact hh.eq fun s x => by simp [right,hi,Site.curvature]

theorem model_second (n : ℕ) (hi : i ≠ 0) :
    Control n (fun (s : Site n) x => (polar x).Nrow i (W s.M s.E x i.castSucc)
      (secondSlot (W s.M s.E x) (correction s.M s.E x) i)) Site.rowRate := by
  have hh := (light_control n i.castSucc (by simpa)).as_row.smooth polar_coeff.2
  have ht := (light_second n i).as_row.smooth rho_coeff
  apply ((hh.factor (-(4 - 2 * (i.val : ℂ)))).add (ht.factor (4 - (i.val : ℂ)))).eq
  intro s x
  simp only [Site.curvature,rho,right,secondSlot,Polar.Nrow,mul_assoc]

theorem row_cubic (n : ℕ) :
    Control n (fun s : Site n => cubic s.M s.E) Site.rowRate := by
  have hb := CoeffBound.shape_part (shear_control n)
  have hc := CoeffBound.regular_part (entry_geometry n .Cm (by norm_num [Entry.exponent]))
  have ht := hb.multiply hb.cnj
  have hu := (hc.multiply ht).mono Site.cubic_force
  have hv := (ht.mono Site.square_force).smooth rho_coeff
  apply (hu.add hv).eq
  intro s x
  change (onM s.M s.E x Coefficients.C - rho x) *
    (Bm s.M s.E x * conj (Bm s.M s.E x)) +
    rho x * (Bm s.M s.E x * conj (Bm s.M s.E x)) = _
  rw [Complex.mul_conj,cubic]
  ring

theorem nonlinear_second (n : ℕ) (hi : i ≠ 0) :
    Control n (fun (s : Site n) x => (deviations s.M s.E x (polar x)).N
      (W s.M s.E x) (correction s.M s.E x) (cubic s.M s.E x) i) Site.rowRate := by
  have ha := (CoeffBound.regular_part (entry_geometry n .Abar
    (by norm_num [Entry.exponent]))).shape.as_force
  have hb := (CoeffBound.shape_part (trace_control n)).as_force
  have hc := (CoeffBound.regular_part (entry_geometry n .Cbar
    (by norm_num [Entry.exponent]))).shape.as_force
  have h₁ := light_control n 1 (by decide)
  have h₂ := light_control n 2 (by decide)
  have h₃ := light_control n 3 (by decide)
  have h₄ := light_control n 4 (by decide)
  fin_cases i
  · contradiction
  · apply ((((ha.row_times h₁).factor (-2)).sub
      ((hb.row_times (h₂.sub (light_correction n))).factor 3)).add (row_cubic n)).eq
    intro s x
    simp [Site.connection,Site.curvature,connectionField,Entry.extract,Deviations.N,mul_assoc]
  · apply (((hc.row_times h₁).factor (-2)).sub ((hb.row_times h₃).factor 2)).eq
    intro s x
    simp [Site.connection,Site.curvature,connectionField,Entry.extract,Deviations.N,mul_assoc]
  · apply ((((hc.row_times h₂).factor (-3)).add
      ((ha.row_times h₃).factor 2)).sub (hb.row_times h₄)).eq
    intro s x
    simp [Site.connection,Site.curvature,connectionField,Entry.extract,Deviations.N,mul_assoc]

end Vacuum.Geometry.Spin.Spherical.Calc
