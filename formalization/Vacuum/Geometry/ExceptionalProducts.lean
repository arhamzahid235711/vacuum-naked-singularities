module

public import Vacuum.Geometry.BilinearControl
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
All exceptional products, including the residual unscaled normal
derivative that may leak into pair zero. This derivative is reduced
using the physical vacuum null equations, without a mixed derivative
or a bound on an ordinary normal derivative of curvature.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter Shell Complex
open scoped ComplexConjugate

theorem correction_quadratic (n : ℕ) :
    Quadratic (fun s : Site n => correction s.M s.E) (-(1/3)) := by
  have hc := entry_geometry n .Cbar (a:=0) (by norm_num [Entry.exponent])
  have hb := entry_geometry n .Bm (a:=-(1/3)) (by norm_num [Entry.exponent])
  have hh := hc.quadratic hb
  rw [zero_add] at hh
  exact hh

theorem rho_correction (n : ℕ) :
    Demand (fun (s : Site n) x => rho x * correction s.M s.E x) 0 :=
  ((correction_quadratic n).smooth rho_coeff).demand (by norm_num)

theorem B_correction (n : ℕ) :
    Demand (fun (s : Site n) x => correction s.M s.E x * s.connection .Bbar x) 0 := by
  have hb := entry_geometry n .Bbar (a:=-(1/3)) (by norm_num [Entry.exponent])
  exact ((correction_quadratic n).cubic hb).demand (by norm_num)

theorem cubic_demand (n : ℕ) : Demand (fun s : Site n => cubic s.M s.E) 0 := by
  have hb := entry_geometry n .Bm (a:=-(1/3)) (by norm_num [Entry.exponent])
  have hc := entry_geometry n .Cm (a:=0) (by norm_num [Entry.exponent])
  have ht := hb.quadratic hb.cnj
  have hu := (ht.cubic hc).demand (b:=0) (by norm_num)
  have hv := (ht.smooth rho_coeff).demand (b:=0) (by norm_num)
  apply (hu.add hv).eq
  intro s x
  change Bm s.M s.E x * conj (Bm s.M s.E x) *
    (onM s.M s.E x Coefficients.C - rho x) +
    rho x * (Bm s.M s.E x * conj (Bm s.M s.E x)) = _
  rw [Complex.mul_conj,cubic]
  ring

theorem normal_identity {M : Lorentz} {E : Tetrad} {x : Vec} (h : OpticalAt M E x)
    (he : E 0 x = axis 0) (hv : M.IsVacuum) :
    normal (correction M E) x =
      -(connectionField M E .Cbar x * W M E x 0) -
        3 * (correction M E x * connectionField M E .Bbar x) +
        3 * (rho x * correction M E x) - cubic M E x := by
  have ht := h.correction_identity hv
  rw [h.mixed_split,h.Bbar_entry,he] at ht
  change D (axis 0) (correction M E) x =
    -(Cbar M E x * W M E x 0) -
      3 * (correction M E x * (onBarM M E x Coefficients.B + rho x)) +
      3 * (rho x * correction M E x) - cubic M E x
  rw [h.Bbar_entry,cubic,← Complex.mul_conj]
  unfold correction at *
  linear_combination -ht

theorem normal_demand (n : ℕ) :
    Demand (fun s : Site n => normal (correction s.M s.E)) (-(4/3)) := by
  have hc := entry_geometry n .Cbar (a:=0) (by norm_num [Entry.exponent])
  have hw := slot_curvature n 0 (a:=-(4/3)) (by norm_num [curvatureExponent])
  have hh := (hc.source hw (c:=-(4/3)) (by norm_num)).factor (-1)
  have hu := ((B_correction n).factor 3).weaken (b:=-(4/3)) (by norm_num)
  have hv := ((rho_correction n).factor 3).weaken (b:=-(4/3)) (by norm_num)
  have ht := (cubic_demand n).weaken (b:=-(4/3)) (by norm_num)
  apply (((hh.sub hu).add hv).sub ht).congr
  intro s
  filter_upwards [s.fields.optical.optical_near,s.fields.fixed] with x h he
  rw [normal_identity h he s.fields.vacuum,neg_one_mul]
  rfl

end Vacuum.Geometry.Spin.Spherical.Calc
