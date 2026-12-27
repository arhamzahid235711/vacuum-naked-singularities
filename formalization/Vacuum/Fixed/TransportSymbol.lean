module

public import Vacuum.Fixed.HeightSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The coefficient in the pulled-back Laplacian

Away from the endpoints the principal coefficient is
R(t) F'(t)² / R(F(t)). Its order is read from three regular
factors, so the proof never divides by a vanishing radius.
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal.Change
open Meridian

def principal (d e c : ℝ → ℝ) (t : ℝ) := d t*d t*(e t)⁻¹*(c t)⁻¹

structure Symbol {k : ℕ} (m : ℕ) (a : Axis k) (p w : Fields k) (b : ℝ → ℝ) : Prop where
  north : a.F 1 = 1
  slope : ∀ t ∈ strip, 1/4 ≤ deriv a.F t
  flux : Flux (coordinate k) p w
  lap : InOrder m (w a)
  mem : InOrder m b
  bound : ∀ t ∈ heights, b t ≤ 9
  exact_sq : ∀ t ∈ heights,
    R t*p a t*p a t = 4*(a.F t)^2*R (a.F t)*b t

variable {m k : ℕ} {a : Axis k} {d e c : ℝ → ℝ} {p w : Fields k}

namespace Factors
variable (h : Factors m a d e c)
include h

theorem principal_mem (hm : 4 ≤ m) : InOrder m (principal d e c) :=
  (((h.slope.mem.mul h.slope.mem hm).mul h.equator.inv hm).mul h.pole.inv hm)

theorem principal_bound (t) (ht : t ∈ heights) : principal d e c t ≤ 9 := by
  obtain ⟨hd,hd'⟩ := h.slope.bounds _ ht
  have he := (h.equator.bounds _ ht).1
  have hc := (h.pole.bounds _ ht).1
  have he' : 0 < e t := by linarith
  have hc' : 0 < c t := by linarith
  unfold principal
  field_simp
  nlinarith [mul_le_mul he hc (by norm_num) he'.le]

theorem principal_eq (hf : Flux (coordinate k) p w) :
    ∀ t ∈ heights, R t*p a t*p a t = 4*(a.F t)^2*R (a.F t)*principal d e c t := by
  have hc : ContinuousOn (fun t => 4*(a.F t)^2*R (a.F t)*principal d e c t) heights := by
    obtain ⟨_,hd⟩ := h.slope.mem
    obtain ⟨_,he⟩ := h.equator.inv
    obtain ⟨_,hp⟩ := h.pole.inv
    exact (((a.cont.pow 2).const_mul _).mul (radius_cont.comp a.cont a.maps)).mul
      (((hd.cont.mul hd.cont).mul he.cont).mul hp.cont)
  have ha := (hf a).slope
  suffices EqOn (fun t => R t*p a t*p a t)
      (fun t => 4*(a.F t)^2*R (a.F t)*principal d e c t) heights from fun _ ht => this ht
  refine strip_dense ((radius_cont.mul ha).mul ha) hc ?_
  intro t ht
  have hw := Ioo_subset_Icc_self ht
  have hp := ((hf a).first t ht).unique ((a.regular t ht).hasDerivAt.fun_pow 2)
  norm_num at hp
  dsimp only
  rw [hp,mul_assoc (2:ℝ),h.derivative t ht,h.square t hw,h.radius t hw]
  have he : 0 < e t := lt_of_lt_of_le (by norm_num) (h.equator.bounds _ hw).1
  have hu : 0 < c t := lt_of_lt_of_le (by norm_num) (h.pole.bounds _ hw).1
  unfold principal
  field_simp
  ring

end Factors

theorem Axis.symbol (a : Axis (m+2)) (hm : 5 ≤ m) (ht : Tiny m a.d)
    (h₁ : a.F 1 = 1) : ∃ p w b, Symbol m a p w b := by
  obtain ⟨d,e,c,h⟩ := a.factors (by omega) ht h₁
  obtain ⟨p,w,hf,_,_⟩ := (coordinate_jets (k := m+2) (n := 0+2) (by omega)).flux
  obtain ⟨B,_,hb⟩ := (hf.down (stable_coordinate (m+2))).bound
  exact ⟨p,w,_,h₁,h.lower_slope h₁,hf,⟨B,hb a⟩,h.principal_mem (by omega),
    h.principal_bound,h.principal_eq hf⟩

end Vacuum.Fixed.Zonal.Change
