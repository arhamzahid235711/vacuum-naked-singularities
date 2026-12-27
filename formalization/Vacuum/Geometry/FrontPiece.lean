module

public import Vacuum.Geometry.FrontRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Old annular controls and new linear traces needed for G5 and G6.
The two high Weyl costs are the actual flux channels, and the new
lapse input is the earlier clock estimate. No bound on a differentiated
lapse, on an extra trace derivative, or on a stronger shear mass is
included. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set Complex
open scoped Topology ComplexConjugate

structure Piece (n : ℕ) where
  M : Lorentz
  E : Tetrad
  a : ℝ
  b : ℝ
  e : ℝ
  B : ℝ
  A : ℝ
  pos : 0 ≤ B
  band : SignedBand a b
  gauge : Gauge n M E a b e B
  angular : Attains (RatioBand.strip a b) (angularSum n (Cbar M E)) (B^2)
  comp : amount n (gradient M E) ≤ B^2
  clock : Attains (RatioBand.strip a b) (sumSq n (lapse M E)) A
  third : amount n (fun x => W M E x 3) ≤ A
  fourth : amount n (fun x => W M E x 4) ≤ A

namespace Piece

variable {n : ℕ} {X Y : Piece n → Scalar}

def old (q : Piece n) := q.B^2
def new (q : Piece n) := q.A + q.B^3

abbrev Old (X : Piece n → Scalar) := Priced n X old
abbrev Small (X : Piece n → Scalar) := Priced n X new
abbrev UnitSize (X : Piece n → Scalar) := Priced n X (fun _ => 1)

theorem old_nonneg (q : Piece n) : 0 ≤ q.old := sq_nonneg _

theorem old_le (q : Piece n) : q.old ≤ 1 := q.gauge.ray.small

theorem base_le (q : Piece n) : q.B ≤ 1 := by
  have hh := q.gauge.ray.small
  nlinarith

theorem posA (q : Piece n) : 0 ≤ q.A := (amount_nonneg ..).trans q.third

theorem new_ge (q : Piece n) : q.A ≤ q.new :=
  le_add_of_nonneg_right (pow_nonneg q.pos _)

theorem cubic (q : Piece n) : q.B*q.old ≤ q.new := by
  unfold old new
  rw [show q.B*q.B^2 = q.B^3 by ring]
  exact le_add_of_nonneg_left q.posA

theorem quartic (q : Piece n) : q.old*q.old ≤ q.new := by
  have hh : q.old ≤ q.B := by
    unfold old
    nlinarith [q.base_le,q.pos]
  exact (mul_le_mul_of_nonneg_right hh q.old_nonneg).trans q.cubic

theorem unit (h : Old X) : UnitSize X := h.mono old_le

theorem quadratic (hx : Old X) (hy : Old Y) (hn : 6 ≤ n) :
    Small (fun q x => X q x * Y q x) :=
  (hx.mul hy hn).mono quartic

theorem bounded (hx : UnitSize X) (hy : Small Y) (hn : 6 ≤ n) :
    Small (fun q x => X q x * Y q x) :=
  (hx.mul hy hn).mono fun _ => (one_mul _).le

theorem geometric {F : Lorentz → Tetrad → Scalar}
    (hr : ∀ {M E x}, Reserve M E n x → ContDiffAt ℝ n (F M E) x)
    (hc : Control n (fun s : Site n => F s.M s.E) (fun s => s.geom n)) :
    Old (fun q : Piece n => F q.M q.E) := by
  obtain ⟨C,hC,he⟩ := gauge_control hr hc
  exact ⟨fun q _ hv _ hz => hr (q.gauge.ray.reserve (q.band.front hv hz)),
    old_nonneg,C,hC,fun q => he q.band q.gauge.ray⟩

theorem ordinary (t : U1) (n : ℕ)
    (hc : Control n (fun s : Site n => t.value s.M s.E) (fun s => s.geom n)) :
    Old (fun q : Piece n => t.value q.M q.E) :=
  geometric (F:=t.value) (fun h => (t.regular h).of_le (Nat.cast_le.mpr (Nat.le_succ n))) hc

theorem expansion_old (n : ℕ) : Old (fun q : Piece n => expansion q.M q.E) := by
  have ha := geometric (F:=U1.outPart) (n:=n)
    (fun h => (U1.outgoing.deviation_regular h).of_le (Nat.cast_le.mpr (Nat.le_succ n)))
    (out_control n)
  apply ha.congr
  · exact fun q => q.gauge.fields.1.smooth.lower (Nat.le_succ n)
  intro q v hv z hz
  filter_upwards [(q.gauge.front _ (q.band.front hv hz) rfl).front_near] with y h hy
  rw [expansion_value (h hy)]
  simp [U1.outPart,reciprocal,rho,polar,radius,hy]

theorem shear_old (n : ℕ) : Old (fun q : Piece n => shear q.M q.E) :=
  ordinary .shear n (out_shear_control n)

theorem boost_old (n : ℕ) : Old (fun q : Piece n => boostPair q.M q.E) :=
  ordinary .boost n (boost_control n).regular_part

theorem long_old (n : ℕ) : Old (fun q : Piece n => longitudinal q.M q.E) :=
  ordinary .long n (longitudinal_control n)

theorem rotation_old (n : ℕ) : Old (fun q : Piece n => turnRate q.M q.E) := by
  have ha := long_old n
  apply ((ha.sub ha.cnj).scale (-(I/2))).eq
  intro q x
  apply Complex.ext <;> simp [longitudinal,turnRate,liftReal]
  ring

theorem gradient_old (n : ℕ) : Old (fun q : Piece n => gradient q.M q.E) :=
  Priced.by_mass (fun q => q.gauge.fields.2.2.smooth.lower (Nat.le_succ n)) comp

theorem shift_old (n : ℕ) {i : Slot} (hi : Horizontal i) :
    Old (fun q : Piece n => shift q.E i) := by
  apply geometric (F:=fun _ E => shift E i)
  · exact fun h => shift_reg ((h.tetrad 1).of_le (Nat.cast_le.mpr (by omega))) i
  apply (velocity_control n le_rfl 1 i).eq
  intro s x
  rw [shift_velocity s.E hi]
  rfl

theorem screen_unit (n : ℕ) (i : Slot) :
    UnitSize (fun q : Piece n => screenCoord q.E i) := by
  have hh := geometric (n:=n) (F:=fun _ E => coordPart E i)
    (fun h => ((U1.screen i).deviation_regular h).of_le (Nat.cast_le.mpr (Nat.le_succ n)))
    (coord_control n i).regular_part
  apply ((unit hh).add (Priced.fixed n (polar_coord_coeff i))).eq
  intro q x
  exact sub_add_cancel _ _

end Piece
end Vacuum.Geometry.Spin.Spherical.Round.Front
