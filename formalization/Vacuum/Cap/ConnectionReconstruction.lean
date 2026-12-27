module

public import Vacuum.Cap.SpinRecovery

/-! Recover all scaled Newman--Penrose entries from the real
longitudinal connection, screen spin and transported optical shapes. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison.Face

open Geometry Spin Shell Complex Spherical Calc Round
open scoped ComplexConjugate

variable {P : Face} {x : Vec} {n : ℕ} {ε t : ℝ} {L : Line}

theorem longitudinal_entry (P : Face) (x : Vec) : 2*P.entry .AL x = conj (P.long x) := by
  apply Complex.ext <;>
    simp [entry,connectionField,Entry.extract,deviations,Spin.coeff,Coefficients.A,long,
      longitudinal,Spin.boost,rot] <;> ring

theorem angular_entry (P : Face) (x : Vec) :
    2*P.entry .Am x = P.boost x + conj (P.screen x) ∧
    2*P.entry .Abar x = conj (P.boost x) - P.screen x := by
  constructor <;> apply Complex.ext <;>
    simp [entry,connectionField,Entry.extract,deviations,onM,onBarM,Spin.coeff,
      Coefficients.A,boost,boostPair,Spin.boost,screen,screenSpin,rot] <;> ring

def scaledGap (P : Face) (j : Entry) (x : Vec) :=
  normSq (scaledField P.M P.E j x - scaledField P.N P.F j x)

theorem scaledGap_eq (P : Face) (hx : Annular x) (j : Entry) :
    P.scaledGap j x = mag (j.exponent+j.exponent) x * normSq (P.entry j x) := by
  rw [scaledGap,scaledField,scaledField,← mul_sub,normSq_mul,Calc.radial,normSq_ofReal,
    ← mag_add hx]
  rfl

theorem scaledGap_flat (P : Face) (hx : Annular x) (j : Entry) (hj : j.exponent = 0) :
    P.scaledGap j x = normSq (P.entry j x) := by
  rw [P.scaledGap_eq hx j,hj,zero_add,mag_zero,one_mul]

theorem scaledGap_weak (P : Face) (hx : Annular x) (j : Entry)
    (hj : j.exponent = 1/6) :
    P.scaledGap j x = mag (1/3) x * normSq (P.entry j x) := by
  rw [P.scaledGap_eq hx j,hj,show (1/6:ℝ)+1/6=1/3 by norm_num]

theorem scaledGap_transverse (P : Face) (hx : Annular x) :
    P.scaledGap .CL x = mag (-(3/2)) x * normSq (P.entry .CL x) := by
  rw [P.scaledGap_eq hx .CL]
  norm_num [Entry.exponent]

namespace Along

variable (h : P.Along n ε L)
include h

theorem connection (ht : t ∈ L.ray) (j : Entry) :
    P.scaledGap j (L.point t) ≤ 10^14 * L.integrate (P.activated ε) := by
  have hx := L.annular ht
  have ha := h.activated_cost.total
  have hb := h.cost_order
  cases j with
  | AL =>
    rw [P.scaledGap_flat hx .AL rfl]
    have he := congrArg normSq (P.longitudinal_entry (L.point t))
    rw [norm_two_mul,normSq_conj] at he
    linarith only [he,h.longitudinal ht,ha,hb]
  | Am =>
    rw [P.scaledGap_flat hx .Am rfl]
    have he := norm_add (P.boost (L.point t)) (conj (P.screen (L.point t)))
    rw [← (P.angular_entry _).1,norm_two_mul,normSq_conj] at he
    linarith only [he,h.spin ht,h.boost ht,ha,hb]
  | Abar =>
    rw [P.scaledGap_flat hx .Abar rfl]
    have he := norm_sub (conj (P.boost (L.point t))) (P.screen (L.point t))
    rw [← (P.angular_entry _).2,norm_two_mul,normSq_conj] at he
    linarith only [he,h.spin ht,h.boost ht,ha,hb]
  | BL =>
    rw [P.scaledGap_flat hx .BL rfl]
    have he := h.boost ht
    rw [(h.samples t ht).boost_germ.eq_of_nhds,normSq_neg] at he
    linarith only [he,ha,hb]
  | CL =>
    rw [P.scaledGap_transverse hx]
    linarith only [h.transverse ht,ha,hb]
  | Bm =>
    rw [P.scaledGap_weak hx .Bm rfl]
    have hw : mag (1/3) (L.point t) ≤ t^(1/3:ℝ) := by
      change |t/L.v|^(1/3:ℝ) ≤ _
      rw [abs_of_pos (div_pos ht.1 (zero_lt_one.trans_le L.scale.1))]
      exact Real.rpow_le_rpow (div_nonneg ht.1.le (zero_le_one.trans L.scale.1))
        (div_le_self ht.1.le L.scale.1) (by norm_num)
    change _ * normSq (P.incoming (L.point t)) ≤ _
    apply (mul_le_mul_of_nonneg_right hw (normSq_nonneg _)).trans
    linarith only [h.averaged ht,ha]
  | Bbar =>
    rw [P.scaledGap_weak hx .Bbar rfl,← (h.samples t ht).traceN_germ.eq_of_nhds]
    have hw := mag_anti hx (by norm_num : (0:ℝ) ≤ 1/3)
    rw [mag_zero] at hw
    apply (mul_le_of_le_one_left (normSq_nonneg _) hw).trans
    linarith only [h.trace ht,ha,hb]
  | Cm =>
    rw [P.scaledGap_flat hx .Cm rfl,← Sample.traceL_entry]
    linarith only [h.scalar ht,ha]
  | Cbar =>
    rw [P.scaledGap_flat hx .Cbar rfl]
    change normSq (P.outgoing (L.point t)) ≤ _
    linarith only [h.outgoing ht,ha]

end Along

theorem Along.recovered (h : P.Along n ε L) (ht : t ∈ L.ray) :
    P.difference (L.point t) ≤ 10^16 * L.integrate (P.activated ε) := by
  have ha := Finset.sum_le_sum (s := Finset.univ)
    (fun j (_ : j ∈ Finset.univ) => h.connection ht j)
  have hb := Finset.sum_le_sum (s := Finset.univ)
    (fun p : Slot × Slot => fun (_ : p ∈ Finset.univ) => h.all_velocity ht p.1 p.2)
  apply (add_le_add ha hb).trans
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show Fintype.card Entry = 9 by decide,show Fintype.card (Slot × Slot) = 16 by decide]
  norm_num
  linarith only [h.activated_cost.total]

end Vacuum.Cap.Comparison.Face
