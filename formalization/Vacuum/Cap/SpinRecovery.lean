module

public import Vacuum.Cap.SingularPrimitive

/-! Transport of the screen rotation. Its nonzero polar part is
bounded on both unit squares and multiplies the incoming shapes. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison.Face

open Geometry Spin Shell Complex Spherical Calc Round
open scoped ComplexConjugate

variable {P : Face} {n : ℕ} {ε : ℝ} {x : Vec}

theorem Sample.spin_law (h : P.Sample n x ε) :
    rate 1 P.screen x = conj (P.wave 1 x) -
      change (connectionField P.M P.E .Bbar) (connectionField P.N P.F .Bbar)
        (spinPart P.M P.E) (spinPart P.N P.F) x +
      change (fun y => conj (Bm P.M P.E y)) (fun y => conj (Bm P.N P.F y))
        (fun y => conj (spinPart P.M P.E y)) (fun y => conj (spinPart P.N P.F y)) x -
      P.traceN x * polarSpin x + conj (P.incoming x * polarSpin x) := by
  have hd : normal P.screen x = D (P.E 0 x) (screenSpin P.M P.E) x -
      D (P.F 0 x) (screenSpin P.N P.F) x := by
    rw [h.here.N_left,h.here.N_right]
    exact D_sub _ (screenSpin_diff h.here.left) (screenSpin_diff h.here.right)
  rw [rate,hd,N_spin h.here.left h.here.vacuum_left,N_spin h.here.right h.here.vacuum_right,
    trace_entry h.here.left,trace_entry h.here.right,h.traceN_germ.eq_of_nhds]
  simp only [change,wave,Face.screen,entry,incoming,spinPart,Pi.sub_apply,map_sub,map_mul]
  ring

theorem Sample.spin_rate (h : P.Sample n x ε) (hz : angles x ∈ disk) :
    normSq (rate 1 P.screen x) ≤
      512 * (P.activated ε x + normSq (P.traceN x)) := by
  have ha := (h.linear .Bbar).by_multiple h.spin_multiple h.region
  have hb : P.Linear ε x (Bm P.M P.E) (Bm P.N P.F) := h.linear .Bm
  have hc := hb.conj.by_multiple h.spin_multiple.conjugate h.region
  have hd := (P.wave_one x).trans (P.exposure_curvature ε x)
  have hh : normSq (P.incoming x) ≤ P.activated ε x :=
    (le_add_of_nonneg_left (angular_nonneg ..)).trans (P.activated_incoming _ _)
  have ht := mul_le_mul_of_nonneg_left (flat_spin h.region hz) (normSq_nonneg (P.traceN x))
  have hv := mul_le_mul hh (flat_spin h.region hz) (normSq_nonneg _) (P.activated_nonneg ..)
  have hs (a b c d e : ℂ) :
      normSq (a-b+c-d+e) ≤ 8*(normSq a+normSq b+normSq c+normSq d+normSq e) := by
    simpa only [sub_eq_add_neg,normSq_neg] using norm_five a (-b) c d e
  rw [h.spin_law]
  apply (hs _ _ _ _ _).trans
  rw [normSq_conj,normSq_mul,normSq_conj,normSq_mul]
  linarith only [ha,hc,hd,ht,hv,P.activated_le ε x,P.activated_nonneg ε x,
    normSq_nonneg (P.traceN x)]

theorem Along.spin {L : Line} {t : ℝ} (h : P.Along n ε L) (ht : t ∈ L.ray) :
    normSq (P.screen (L.point t)) ≤ 10^13 * L.integrate (P.activated ε) := by
  let a := 16384*16 * L.integrate (P.exposure ε)
  have ha : 0 ≤ a := mul_nonneg (by norm_num) h.exposure_cost.total
  have hh := h.activated_cost.plus_constant ha
  have he (s : ℝ) (hs : s ∈ L.ray) :
      normSq (rate 1 P.screen (L.point s)) ≤ 512*(P.activated ε (L.point s) + a) :=
    ((h.samples s hs).spin_rate (L.at_angle s)).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (h.trace hs) _) (by norm_num))
  have hu := hh.solve_plain first_factor (f:=P.screen) (fun s hs => (h.samples s hs).screen_regular)
    h.seam.spin (by norm_num) he ht
  have hd := h.activated_cost.add_constant ha
  unfold a at hu hd
  linarith only [hu,hd,h.cost_order,h.activated_cost.total]

end Vacuum.Cap.Comparison.Face
