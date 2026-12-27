module

public import Vacuum.Cap.ShiftProducts

/-! Normal equation for the actual coordinates of the moving screen.
In the divided shift estimate the cancellation of its flat value
leaves only an already recovered boost in the leading source. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc Round Filter
open scoped ComplexConjugate

variable {x : Vec} {ε : ℝ}

theorem flat_screen (hx : Annular x) (hz : angles x ∈ disk) (j : Slot) :
    normSq (screenCoord field j x) ≤ 16 := by
  have ha : -1 ≤ x 2 := hz.1 0
  have hb : x 2 ≤ 1 := hz.2 0
  have hc : -1 ≤ x 3 := hz.1 1
  have hd : x 3 ≤ 1 := hz.2 1
  have hf : 0 ≤ factor x ∧ factor x ≤ 2 := by
    unfold factor
    constructor <;> nlinarith [sq_nonneg (x 2),sq_nonneg (x 3)]
  have hr := radius_pos hx.inside.1
  have hm := (div_le_iff₀ hx.inside.2).mp hx.band.upper
  have hu : speed x ≤ 4 := by
    rw [speed,div_le_iff₀ hr]
    unfold radius
    linarith [hf.2,hx.scale.1]
  have hs : 0 ≤ speed x := div_nonneg hf.1 hr.le
  fin_cases j <;> simp [screenCoord,field,normSq_apply] <;> nlinarith

theorem flat_spin (hx : Annular x) (hz : angles x ∈ disk) :
    normSq (polarSpin x) ≤ 8 := by
  have ha : -1 ≤ x 2 := hz.1 0
  have hb : x 2 ≤ 1 := hz.2 0
  have hc : -1 ≤ x 3 := hz.1 1
  have hd : x 3 ≤ 1 := hz.2 1
  have he : x 2 ^ 2 + x 3 ^ 2 ≤ 2 := by nlinarith
  have hh := mul_le_mul he (radius_bounds hx).1 (normSq_nonneg _) (by norm_num)
  simp only [normSq_ofReal,rho,polar] at hh
  simp only [polarSpin,polar,normSq_apply]
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

namespace Face.Sample

variable {P : Face} {n : ℕ} (h : P.Sample n x ε)
include h

theorem coord_law (j : Slot) :
    rate 1 (P.coordinate j) x = -P.boost x * ↑(axis 0 j) -
      change (connectionField P.M P.E .Bbar) (connectionField P.N P.F .Bbar)
        (coordPart P.E j) (coordPart P.F j) x -
      change (Bm P.M P.E) (Bm P.N P.F)
        (fun y => conj (coordPart P.E j y)) (fun y => conj (coordPart P.F j y)) x -
      P.traceN x * screenCoord field j x - P.incoming x * conj (screenCoord field j x) := by
  rw [h.traceN_germ.eq_of_nhds]
  have hd : normal (P.coordinate j) x = D (axis 0) (screenCoord P.E j) x -
      D (axis 0) (screenCoord P.F j) x :=
    D_sub _ (screen_diff h.here.left j) (screen_diff h.here.right j)
  rw [rate,hd,N_screen h.here.left h.left.chart.fixed,N_screen h.here.right h.right.chart.fixed,
    trace_entry h.here.left,trace_entry h.here.right]
  simp only [change,entry,coordinate,coordPart,boost,incoming,Pi.sub_apply,map_sub]
  ring

theorem divided_rate :
    normSq (rate 1 (P.coordinate 0) x) ≤
      64 * (normSq (P.boost x) + x 0 ^ 2 * P.exposure ε x) := by
  have ht := h.linear .Bbar
  have hb : P.Linear ε x (Bm P.M P.E) (Bm P.N P.F) := h.linear .Bm
  have hf : screenCoord field 0 x = 0 := by
    apply Complex.ext <;> simp [screenCoord,field]
  rw [h.coord_law,hf,map_zero,mul_zero,mul_zero,sub_zero,sub_zero,
    show axis 0 0 = 1 by simp,ofReal_one,mul_one]
  have ha := ht.by_multiple (h.coord_multiple 0) h.region
  have hc := hb.by_multiple (h.coord_multiple 0).conjugate h.region
  simp only [componentWeight,ite_true] at ha hc
  apply (norm_sub _ _).trans
  have hd := norm_sub (-P.boost x)
    (change (connectionField P.M P.E .Bbar) (connectionField P.N P.F .Bbar)
      (coordPart P.E 0) (coordPart P.F 0) x)
  rw [normSq_neg] at hd
  linarith only [ha,hc,hd,normSq_nonneg (P.boost x),
    mul_nonneg (sq_nonneg (x 0)) (P.exposure_nonneg ε x)]

theorem angular_rate (hz : angles x ∈ disk) {j : Slot} (hj : j ≠ 0) :
    normSq (rate 1 (P.coordinate j) x) ≤
      256 * (P.activated ε x + normSq (P.traceN x)) := by
  have ht := h.linear .Bbar
  have hb : P.Linear ε x (Bm P.M P.E) (Bm P.N P.F) := h.linear .Bm
  have ha := ht.by_multiple (h.coord_multiple j) h.region
  have hc := hb.by_multiple (h.coord_multiple j).conjugate h.region
  simp only [componentWeight,hj,ite_false] at ha hc
  have hy : axis 0 j = 0 := by fin_cases j <;> simp_all only [ne_eq,axis] <;> simp_all
  rw [h.coord_law,hy,ofReal_zero,mul_zero,zero_sub]
  have hg (a b c d : ℂ) : normSq (-a-b-c-d) ≤ 4*(normSq a+normSq b+normSq c+normSq d) := by
    rw [show -a-b-c-d=(-a)-b+(-c)-d by ring]
    simpa only [normSq_neg] using norm_four (-a) b (-c) d
  apply (hg _ _ _ _).trans
  rw [normSq_mul,normSq_mul,normSq_conj]
  have hv := flat_screen h.region hz j
  have hw : normSq (P.incoming x) ≤ P.activated ε x :=
    (le_add_of_nonneg_left (angular_nonneg P.incoming x)).trans (P.activated_incoming _ _)
  linarith only [ha,hc,P.activated_le ε x,P.activated_nonneg ε x,
    normSq_nonneg (P.traceN x),hw,mul_le_mul_of_nonneg_left hv (normSq_nonneg (P.traceN x)),
    mul_le_mul_of_nonneg_left hv (normSq_nonneg (P.incoming x))]

end Face.Sample
end Vacuum.Cap.Comparison
