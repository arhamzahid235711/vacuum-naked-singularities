module

public import Vacuum.Cap.OutgoingLaws
public import Vacuum.Cap.IncomingRecovery

/-! The outgoing trace and shear after the incoming Codazzi gain.
Each normal rate has only the already estimated incoming fields
outside the small quadratic terms. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison.Face.Sample

open Geometry Spin Shell Complex Spherical Calc Round Filter
open scoped Topology ComplexConjugate

variable {P : Face} {n : ℕ} {ε : ℝ} {x : Vec}

private theorem three (a b c : ℂ) :
    normSq (-a-b-c) ≤ 4*(normSq a+normSq b+normSq c) := by
  simpa only [sub_eq_add_neg,normSq_neg] using norm_three (-a) (-b) c

variable (h : P.Sample n x ε)
include h

theorem traceProduct_bound (j : Entry) :
    normSq (P.traceProduct j x) ≤ 4 * P.exposure ε x :=
  (h.linear .Bbar).conj.product (h.linear j) h.region

theorem shearProduct_bound :
    normSq (P.shearProduct x) ≤ 4 * P.exposure ε x :=
  (h.linear .Bm).conj.product (h.linear .Cm) h.region

theorem shape_rate :
    normSq (rate 1 P.outgoing x) ≤ 48 * P.activated ε x := by
  rw [h.here.shape_law]
  apply (three _ _ _).trans
  rw [normSq_mul,normSq_conj]
  have hm : normSq (P.incoming x) ≤ P.activated ε x :=
    (le_add_of_nonneg_left (angular_nonneg ..)).trans (P.activated_incoming _ _)
  have hr := mul_le_mul (radius_bounds h.region).1 hm (normSq_nonneg _) (by norm_num)
  linarith only [hr,h.traceProduct_bound .Cbar,h.shearProduct_bound,P.activated_le ε x]

theorem scalar_rate :
    normSq (rate 1 P.traceL x) ≤
      64 * (P.exposure ε x + normSq (P.traceN x)) := by
  have ht := h.traceProduct_bound .Cm
  have hb : P.Linear ε x (Bm P.M P.E) (Bm P.N P.F) := h.linear .Bm
  have hc : P.Linear ε x (Cbar P.M P.E) (Cbar P.N P.F) := h.linear .Cbar
  have hw := (P.wave_late h.region (j:=2) (by decide)).trans (P.exposure_curvature ε x)
  have hf := mul_le_mul_of_nonneg_right (radius_bounds h.region).1 (normSq_nonneg (P.traceN x))
  have hs (a b c d : ℂ) : normSq (a-b-c-d) ≤ 4*(normSq a+normSq b+normSq c+normSq d) := by
    simpa only [sub_eq_add_neg,normSq_neg] using norm_four a b (-c) d
  rw [h.here.scalar_law]
  apply (hs _ _ _ _).trans
  rw [normSq_mul,normSq_conj]
  linarith only [ht,hb.product hc h.region,hw,hf,P.exposure_nonneg ε x,
    normSq_nonneg (P.traceN x)]

theorem shape_angle {i : Slot} (hi : Horizontal i) :
    normSq (rate 1 (D (axis i) P.outgoing) x) ≤
      336 * (loss x * P.activated ε x) := by
  have ht := (h.term .Bbar (.inl rfl)).conjugate
  have hb : P.Term ε x (Bm P.M P.E) (Bm P.N P.F) := h.term .Bm (by simp)
  have hc := h.term .Cbar (by simp)
  have hl := h.term .Cm (by simp)
  have hT : DifferentiableAt ℝ (P.traceProduct .Cbar) x := ht.change_diff hc
  have hB : DifferentiableAt ℝ P.shearProduct x := hb.conjugate.change_diff hl
  have hd : DifferentiableAt ℝ P.incoming x := hb.df.sub hb.dg
  have he : rate 1 P.outgoing =ᶠ[𝓝 x]
      fun y => -P.traceProduct .Cbar y - P.shearProduct y - rho y * conj (P.incoming y) :=
    h.near.mono fun _ hy => hy.shape_law
  have hm := rho_coeff.diff h.left.chart.inside
  have hρ : D (axis i) rho x = 0 := by
    rcases hi with rfl|rfl
    · exact radius_angle h.region (i:=2) (.inl rfl)
    · exact radius_angle h.region (i:=3) (.inr rfl)
  have hp : D (axis i) (fun y => -P.traceProduct .Cbar y) x =
      -D (axis i) (P.traceProduct .Cbar) x := by simp [D]
  rw [rate_angular (show ContDiffAt ℝ 2 P.outgoing x from h.entry_two .Cbar) h.region hi,D_congr he,
    D_sub _ (hT.fun_neg.fun_sub hB) (hm.fun_mul (cnj_diff hd)),D_sub _ hT.fun_neg hB,hp,
    D_product hm (cnj_diff hd),D_cnj hd,hρ,zero_mul,zero_add]
  apply (three _ _ _).trans
  rw [normSq_mul,normSq_conj]
  have ha : normSq (D (axis i) P.incoming x) ≤ angular P.incoming x := by
    rcases hi with rfl|rfl
    · exact le_add_of_nonneg_right (normSq_nonneg _)
    · exact le_add_of_nonneg_left (normSq_nonneg _)
  have hz := ha.trans ((le_add_of_nonneg_right (normSq_nonneg (P.incoming x))).trans
    (P.activated_incoming ε x))
  have hv := mul_le_mul (radius_bounds h.region).1 hz (normSq_nonneg _) (by norm_num)
  have ha' := mul_le_mul_of_nonneg_left (P.activated_le ε x) (loss_pos x)
  have hg := le_mul_of_one_le_left (P.activated_nonneg ε x) (loss_large h.region)
  unfold traceProduct shearProduct
  linarith only [ht.derivative hc hi h.region,hb.conjugate.derivative hl hi h.region,hv,ha',hg]

end Vacuum.Cap.Comparison.Face.Sample
