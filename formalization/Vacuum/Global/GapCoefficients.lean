module

public import Vacuum.Global.GapSlots

/-!
# Continuity of the coefficients multiplying gaps

The leading target curvature term involves its covariant derivative,
so only continuity, not differentiability, of this coefficient is used.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace Vacuum.Global.Restart
open Geometry

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Lorentz} {p : Vec} {X A B C Z : Vec → Vec}

theorem D_cont {f : Vec → E} (hf : ContDiffAt ℝ 1 f (X p))
    (hX : ContinuousAt X p) (ha : ContinuousAt A p) :
    ContinuousAt (fun x => D (A x) f (X x)) p :=
  (hf.continuousAt_fderiv one_ne_zero).comp hX |>.clm_apply ha

theorem D_c1 {f : Vec → E} (hf : ContDiffAt ℝ 2 f (X p))
    (hX : ContDiffAt ℝ 1 X p) (ha : ContDiffAt ℝ 1 A p) :
    ContDiffAt ℝ 1 (fun x => D (A x) f (X x)) p :=
  ((hf.fderiv_right (m := 1) (by norm_num)).comp p hX).clm_apply ha

theorem R_slots (hx : X p ∈ M.domain) (hr : ContDiffAt ℝ 3 M.g (X p))
    (hX : ContDiffAt ℝ 1 X p) (ha : ContDiffAt ℝ 1 A p)
    (hb : ContDiffAt ℝ 1 B p) (hd : ContDiffAt ℝ 1 Z p) :
    ContDiffAt ℝ 1 (fun y => M.R (X y) (A y) (B y) (Z y)) p := by
  have h := M.Γ_c2 hx hr
  have hg := (M.Γ_c1 hx).comp p hX
  exact ((((D_c1 h hX ha).clm_apply hb).clm_apply hd).sub
    (((D_c1 h hX hb).clm_apply ha).clm_apply hd) |>.add
    ((hg.clm_apply ha).clm_apply ((hg.clm_apply hb).clm_apply hd))).sub
    ((hg.clm_apply hb).clm_apply ((hg.clm_apply ha).clm_apply hd))

theorem second_cont (hx : X p ∈ M.domain) (hr : ContDiffAt ℝ 3 M.g (X p)) (v : Vec)
    (hX : ContinuousAt X p) (ha : ContinuousAt A p)
    (hb : ContinuousAt B p) (hd : ContinuousAt Z p) :
    ContinuousAt (fun x => D v (fun y => D (A x) M.Γ y (B x) (Z x)) (X x)) p := by
  have h := M.Γ_c2 hx hr
  have hv : ContDiffAt ℝ 1 (D v M.Γ) (X p) := D_regular v h (by norm_num)
  apply (((D_cont hv hX ha).clm_apply hb).clm_apply hd).congr_of_eventuallyEq
  filter_upwards [hX.tendsto.eventually (M.isOpen.eventually_mem hx),
    hX.tendsto.eventually (hr.eventually (by norm_num))] with x hu hu'
  rw [M.D2Γ_swap hu hu',D_apply₂_const _ (D_diff v (M.Γ_c2 hu hu'))]

theorem dR_cont (hx : X p ∈ M.domain) (hr : ContDiffAt ℝ 3 M.g (X p)) (v : Vec)
    (hX : ContinuousAt X p) (ha : ContinuousAt A p)
    (hb : ContinuousAt B p) (hd : ContinuousAt Z p) :
    ContinuousAt (fun x => D v (fun y => M.R y (A x) (B x) (Z x)) (X x)) p := by
  have h₁ := second_cont hx hr v hX ha hb hd
  have h₂ := second_cont hx hr v hX hb ha hd
  have hg := (M.Γ_diff hx).continuousAt.comp hX
  have he := (D_diff v (M.Γ_c2 hx hr)).continuousAt.comp hX
  have coeff {P Q : Vec → Vec} (hP : ContinuousAt P p) (hQ : ContinuousAt Q p) :=
    ((he.clm_apply hP).clm_apply ((hg.clm_apply hQ).clm_apply hd)).add
      ((hg.clm_apply hP).clm_apply ((he.clm_apply hQ).clm_apply hd))
  apply (((h₁.sub h₂).add (coeff ha hb)).sub (coeff hb ha)).congr_of_eventuallyEq
  filter_upwards [hX.tendsto.eventually (M.isOpen.eventually_mem hx),
    hX.tendsto.eventually (hr.eventually (by norm_num))] with x hu hu'
  exact M.D_R hu hu' v _ _ _

theorem nablaR_cont (hx : X p ∈ M.domain) (hr : ContDiffAt ℝ 3 M.g (X p)) (v : Vec)
    (hX : ContDiffAt ℝ 1 X p) (ha : ContDiffAt ℝ 1 A p)
    (hb : ContDiffAt ℝ 1 B p) (hd : ContDiffAt ℝ 1 Z p) :
    ContinuousAt (fun x => M.nablaR (X x) v (A x) (B x) (Z x)) p := by
  have hv := ((M.Γ_c1 hx).comp p hX).clm_apply (contDiffAt_const (c := v))
  have h₀ := dR_cont hx hr v hX.continuousAt ha.continuousAt hb.continuousAt hd.continuousAt
  have h₁ := hv.clm_apply (R_slots hx hr hX ha hb hd)
  have h₂ := R_slots hx hr hX (hv.clm_apply ha) hb hd
  have h₃ := R_slots hx hr hX ha (hv.clm_apply hb) hd
  have h₄ := R_slots hx hr hX ha hb (hv.clm_apply hd)
  exact (((h₀.add h₁.continuousAt).sub h₂.continuousAt).sub h₃.continuousAt).sub h₄.continuousAt

end Vacuum.Global.Restart
