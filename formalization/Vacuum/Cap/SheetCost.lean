module

public import Vacuum.Cap.SheetAbsorption

/-! The mixed term in the signed comparison involves the extreme of
the second metric and its two screen derivatives, at fixed incoming
label. Its angular majorant is charged once along each ray. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc Round Filter Set MeasureTheory

namespace Face

variable {P : Face} {n : ℕ} {x : Vec} {ε r : ℝ} {L : Line}

def charge (P : Face) (ε : ℝ) := cost P.M P.N P.E P.F ε

def major (P : Face) := Calc.extreme 1 (W P.N P.F)

theorem charge_nonneg (P : Face) (ε : ℝ) (x : Vec) : 0 ≤ P.charge ε x :=
  cost_nonneg ..

theorem charge_expand (P : Face) (ε : ℝ) (x : Vec) :
    P.charge ε x = ε^2*P.curvature x +
      ε^2*(angular P.incoming x + loss x*angular P.outgoing x) +
      P.difference x*(ε^2*envelope (x 0/x 1) + P.major x) := rfl

theorem light (P : Face) (ε : ℝ) (x : Vec) :
    P.curvature x + angular P.incoming x ≤ P.activated ε x :=
  add_le_add (P.exposure_curvature ε x) (le_add_of_nonneg_right (normSq_nonneg _))

theorem Sample.charge_cont (h : P.Sample n x ε) : ContinuousAt (P.charge ε) x := by
  have he := (mag_reg (n:=0) (-(5/6)) h.left.chart.inside h.left.chart.off).continuousAt
  have hw := (mag_reg (n:=0) (-(1/3)) h.left.chart.inside h.left.chart.off).continuousAt
  have hp := (mag_reg (n:=0) (4/3) h.left.chart.inside h.left.chart.off).continuousAt
  have hu : ContDiffAt ℝ (↑(1:ℕ)) (fun y => W P.N P.F y 0) x :=
    (contDiffAt_pi.mp h.right.chart.W_reg 0).of_le (by exact_mod_cast
      (show 1 ≤ n+1 by omega))
  have hj : ContinuousAt P.major x := hp.mul (sumSq_cont hu)
  have ha (f : Scalar) (hf : ContDiffAt ℝ 1 f x) : ContinuousAt (angular f) x := by
    have hc : ContDiffAt ℝ (↑(0+1:ℕ)) f x := by simpa using hf
    rw [← base_angular]
    exact (sumSq_cont (du_reg hc 2)).add (sumSq_cont (du_reg hc 3))
  exact ((continuousAt_const.mul h.curvature_cont).add
    (continuousAt_const.mul ((ha _ (h.entry_reg .Bm)).add
      (hw.mul (ha _ (h.entry_reg .Cbar)))))).add
      (h.gap_cont.mul ((continuousAt_const.mul he).add hj))

theorem Sample.charge_size (h : P.Sample n x ε) (hm : P.major x ≤ r) (hr : 0 ≤ r) :
    P.charge ε x ≤ P.activated ε x + 72 * kernel (x 0) + 4*r := by
  have ha := mul_le_of_le_one_left (P.activated_nonneg ε x) h.tiny
  have hb := mul_le_mul_of_nonneg_left (P.light ε x) (sq_nonneg ε)
  have hh : envelope (x 0/x 1) ≤ 2*kernel (x 0) := h.region.kernel_le
  have ht := mul_le_of_le_one_left (Shell.envelope_nonneg (x 0/x 1)) h.tiny
  have hd := add_le_add (ht.trans hh) hm
  have hg := mul_le_mul hd (h.size.trans (by linarith only [h.tiny] : 4*ε^2 ≤ 4))
    (P.difference_nonneg x) (add_nonneg (mul_nonneg (by norm_num) (kernel_nonneg _)) hr)
  have ho : angular P.outgoing x ≤ 32*loss x :=
    (h.angle_size (j:=.Cbar) (by simp)).trans (mul_le_mul_of_nonneg_left h.clock (by norm_num))
  have hw : loss x^2 ≤ 2*kernel (x 0) := (weak_sq h.region.band).trans hh
  have hu := mul_le_mul_of_nonneg_left ho (loss_pos x)
  have hy := mul_le_of_le_one_left
    (mul_nonneg (loss_pos x) (angular_nonneg P.outgoing x)) h.tiny
  rw [P.charge_expand]
  linarith only [ha,hb,hg,hw,hu,hy]

theorem Along.charge_bound (h : P.Along n ε L) {t : ℝ} (ht : t ∈ L.ray)
    (hm : P.major (L.point t) ≤ r) (hr : 0 ≤ r) :
    P.charge ε (L.point t) ≤ ε^2*P.activated ε (L.point t) +
      (4*ε^2*kernel t + r) * (10^16*L.integrate (P.activated ε)) := by
  have hx := L.annular ht
  have ha := mul_le_mul_of_nonneg_left (P.light ε (L.point t)) (sq_nonneg ε)
  have hh : envelope ((L.point t) 0/(L.point t) 1) ≤ 2*kernel t := hx.kernel_le
  have ht₀ := h.activated_cost.total
  have hd := add_le_add (mul_le_mul_of_nonneg_left hh (sq_nonneg ε)) hm
  have hg := mul_le_mul hd (h.recovered ht) (P.difference_nonneg _)
    (add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (kernel_nonneg _))) hr)
  have hw : loss (L.point t) ≤ 2*kernel t := (weak_env hx.band).trans hh
  have ho := mul_le_mul hw (h.angle ht) (angular_nonneg ..)
    (mul_nonneg (by norm_num) (kernel_nonneg _))
  have hy := mul_le_mul_of_nonneg_left ho (sq_nonneg ε)
  have hj := mul_nonneg (mul_nonneg (sq_nonneg ε) (kernel_nonneg t)) ht₀
  rw [P.charge_expand]
  linarith only [ha,hg,hy,hj]

def chargeRate := 1 + (4*kernelMass+1)*10^16

theorem chargeRate_pos : 0 < chargeRate := by
  have ht := kernelMass_nonneg
  unfold chargeRate
  positivity

theorem Along.charge_budget (h : P.Along n ε L) (hc : L.finite (P.charge ε))
    {F : ℝ → ℝ} (hi : Integrable F) (hp : ∀ t, 0 ≤ F t) (hq : (∫ t, F t) ≤ ε^2)
    (hm : ∀ t ∈ L.ray, P.major (L.point t) ≤ F t) :
    L.integrate (P.charge ε) ≤ chargeRate*ε^2 * L.integrate (P.activated ε) := by
  let G (s : ℝ) := 4*ε^2*kernel s + F s
  have hg : Integrable G := (kernel_finite.const_mul _).add hi
  have hy : ∀ t, 0 ≤ G t :=
    fun t => add_nonneg (mul_nonneg (by positivity) (kernel_nonneg _)) (hp _)
  have hj : (∫ s, G s) ≤ (4*kernelMass+1)*ε^2 := by
    unfold G
    rw [integral_add (kernel_finite.const_mul _) hi,integral_const_mul]
    unfold kernelMass
    linarith only [hq]
  have hw := Integrable.const_mul h.activated_cost.finite (ε^2)
  have hu : L.finite (fun y => P.charge ε y - ε^2*P.activated ε y) := Integrable.sub hc hw
  have ht := mul_nonneg (show (0:ℝ) ≤ 10^16 by norm_num) h.activated_cost.total
  have hb := Line.powered hu hg hy ht
    (fun t ht => sub_le_iff_le_add'.mpr (h.charge_bound ht (hm t ht) (hp t)))
  have he := hb.trans (mul_le_mul_of_nonneg_right hj ht)
  have heq : L.integrate (fun y => P.charge ε y - ε^2*P.activated ε y) =
      L.integrate (P.charge ε) - ε^2*L.integrate (P.activated ε) := by
    apply (integral_sub hc hw).trans
    rw [integral_const_mul]
    rfl
  rw [heq] at he
  unfold chargeRate
  linarith only [he]

end Face

namespace Sheet

open Face

variable {S : Sheet} {P Q : Face} {ε : ℝ} {n : ℕ}

def extremeBound (S : Sheet) (P : Face) (ε : ℝ) : Prop :=
  ∃ F : ℝ → ℝ, Integrable F ∧ (∀ s, 0 ≤ F s) ∧ (∫ s, F s) ≤ ε^2 ∧
    ∀ p ∈ S.domain, P.major (S.position p) ≤ F p.1

theorem Rows.charge (h : S.Rows P n ε) (hk : S.extremeBound P ε) :
    S.finite (P.charge ε) := by
  obtain ⟨F,hi,hp,_,hm⟩ := hk
  have : IsFiniteMeasure (volume.restrict disk) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hf : Integrable (fun p => F p.1) S.measure :=
    (hi.restrict (s:=S.interval)).comp_fst _
  have ha := Integrable.add h.activated (S.finite_kernel.const_mul 72)
  apply (ha.add (hf.const_mul 4)).mono' (h.measurable (fun _ hs => hs.charge_cont))
  filter_upwards [S.included] with p ht
  rw [Function.comp_apply,Real.norm_of_nonneg (P.charge_nonneg _ _)]
  exact (h.sample ht).charge_size (hm p ht) (hp _)

theorem Rows.charge_budget (h : S.Rows P n ε) (hk : S.extremeBound P ε) :
    S.total (P.charge ε) ≤ chargeRate*ε^2 * S.total (P.activated ε) := by
  apply h.by_rays (h.charge hk) h.activated
  intro z hz L hl hc _
  obtain ⟨F,hi,hp,hq,hm⟩ := hk
  exact hl.charge_budget hc hi hp hq (fun t ht => hm (t,z) ⟨ht,hz⟩)

theorem Double.charge_budget (h : S.Double P Q n ε)
    (hp : S.extremeBound P ε) (hq : S.extremeBound Q ε) :
    S.pair (P.charge ε) (Q.charge ε) ≤ chargeRate*ε^2 *
      S.pair (P.activated ε) (Q.activated ε) := by
  unfold pair
  rw [mul_add]
  exact add_le_add (h.north.charge_budget hp) (h.south.charge_budget hq)

theorem signed_recovery :
    ∃ C : ℝ, 0 < C ∧ ∀ S P Q n ε, Double S P Q n ε → C*ε^2 ≤ 1 →
      S.extremeBound P ε → S.extremeBound Q ε →
      S.pair (P.charge ε) (Q.charge ε) ≤ C * ε^2 * S.pair P.curvature Q.curvature ∧
      S.pair (P.activated ε) (Q.activated ε) + S.pair P.gradients Q.gradients +
        S.pair P.penalty Q.penalty ≤ C * S.pair P.curvature Q.curvature := by
  obtain ⟨K,hK,hk⟩ := sheet_recovery
  have hm := chargeRate_pos
  refine ⟨(1+chargeRate)*K,by positivity,?_⟩
  intro S P Q n ε h he hp hq
  have h₁ := add_nonneg (S.total_nonneg _ P.gradients_nonneg)
    (S.total_nonneg _ Q.gradients_nonneg)
  have h₂ := add_nonneg (S.total_nonneg _ P.penalty_nonneg)
    (S.total_nonneg _ Q.penalty_nonneg)
  have hy : 0 ≤ S.pair P.curvature Q.curvature :=
    add_nonneg (S.total_nonneg _ P.curvature_nonneg) (S.total_nonneg _ Q.curvature_nonneg)
  have hw : K ≤ (1+chargeRate)*K := le_mul_of_one_le_left hK.le (by linarith only [hm])
  have hb := hk S P Q n ε h ((mul_le_mul_of_nonneg_right hw (sq_nonneg ε)).trans he)
  refine ⟨?_,hb.trans (mul_le_mul_of_nonneg_right hw hy)⟩
  have hf := (le_add_of_nonneg_right h₁).trans
    ((le_add_of_nonneg_right h₂).trans hb)
  have hg := (h.charge_budget hp hq).trans
    (mul_le_mul_of_nonneg_left hf (by positivity))
  linarith only [hg,mul_nonneg (mul_nonneg hK.le (sq_nonneg ε)) hy]

end Sheet

end Vacuum.Cap.Comparison
