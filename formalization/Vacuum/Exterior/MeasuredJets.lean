module

public import Vacuum.Exterior.LieJets

/-!
Angular jets of the physical fields on the approaching sections
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Incoming
open Vacuum.Instability

open Latitude.Slice
abbrev below : Filter ℝ := 𝓝[<] 0
def still (y : Label) (_ : ℝ) := y

theorem toward : Tendsto (fun v : ℝ => v) below (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem close : ∀ᶠ v in below, v ∈ Ioo (-(1:ℝ)/2) 0 :=
  Ioo_mem_nhdsLT (by norm_num)

theorem within : ∀ᶠ v in below, v ∈ Ioo (-1:ℝ) 0 :=
  Ioo_mem_nhdsLT (by norm_num)

theorem weak_power {q : ℝ} (hq : 0 < q) (C : ℝ) :
    Tendsto (fun v => C * (-v)^q) below (𝓝 0) := by
  have h := (Real.continuous_rpow_const hq.le).continuousAt.tendsto.comp toward.neg
  simpa only [Function.comp_def,neg_zero,Real.zero_rpow hq.ne',mul_zero] using!
    (tendsto_const_nhds (x := C)).mul h

variable {I : InteriorInput} {ε p m : ℝ} {n : ℕ} {j : Bool} {y : Label}

theorem raw_control (h : I.classicallyVacuum) (hi : I.incoming n p ε m) (j : Bool) :
    control below (I.g (pole j)) n := by
  have hc := control_g h hi j
  have he (v : ℝ) :
      I.g (pole j) v = I.metricError (pole j) v + (1+v)^2 • Instability.round := by
    ext z
    simp [InteriorInput.metricError]
  constructor
  · filter_upwards [hc.1] with v hv
    rw [he]
    exact hv.add ((round_smooth n).const_smul ((1+v)^2))
  intro K hk
  obtain ⟨C,hcK⟩ := hc.2 K hk
  obtain ⟨B,hb,hB⟩ := Change.bounded (n := n) hk (fun z _ => (round_smooth _).contDiffAt (x := z))
  refine ⟨C+B,?_⟩
  filter_upwards [hc.1,hcK,close] with v hv hC ht
  intro k hk' x hx
  have hs : ContDiffAt ℝ k (I.metricError (pole j) v) x := hv.contDiffAt.of_le
    (by exact_mod_cast hk')
  have hl : ContDiffAt ℝ k Instability.round x := (round_smooth _).contDiffAt
  have hh : ContDiffAt ℝ k ((1+v)^2 • Instability.round) x := hl.const_smul ((1+v)^2)
  rw [he,iteratedFDeriv_add_apply hs hh,iteratedFDeriv_const_smul_apply hl]
  apply (norm_add_le _ _).trans
  rw [norm_smul]
  have ht' : ‖(1+v)^2‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [ht.1,ht.2]
  exact add_le_add (hC _ hk' _ hx) ((mul_le_of_le_one_left (norm_nonneg _) ht').trans
    (hB _ hk' _ hx))

theorem metric_limit (h : I.classicallyVacuum) (hi : I.incoming 3 p ε m)
    (j : Bool) (y : Label) :
    First below (still y) y (I.g (pole j)) (I.trace.g (pole j)) :=
  First.measured (n := 1) (raw_control h hi j) (fun z => (h.2.2.2 _ z).1) tendsto_const_nhds

theorem shift_limit (h : I.classicallyVacuum) (hi : I.incoming 3 p ε m)
    (j : Bool) (y : Label) :
    First below (still y) y (I.b (pole j)) (I.trace.b (pole j)) :=
  First.measured (n := 1) (control_b h hi j) (fun z => (h.2.2.2 _ z).2) tendsto_const_nhds


theorem lie_limit (h : I.classicallyVacuum) (hi : I.incoming 3 p ε m)
    (j : Bool) (y : Label) :
    First below (still y) y
      (fun v => Angular.lie (I.b (pole j) v) (I.g (pole j) v))
      (Angular.lie (I.trace.b (pole j)) (I.trace.g (pole j))) := by
  have hg := raw_control h hi j
  have hb := control_b h hi j
  have ht := Latitude.Slice.trace (n := 2) h hi j
  exact (metric_limit h hi j y).lie (shift_limit h hi j y)
    (First.gradient (n := 0) hg (fun z => (h.2.2.2 _ z).1) tendsto_const_nhds)
    (First.gradient (n := 0) hb (fun z => (h.2.2.2 _ z).2) tendsto_const_nhds)
    (ht.1.contDiffAt.of_le (by norm_num))
    (hg.1.mono fun _ h' => h'.contDiffAt.of_le (by norm_num))
    (ht.2.2.1.contDiffAt.of_le (by norm_num))
    (hb.1.mono fun _ h' => h'.contDiffAt.of_le (by norm_num))

theorem small_jet {q : ℝ} {f : ℝ → Angular.Two}
    (hn : 1 ≤ n) (hq : -1 < q) (hy : y ∈ disk)
    (hf : ∀ᶠ v in below, cn n (m * (-v)^q) (f v)) :
    First below (still y) y (fun v z => v • f v z) (fun _ => 0) := by
  have he : ∀ᶠ v in below, DifferentiableAt ℝ (f v) y :=
    hf.mono fun _ hv => (hv _ hy).1.differentiableAt (by exact_mod_cast Nat.ne_of_gt hn)
  have hlim := weak_power (q := 1+q) (by linarith) m
  have hb : ∀ᶠ v in below,
      ‖v • f v y‖ ≤ m * (-v)^(1+q) ∧ ‖v • fderiv ℝ (f v) y‖ ≤ m * (-v)^(1+q) := by
    filter_upwards [hf,within] with v hv ht
    have ha := (hv _ hy).2 0 (Nat.zero_le _)
    have hh := (hv _ hy).2 1 hn
    rw [norm_iteratedFDeriv_zero] at ha
    rw [norm_iteratedFDeriv_one] at hh
    have hp := neg_pos.mpr ht.2
    rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_neg ht.2,Real.rpow_add hp,Real.rpow_one,
      mul_left_comm]
    exact ⟨mul_le_mul_of_nonneg_left ha hp.le,mul_le_mul_of_nonneg_left hh hp.le⟩
  refine ⟨differentiableAt_const _,he.mono (fun v hv => hv.const_smul v),?_,?_⟩
  · exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hb.mono fun _ hv => hv.1) hlim)
  simp only [fderiv_fun_const]
  have ht : Tendsto (fun v => v • fderiv ℝ (f v) y) below (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hb.mono fun _ hv => hv.2) hlim)
  exact ht.congr' (he.mono fun v hv => (fderiv_const_smul hv v).symm)

end Incoming
end Vacuum.Exterior
