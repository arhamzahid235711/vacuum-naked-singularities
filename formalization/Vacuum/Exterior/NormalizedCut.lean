module

public import Vacuum.Exterior.ScalarAtlas
public import Vacuum.Exterior.TwistCurl

/-!
Uniform rescaling of the metric and shift in both physical labels
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Latitude
open Axial Fixed Meridian Rotation
open Vacuum.Instability

variable {O : Orders}

structure Sample (J : Options O) (i : Prescription) (C : ℝ) where
  e : ℝ
  pos : 0 < e
  I : InteriorInput
  F : Sky ≃ₜ Sky
  input : J.supplied i I F C e

namespace Sample
open Latitude.Slice Incoming
variable {J : Options O} {i : Prescription} {C : ℝ}
variable (a : Sample J i C)

def ε := J.S.d*a.e
def k := a.ε⁻¹ * a.I.κ
def g (j : Bool) := a.I.trace.g (pole j)
def B (j : Bool) := a.ε⁻¹ • a.I.trace.b (pole j)
def H (j : Bool) := a.ε⁻¹ • (a.g j - Instability.round)

theorem positive : 0 < a.ε := mul_pos J.S.amplitude.1 a.pos

theorem metric (j : Bool) : a.g j = Instability.round + a.ε • a.H j := by
  rw [H,smul_inv_smul₀ a.positive.ne',add_sub_cancel]
theorem shift (j : Bool) : a.I.trace.b (pole j) = a.ε • a.B j := by
  rw [B,smul_inv_smul₀ a.positive.ne']
theorem lapse : a.I.κ = a.ε*a.k := by
  rw [k,← mul_assoc,mul_inv_cancel₀ a.positive.ne',one_mul]

theorem basic : a.I.classicallyVacuum ∧ |a.k| ≤ C := by
  obtain ⟨_,_,h⟩ := a.input.1
  refine ⟨h.1,?_⟩
  rw [k,abs_mul,abs_inv,abs_of_pos a.positive,inv_mul_le_iff₀ a.positive,mul_comm]
  exact h.2.2.1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem scale {x : ℝ} {n m : ℕ} {f : Label → E} (hx : 0 < x) (hm : m ≤ n)
    (h : cn n (C*x) f) : cn m C (x⁻¹ • f) := by
  intro y hy
  have hd := (h y hy).1
  refine ⟨(hd.of_le (by exact_mod_cast hm)).const_smul _,fun k hk => ?_⟩
  have hd' : ContDiffAt ℝ k f y := hd.of_le (by exact_mod_cast hk.trans hm)
  rw [iteratedFDeriv_const_smul_apply hd',norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hx,
    inv_mul_le_iff₀ hx,mul_comm]
  exact (h y hy).2 k (hk.trans hm)

theorem converted_scale {P : Label → Forward.End E} {f : Bool → Label → E}
    (h : converted P f) (r : ℝ) : converted P (fun j => r • f j) := by
  intro j y hy
  simp only [Pi.smul_apply,map_smul,← h j y hy]

theorem reserve (J : Options O) : 12 ≤ J.K := by
  have h := J.reserve.2
  omega

theorem control_H (l : Filter (Sample J i C)) (j : Bool) :
    control l (fun a => a.H j) 12 := by
  apply cover (f := H) (m := C) (P := Change.matrix)
    (fun y hy => Change.matrix_smooth hy 12) _ j
  exact Eventually.of_forall fun a => ⟨by
    have hl := metric_law (trace_pull a.basic.1) 1
    simp only [one_smul] at hl
    exact converted_scale hl a.ε⁻¹,
    fun j => scale a.positive (reserve J) (supplied a.input j).2.1⟩

theorem control_B (l : Filter (Sample J i C)) (j : Bool) :
    control l (fun a => a.B j) 12 := by
  refine cover (f := B) (m := C) (fun _ hy => vector_smooth hy 12) ?_ j
  exact Eventually.of_forall fun a =>
    ⟨converted_scale (vector_law (trace_pull a.basic.1)) a.ε⁻¹,
      fun j => scale a.positive (reserve J) (supplied a.input j).2.2.2⟩

omit [NormedSpace ℝ E] in
theorem ultralimit {ι : Type} {u : Ultrafilter ι} {f : ι → E} {s : Set E}
    (hc : IsCompact s) (hf : ∀ᶠ i in u.toFilter, f i ∈ s) :
    ∃ x ∈ s, Tendsto f u.toFilter (𝓝 x) :=
  hc.ultrafilter_le_nhds (u.map f) (le_principal_iff.mpr hf)

theorem extract [FiniteDimensional ℝ E] {ι : Type} {u : Ultrafilter ι}
    {f : ι → Label → E} {n : ℕ} (h : control u.toFilter f n) :
    ∃ g : Label → E, ∀ x, Tendsto (fun a => f a x) u.toFilter (𝓝 (g x)) := by
  rw [← Classical.skolem (p := fun (x : Label) (y : E) => Tendsto (fun a => f a x) u.toFilter (𝓝 y))]
  intro x
  obtain ⟨C,hC⟩ := h.2 {x} isCompact_singleton
  suffices hh : ∀ᶠ a in u.toFilter, f a x ∈ Metric.closedBall 0 C by
    obtain ⟨y,_,hy⟩ := ultralimit (f := fun a => f a x) (isCompact_closedBall _ _) hh
    exact ⟨y,hy⟩
  filter_upwards [hC] with a ha
  simpa only [norm_iteratedFDeriv_zero,Metric.mem_closedBall,dist_zero_right] using
    ha 0 (Nat.zero_le _) x (mem_singleton x)

end Sample
end Latitude
end Vacuum.Exterior
