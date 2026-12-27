module

public import Vacuum.Repair.GaugeBox

/-!
# Finite propagation of harmonic gauge and vacuum on the two-sided domain of dependence
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

def diamond (T : ℝ) (p : Space) (R : ℝ) : Set Vec :=
  pack.symm ⁻¹' {z : Event | |z.1| < T ∧ ‖z.2-p‖ + 2*|z.1| < R}

def H (U : Column Entry) : Column Four := fun i => gauge U i ∘ pack

structure GaugeZero (p : Space) (R : ℝ) (U : Column Entry) : Prop where
  trace : ∀ y, ‖y-p‖ < R → ∀ i, H U i (0,y) = 0
  normal : ∀ y, ‖y-p‖ < R → ∀ i, td (H U i) (0,y) = 0

variable {T R : ℝ} {p : Space} {U : Column Entry} {x : Vec} {z : Event}

lemma diamond_open (T : ℝ) (p : Space) (R : ℝ) : IsOpen (diamond T p R) := by
  apply IsOpen.preimage pack.symm.continuous
  exact (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt ((continuous_snd.sub continuous_const).norm.add
      (continuous_const.mul continuous_fst.abs)) continuous_const)

lemma diamond_subset (T : ℝ) (p : Space) (R : ℝ) : diamond T p R ⊆ cylinder T p R := by
  intro x hx
  exact ⟨hx.1,lt_of_le_of_lt (le_add_of_nonneg_right
    (mul_nonneg zero_le_two (abs_nonneg _))) hx.2⟩

@[simp] lemma pack_diamond : pack z ∈ diamond T p R ↔
    |z.1| < T ∧ ‖z.2-p‖ + 2*|z.1| < R := by simp [diamond]

namespace Reduced
variable (h : Reduced T p R U)
include h

lemma regular_H (i : Four) : Regular T p R (H U i) :=
  fun z hz => (h.gauge_regular (x:=pack z) (pack_mem.mpr hz) i).comp z
    pack.contDiff.contDiffAt

lemma invg_reg (i j : Four) : Regular T p R (fun z => invg h.M (pack z) i j) := by
  intro z hz
  have hx : pack z ∈ h.M.domain := pack_mem.mpr hz
  exact ((smooth_upper (h.good_at hx).signature i j).comp _ (h.current_reg hx)).comp z
    pack.contDiff.contDiffAt

lemma wave_H (c : Four) :
    Hyper.Lower T p R (harmonic.C ∘ evaluate U) (H U)
      (fun z => wave (harmonic.B (evaluate U z)) (harmonic.C (evaluate U z)) (H U c) z) := by
  let F d l z := 2 * invg h.M (pack z) d l * ricc h.M d c (pack z)
  have hf (d l) : Regular T p R (F d l) := by
    intro z hz
    exact (contDiffAt_const.mul (h.invg_reg d l z hz)).mul
      ((h.ricci_smooth (pack_mem.mpr hz) d c).comp z pack.contDiff.contDiffAt)
  have hr : Regular T p R (fun z => (upper 0 0 (evaluate U z))⁻¹) := by
    intro z hz
    exact (((smooth_upper (h.good z hz).signature 0 0).comp z
      (smooth_evaluate (fun i => h.solves.regular i z hz))).inv (h.good z hz).timelike.ne)
  have hd := Hyper.Lower.sum (fun d z => ∑ l, F d l z * H U l z) fun d =>
    Hyper.Lower.sum (fun l => F d l * H U l) fun l =>
      (Hyper.Lower.field T p R (harmonic.C ∘ evaluate U) (H U) l).mul_left (hf d l)
  apply (hd.mul_left hr).congr
  intro z hz
  have he := h.gauge_box (x:=pack z) (pack_mem.mpr hz) c
  rw [current_pack,box_packed (h.good z hz) hz (h.regular_H c)] at he
  change (upper 0 0 (evaluate U z))⁻¹ * (∑ d, ∑ l,
    (2 * invg h.M (pack z) d l * ricc h.M d c (pack z)) * gauge U l (pack z)) = _
  rw [← he,inv_mul_cancel_left₀ (h.good z hz).timelike.ne]
  rfl

theorem gauge_zero (hg : GaugeZero p R U) (hx : x ∈ diamond T p R) (i : Four) :
    gauge U i x = 0 := by
  obtain ⟨z,rfl⟩ := pack.surjective x
  obtain ⟨ht,hy⟩ := pack_diamond.mp hx
  exact h.solves.causal.unique h.regular_H h.wave_H hg.trace hg.normal ht hy i

theorem ricci_zero (hg : GaugeZero p R U) (hx : x ∈ diamond T p R) (i j : Four) :
    ricc h.M i j x = 0 := by
  have he (a b) : P a (gauge U b) x = 0 := by
    have hh : gauge U b =ᶠ[𝓝 x] fun _ => 0 :=
      ((diamond_open ..).eventually_mem hx).mono fun _ hy => h.gauge_zero hg hy b
    rw [P_congr a hh,P,D_const]
  rw [h.reduced_ricci (diamond_subset T p R hx),he,he,add_zero,zero_div]

def physical : Lorentz where
  domain := diamond T p R
  isOpen := diamond_open ..
  g := h.M.g
  regular _ hx := h.M.regular _ (diamond_subset T p R hx)
  tetrad _ hx := h.M.tetrad _ (diamond_subset T p R hx)

theorem vacuum (hg : GaugeZero p R U) : h.physical.IsVacuum :=
  vacuum_of_components (M:=h.physical) fun _ hx => h.ricci_zero hg hx

end Reduced

end Einstein
end Vacuum.Repair
