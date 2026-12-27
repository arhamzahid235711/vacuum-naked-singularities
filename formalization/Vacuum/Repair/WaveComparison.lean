module

public import Vacuum.Repair.LocalCoefficient

/-!
# Domain of dependence for classical quasilinear waves without derivative size restrictions
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave
namespace Hyper

variable {ι : Type*} [Fintype ι] {Q : Model ι}
    {T R c : ℝ} {p : Space} {U V : Column ι} {z : Event}

structure RegularModel (Q : Model ι) (w : Inputs ι) : Prop where
  shift : ∀ k, ContDiffAt ℝ ∞ (fun w => Q.B w.1 k) w
  spatial : ∀ k l, ContDiffAt ℝ ∞ (fun w => Q.C w.1 k l) w
  source : ∀ i, ContDiffAt ℝ ∞ (Q.F i) w

structure ClassicalWave (Q : Model ι) (T : ℝ) (p : Space) (R : ℝ) (U : Column ι) : Prop where
  regular : ∀ i, Regular T p R (U i)
  equation : ∀ z ∈ cyl T p R, Q.equation U z
  smooth : ∀ z ∈ cyl T p R, RegularModel Q (arguments U z)

lemma wave_sub {F G : Spacetime} (h : Regular T p R F) (k : Regular T p R G)
    (hz : z ∈ cyl T p R) (B : Shift) (C : Tensor) :
    wave B C (F-G) z = wave B C F z - wave B C G z := by
  have he : td (F-G) =ᶠ[𝓝 z] td F - td G :=
    ((cyl_open ..).eventually_mem hz).mono fun y hy => td_sub (h y hy) (k y hy)
  have hs (j) : sd j (F-G) =ᶠ[𝓝 z] sd j F - sd j G :=
    ((cyl_open ..).eventually_mem hz).mono fun y hy => sd_sub (h y hy) (k y hy) j
  simp only [wave,drift,spatial,td_congr he,td_sub (h.time z hz) (k.time z hz),
    fun i => sd_congr i he,fun i j => sd_congr i (hs j),sd_sub (h.time z hz) (k.time z hz),
    fun j => sd_sub (h.space j z hz) (k.space j z hz),mul_sub,Finset.sum_sub_distrib]
  ring

namespace ClassicalWave
variable (h : ClassicalWave Q T p R U) (k : ClassicalWave Q T p R V)
include h k

lemma difference (hz : z ∈ cyl T p R) (i : ι) :
    wave (Q.B (evaluate U z)) (Q.C (evaluate U z)) ((U-V) i) z =
      (Q.F i (arguments U z) - Q.F i (arguments V z)) +
      (∑ a, (Q.B (evaluate U z) a - Q.B (evaluate V z) a) * (2*sd a (td (V i)) z)) +
      (∑ a, ∑ b, (Q.C (evaluate U z) a b - Q.C (evaluate V z) a b) * sd a (sd b (V i)) z) := by
  rw [Pi.sub_apply,wave_sub (h.regular i) (k.regular i) hz,← h.equation z hz i,
    ← k.equation z hz i]
  simp only [wave,drift,spatial,sub_mul,Finset.sum_sub_distrib]
  simp only [show ∀ a b : ℝ, a*(2*b) = 2*a*b by intros; ring]
  ring


lemma remainder (hc : Causal T p R c (Q.B ∘ evaluate U) (Q.C ∘ evaluate U))
    (i : ι) :
    Lower T p R (Q.C ∘ evaluate U) (U-V)
      (fun z => wave (Q.B (evaluate U z)) (Q.C (evaluate U z)) ((U-V) i) z) := by
  have hf := hc.coefficient h.regular k.regular
    (fun z hz => (h.smooth z hz).source i) (fun z hz => (k.smooth z hz).source i)
  have hb := Lower.sum (fun a z => (Q.B (evaluate U z) a - Q.B (evaluate V z) a) *
    (2*sd a (td (V i)) z)) fun a =>
      (hc.coefficient h.regular k.regular (fun z hz => (h.smooth z hz).shift a)
        (fun z hz => (k.smooth z hz).shift a)).mul
          (fun z hz => contDiffAt_const.mul ((k.regular i).time.space a z hz))
  have hd := Lower.sum (fun a z => ∑ b,
    (Q.C (evaluate U z) a b - Q.C (evaluate V z) a b) * sd a (sd b (V i)) z)
    fun a => Lower.sum (fun b z =>
      (Q.C (evaluate U z) a b - Q.C (evaluate V z) a b) * sd a (sd b (V i)) z)
      fun b => (hc.coefficient h.regular k.regular
        (fun z hz => (h.smooth z hz).spatial a b) (fun z hz => (k.smooth z hz).spatial a b)).mul
          (((k.regular i).space b).space a)
  exact ((hf.add hb).add hd).congr fun z hz => (h.difference k hz i).symm

theorem unique (hc : Causal T p R c (Q.B ∘ evaluate U) (Q.C ∘ evaluate U))
    (he : ∀ y, ‖y-p‖ < R → ∀ i, U i (0,y) = V i (0,y))
    (hd : ∀ y, ‖y-p‖ < R → ∀ i, td (U i) (0,y) = td (V i) (0,y))
    (ht : |z.1| < T) (hx : ‖z.2-p‖ + c*|z.1| < R) :
    ∀ i, U i z = V i z := by
  have hh : ∀ i, Regular T p R ((U-V) i) :=
    fun i z hz => (h.regular i z hz).sub (k.regular i z hz)
  have hd' (y) (hy : ‖y-p‖ < R) (i) : td ((U-V) i) (0,y) = 0 := by
    have hz : (0,y) ∈ cyl T p R := ⟨by simpa using (abs_nonneg _).trans_lt ht,hy⟩
    rw [Pi.sub_apply,td_sub (h.regular i _ hz) (k.regular i _ hz),hd y hy,sub_self]
  have hu := hc.unique hh (h.remainder k hc) (fun y hy i => sub_eq_zero.mpr (he y hy i)) hd' ht hx
  exact fun i => sub_eq_zero.mp (hu i)

end ClassicalWave

end Hyper
end Vacuum.Repair
