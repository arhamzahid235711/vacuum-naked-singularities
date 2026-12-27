module

public import Vacuum.Geometry.FrontDuhamel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact seam factor for arbitrary pure angular Lie words.
The true seam assumption is on values of the geometric field only. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set MeasureTheory Complex
open scoped Topology

def Seam (p : ℕ) (F G : Scalar) :=
  ∀ z, G (place 0 1 z) = (2:ℂ)^p * F (place 0 2 z)

def plain (F : Scalar) (x : Vec) := normSq (F x)

variable {m n p : ℕ} {F G : Scalar} {v : ℝ}

theorem lift_multiple (c : ℂ) (m : ℝ) {f : Section} (hf : ∀ z, ContDiffAt ℝ n f z)
    {J : List Direction} (hj : J.length ≤ n) :
    lift J m (fun z => c * f z) = fun z => c * lift J m f z := by
  induction J with
  | nil => rfl
  | cons i J ih =>
    rw [lift,lift,ih (by simp only [List.length_cons] at hj; omega)]
    funext y
    have hd := (lift_regular J m (k:=1) (hf y) (by
      simp only [List.length_cons] at hj; omega)).differentiableAt (by simp)
    simp only [lie,product (differentiableAt_const c) hd,D_const,zero_mul,zero_add]
    ring

theorem Seam.words (h : Seam p F G) (hf : WordBand n F) (hg : WordBand n G) (m : ℕ)
    {J : List Direction} (hj : J.length ≤ n) :
    Seam p (turns J m F) (turns J m G) := by
  have hh : G ∘ place 0 1 = fun z => (2:ℂ)^p * (F ∘ place 0 2) z := funext h
  have ho := hf 2 (by constructor <;> norm_num)
  have hi := hg 1 (by constructor <;> norm_num)
  have ht : ∀ y, ContDiffAt ℝ n (F ∘ place 0 2) y :=
    fun y => (ho y).comp y (place_regular 0 2 y _)
  intro z
  change (turns J m G ∘ place 0 1) z = _ * (turns J m F ∘ place 0 2) z
  rw [turns_cut _ _ ho hj,turns_cut _ _ hi hj,hh,lift_multiple _ _ ht hj]

theorem Seam.half (h : Seam p F G) : energy p G 1 = (1/2) * energy p F 2 := by
  unfold energy
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  have hd (k : ℕ) : normSq ((2:ℂ)^k) = (2:ℝ)^(2*k) := by
    rw [normSq_eq_norm_sq,norm_pow,Complex.norm_ofNat,mul_comm 2 k,pow_mul]
  simp only [density,weighted,h y,normSq_mul,hd,show place 0 1 y 1 = 1 by rfl,
    show place 0 2 y 1 = 2 by rfl,one_pow,pow_succ]
  ring

theorem WordBand.plain_cont (hf : WordBand n F) : FrontContinuous (plain F) :=
  fun _ hv y _ => continuous_normSq.continuousAt.comp (hf _ hv y).continuousAt

theorem energy_lower (p : ℕ) (hf : WordBand 1 F) (hv : v ∈ doubled) :
    slice 0 v (plain F) ≤ energy p F v := by
  have hd := density_finite p hf hv
  refine le_trans ?_ (setIntegral_mono_set hd
    ((ae_restrict_mem (show MeasurableSet (square 2) from measurableSet_Icc)).mono
      fun _ hy => mul_nonneg (cutoff_range hy).1 (weight_nonneg _ _ hv _))
    (Eventually.of_forall fun _ h => inner h))
  apply setIntegral_mono_on (hf.plain_cont.slice_finite hv) (hd.mono_set inner) disk_measurable
  intro y hy
  unfold density weighted
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (normSq_nonneg _)
    (one_le_mul_of_one_le_of_one_le ((by norm_num : (1:ℝ) ≤ 9).trans (cutoff_lower hy))
      (one_le_pow₀ hv.1))

theorem energy_start (p : ℕ) (hf : WordBand 1 F) (hg : WordBand 1 G) (h : Shared m F G) :
    energy p F 1 ≤ 16 * slice 0 1 (plain F) + 64 * (16 * slice 0 1 (plain G)) := by
  have hi : (1:ℝ) ∈ doubled := by constructor <;> norm_num
  have ht (z : Point) (hz : z ∈ square 2) :
      density p F 1 z ≤ 16 * weighted p F (place 0 1 z) :=
    mul_le_mul_of_nonneg_right (cutoff_range hz).2 (weight_nonneg _ _ hi _)
  unfold slice
  rw [← integral_const_mul,← integral_const_mul]
  apply enlarge (density_finite _ hf hi) ((hf.plain_cont.slice_finite hi).const_mul _)
    ((hg.plain_cont.slice_finite hi).const_mul _) (fun _ _ =>
      mul_nonneg (by norm_num) (normSq_nonneg _))
  · intro z hz
    simpa only [Function.comp_apply,plain,weighted,show place 0 1 z 1 = 1 by rfl,one_pow,one_mul] using ht z (inner hz)
  intro z hz ha
  have he := ht z hz
  rw [← h.weight p hi (invert_disk_compl (z:=z) ha).1] at he
  simpa only [Function.comp_apply,plain,weighted,show place 0 1 (invert z) 1 = 1 by rfl,one_pow,one_mul] using he

end Vacuum.Geometry.Spin.Spherical.Round.Front
