module

public import Vacuum.Repair.HarmonicMetric

/-!
# Reduced Einstein wave equations from the metric and its first derivatives
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

def slit : Four → Axis := Fin.cases none some

@[simp] lemma slit_zero : slit 0 = none := rfl
@[simp] lemma slit_succ (i : Index) : slit i.succ = some i := rfl

abbrev Datum := Inputs Entry

def variation (a : Four) (w : Datum) : Quads := w.2 (slit a)

def entryDeriv (a i j : Four) (w : Datum) := mean (variation a w) i j

def christ (l i j : Four) (w : Datum) :=
  (entryDeriv i l j w + entryDeriv j l i w - entryDeriv l i j w)/2

def raisedD (a i j : Four) (w : Datum) :=
  fderiv ℝ (upper i j) w.1 (variation a w)

def traceChrist (l : Four) (w : Datum) := ∑ i, ∑ j, upper i j w.1 * christ l i j w

def quadraticR (i j k l : Four) (w : Datum) :=
  ∑ a, ∑ b, upper a b w.1 *
    (christ a j l w * christ b i k w - christ a k l w * christ b i j w)

def source (i j : Four) (w : Datum) :=
  ∑ k, ∑ l, (2 * upper k l w.1 * quadraticR i j k l w -
    (raisedD i k l w * christ j k l w + raisedD j k l w * christ i k l w))

def harmonic : Model Entry where
  B q i := -upper 0 i.succ q / upper 0 0 q
  C q i j := -upper i.succ j.succ q / upper 0 0 q
  F i w := source i.1 i.2 w / upper 0 0 w.1

lemma smooth_variation (a : Four) : ContDiff ℝ ∞ (variation a) :=
  (contDiff_apply ℝ (fun _ : Axis => Quads) (slit a)).comp contDiff_snd

lemma smooth_entryDeriv (a i j : Four) : ContDiff ℝ ∞ (entryDeriv a i j) :=
  (((contDiff_apply ℝ (fun _ : Entry => ℝ) (i,j)).add
    (contDiff_apply ℝ (fun _ : Entry => ℝ) (j,i))).div_const 2).comp (smooth_variation a)

lemma smooth_christ (l i j : Four) : ContDiff ℝ ∞ (christ l i j) :=
  (((smooth_entryDeriv _ _ _).add (smooth_entryDeriv _ _ _)).sub
    (smooth_entryDeriv _ _ _)).div_const 2

variable {w : Datum}

lemma Good.raised (h : Good w.1) (i j : Four) :
    ContDiffAt ℝ ∞ (fun t : Datum => upper i j t.1) w :=
  (smooth_upper h.signature i j).comp w contDiffAt_fst

lemma Good.evolved (h : Good w.1) (a i j : Four) :
    ContDiffAt ℝ ∞ (raisedD a i j) w :=
  (((smooth_upper h.signature i j).fderiv_right (m:=∞) (by simp)).comp w
    contDiffAt_fst).clm_apply (smooth_variation a).contDiffAt

lemma Good.traced (h : Good w.1) (l : Four) : ContDiffAt ℝ ∞ (traceChrist l) w :=
  ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (h.raised i j).mul (smooth_christ l i j).contDiffAt

lemma Good.product (h : Good w.1) (i j k l : Four) : ContDiffAt ℝ ∞ (quadraticR i j k l) w :=
  ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
    (h.raised a b).mul ((((smooth_christ _ _ _).mul (smooth_christ _ _ _)).sub
      ((smooth_christ _ _ _).mul (smooth_christ _ _ _))).contDiffAt)

lemma Good.source_smooth (h : Good w.1) (i j : Four) : ContDiffAt ℝ ∞ (source i j) w :=
  ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ =>
    ((contDiffAt_const.mul (h.raised _ _)).mul (h.product _ _ _ _)).sub
      (((h.evolved i k l).mul (smooth_christ _ _ _).contDiffAt).add
        ((h.evolved j k l).mul (smooth_christ _ _ _).contDiffAt))

theorem harmonic_background : Background harmonic := by
  constructor
  · funext i
    simp [harmonic,upper_zero]
  · funext i j
    simp [harmonic,upper_zero,sign,eye,eq_comm]
  · intro i
    simp [harmonic,source,christ,entryDeriv,mean,variation,quadraticR]
  · filter_upwards [good_near] with q h
    have h₀ := smooth_upper h.signature 0 0
    refine ⟨fun i j => ?_,fun i => ?_,fun i j => ?_⟩
    · simp only [harmonic,upper_symm h.signature i.succ j.succ]
    · exact (smooth_upper h.signature _ _).neg.div h₀ h.timelike.ne
    exact (smooth_upper h.signature _ _).neg.div h₀ h.timelike.ne
  have he : Tendsto (Prod.fst : Datum → Quads) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
  filter_upwards [he.eventually good_near] with w h i
  exact (h.source_smooth i.1 i.2).div (h.raised 0 0) h.timelike.ne

end Einstein
end Vacuum.Repair
