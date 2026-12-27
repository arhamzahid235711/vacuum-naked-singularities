module

public import Vacuum.Repair.LaunchCut
public import Vacuum.Cap.Jet

/-!
# Convert mixed solution estimates to physical chart derivatives of the metric
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

def metricDelta (M N : Lorentz) (i j : Four) : Scalar4 := ge M i j - ge N i j

def Jets (m : ℕ) (e : ℝ) (M N : Lorentz) (x : Vec) : Prop :=
  ∀ i j (v : List Four), v.length ≤ m → |Cap.jet v (metricDelta M N i j) x| ≤ e

variable {U V : Column Entry} {m : ℕ} {T R e : ℝ} {p : Space} {x : Vec} {z : Event}

lemma jets_pack {F : Spacetime} (hf : Regular T p R F) (hz : z ∈ cyl T p R)
    (v : List Four) : Cap.jet v (F ∘ pack.symm) (pack z) = iter (v.map slit) F z := by
  induction v generalizing z with
  | nil => simp [iter]
  | cons i v ih =>
    have he : Cap.jet v (F ∘ pack.symm) =ᶠ[𝓝 (pack z)] iter (v.map slit) F ∘ pack.symm := by
      filter_upwards [(cylinder_open ..).mem_nhds (pack_mem.mpr hz)] with y hy
      obtain ⟨w,rfl⟩ := pack.surjective y
      rw [Function.comp_apply,pack.symm_apply_apply,ih (pack_mem.mp hy)]
    exact (P_congr i he).trans (P_pack i (iter_smooth (hf z hz) _))

lemma jets_smooth (a : Scalar4) (ha : ContDiffAt ℝ ∞ a x) (u : List Four) :
    ContDiffAt ℝ ∞ (Cap.jet u a) x := by
  induction u with
  | nil => exact ha
  | cons i _ ih => exact P_smooth i ih

lemma jets_half {f g : Scalar4} (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) (v : List Four) :
    Cap.jet v (fun y => (f y+g y)/2) x = (Cap.jet v f x + Cap.jet v g x)/2 := by
  induction v generalizing x with
  | nil => rfl
  | cons i v ih =>
    have he : Cap.jet v (fun y => (f y+g y)/2) =ᶠ[𝓝 x]
        fun y => (Cap.jet v f y + Cap.jet v g y)/2 :=
      (hf.eventually_nhds.and hg.eventually_nhds).mono fun _ hy => ih hy.1 hy.2
    have hs := jets_smooth f hf.self_of_nhds v
    have ht := jets_smooth g hg.self_of_nhds v
    refine (P_congr i he).trans ?_
    rw [P_half _ (hs.add ht),P_add _ hs ht]
    rfl

lemma jets_sub {f g : Scalar4} (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) (v : List Four) :
    Cap.jet v (f-g) x = Cap.jet v f x - Cap.jet v g x := by
  induction v generalizing x with
  | nil => rfl
  | cons i v ih =>
    have he : Cap.jet v (f-g) =ᶠ[𝓝 x] fun y => Cap.jet v f y - Cap.jet v g y :=
      (hf.eventually_nhds.and hg.eventually_nhds).mono fun _ hy => ih hy.1 hy.2
    have hs := jets_smooth f hf.self_of_nhds v
    have ht := jets_smooth g hg.self_of_nhds v
    exact (P_congr i he).trans (D_sub _ (hs.differentiableAt (by simp)) (ht.differentiableAt (by simp)))

namespace Reduced
variable (h : Reduced T p R U)
include h

lemma error_entry (i j : Four) :
    metricDelta h.physical Lorentz.flat i j =
      fun y => (current U y (i,j)+current U y (j,i))/2 := by
  funext y
  change ge h.M i j y - minkowski (unit4 i) (unit4 j) = _
  rw [h.ge_eq]
  ring

lemma error_jet (hz : z ∈ cyl T p R) (i j : Four) (v : List Four) :
    Cap.jet v (metricDelta h.physical Lorentz.flat i j) (pack z) =
      (iter (v.map slit) (U (i,j)) z + iter (v.map slit) (U (j,i)) z)/2 := by
  have hs (k) : ∀ᶠ y in 𝓝 (pack z), ContDiffAt ℝ ∞ (fun u => current U u k) y :=
    (h.M.isOpen.eventually_mem (pack_mem.mpr hz)).mono fun _ hy => h.current_component hy k
  rw [h.error_entry,jets_half (hs _) (hs _)]
  exact congrArg₂ (fun a b : ℝ => (a+b)/2)
    (jets_pack (h.solves.regular _) hz v) (jets_pack (h.solves.regular _) hz v)

lemma metric_jets (hz : z ∈ cyl T p R) (hb : Mixed m e U z) :
    Jets m e h.physical Lorentz.flat (pack z) := by
  intro i j v hv
  rw [h.error_jet hz]
  have hh (k) := abs_le.mp (hb k (v.map slit) (by simpa))
  exact abs_le.mpr ⟨by linarith [(hh (i,j)).1,(hh (j,i)).1],
    by linarith [(hh (i,j)).2,(hh (j,i)).2]⟩

lemma smooth_delta (hz : z ∈ cyl T p R) (i j : Four) :
    ∀ᶠ y in 𝓝 (pack z), ContDiffAt ℝ ∞ (metricDelta h.physical Lorentz.flat i j) y :=
  (h.M.isOpen.eventually_mem (pack_mem.mpr hz)).mono fun _ hy =>
    (ge_regular (h.smooth hy) i j).sub (contDiffAt_const (c:=minkowski (unit4 i) (unit4 j)))

lemma metric_gap (k : Reduced T p R V) (hz : z ∈ cyl T p R) (hb : MixedGap m e U V z) :
    Jets m e h.physical k.physical (pack z) := by
  intro i j v hv
  have he : metricDelta h.physical k.physical i j =
      metricDelta h.physical Lorentz.flat i j - metricDelta k.physical Lorentz.flat i j := by
    unfold metricDelta
    abel
  rw [he,jets_sub (h.smooth_delta hz i j) (k.smooth_delta hz i j),h.error_jet hz,k.error_jet hz]
  have hh (k) := abs_le.mp (hb k (v.map slit) (by simpa))
  exact abs_le.mpr ⟨by linarith [(hh (i,j)).1,(hh (j,i)).1],
    by linarith [(hh (i,j)).2,(hh (j,i)).2]⟩

end Reduced

end Einstein
end Vacuum.Repair
