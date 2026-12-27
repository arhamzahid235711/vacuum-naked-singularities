module

public import Vacuum.Repair.HarmonicChart

/-!
# Every small reduced evolution gives a smooth Lorentz chart on its whole cylinder
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

structure Reduced (T : ℝ) (p : Space) (R : ℝ) (U : Column Entry) : Prop where
  solves : Solution harmonic T p R U
  good : ∀ z ∈ cyl T p R, Good (evaluate U z)

def BandGood (r : ℝ) := ∀ y : State (Node Entry), ‖y‖ ≤ r → Good (position y)

theorem reduced_band : ∃ r, Band harmonic r ∧ BandGood r := by
  have hp : Tendsto position (𝓝 (0 : State (Node Entry))) (𝓝 (0 : Quads)) :=
    (smooth_part _).continuous.continuousAt
  exact harmonic_background.band_with (P:=fun y => Good (position y))
    (hp.eventually good_near)

variable {T R r : ℝ} {p : Space} {U : Column Entry} {H : Band harmonic r}
    {W : Wave.Field (Pairs Entry)} {x : Vec} {z : Event}

lemma reduced_from_band (hr : BandGood r) (h : Evolved H T R W U) :
    Reduced T 0 R U :=
  ⟨h.solved,fun z hz => hr _ (h.canonical.ball z hz)⟩

def cylinder (T : ℝ) (p : Space) (R : ℝ) := pack.symm ⁻¹' cyl T p R

lemma cylinder_open (T : ℝ) (p : Space) (R : ℝ) : IsOpen (cylinder T p R) :=
  (cyl_open ..).preimage pack.symm.continuous

@[simp] lemma pack_mem : pack z ∈ cylinder T p R ↔ z ∈ cyl T p R := by
  simp [cylinder]

namespace Reduced
variable (h : Reduced T p R U)
include h

lemma current_reg (hx : x ∈ cylinder T p R) :
    ContDiffAt ℝ ∞ (current U) x :=
  current_smooth fun i => h.solves.regular i _ hx

lemma metric_reg (hx : x ∈ cylinder T p R) :
    ContDiffAt ℝ ∞ (metric ∘ current U) x :=
  smooth_metric.contDiffAt.comp x (h.current_reg hx)

def M : Lorentz where
  domain := cylinder T p R
  isOpen := cylinder_open T p R
  g := metric ∘ current U
  regular _ hx := contDiffAt_infty.mp (h.metric_reg hx) 2
  tetrad _ hx := (h.good _ hx).signature

lemma metric_eq (x : Vec) : h.M.g x = metric (current U x) := rfl
lemma smooth (hx : x ∈ h.M.domain) : ContDiffAt ℝ ∞ h.M.g x := h.metric_reg hx
lemma good_at (hx : x ∈ h.M.domain) : Good (current U x) := h.good _ hx
lemma variation_eq (hx : x ∈ h.M.domain) (a : Four) :
    D (unit4 a) (current U) x = variation a (datum U x) :=
  current_deriv (fun i => h.solves.regular i _ hx) a

lemma datum_smooth (hx : x ∈ h.M.domain) :
    ContDiffAt ℝ ∞ (datum U) x := by
  apply (h.current_reg hx).prodMk
  rw [contDiffAt_pi]
  rintro (_|k) <;> rw [contDiffAt_pi] <;> intro i
  · exact (h.solves.regular i |>.time _ hx).comp x pack.symm.contDiff.contDiffAt
  exact (h.solves.regular i |>.space k _ hx).comp x pack.symm.contDiff.contDiffAt

lemma traced_smooth (hx : x ∈ h.M.domain) (l : Four) :
    ContDiffAt ℝ ∞ (traceChrist l ∘ datum U) x :=
  (Good.traced (w:=datum U x) (h.good_at hx) l).comp x (h.datum_smooth hx)

end Reduced

end Einstein
end Vacuum.Repair
