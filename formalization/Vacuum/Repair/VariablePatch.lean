module

public import Vacuum.Repair.LocalBackground

/-!
# Physical domains of comparison with arbitrary time origin
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

variable {ι : Type} [Fintype ι] {D : Set Event} {U : Column ι}
    {z : Event} {t T R : ℝ} {p : Space}

def translate (t : ℝ) (z : Event) : Event := (t+z.1,z.2)

def timed (t : ℝ) (U : Column ι) : Column ι := fun i => U i ∘ translate t

lemma translate_smooth (t : ℝ) : ContDiff ℝ ∞ (translate t) :=
  (contDiff_const.add contDiff_fst).prodMk contDiff_snd

lemma timed_td {F : Spacetime} (hf : SmoothAt F (translate t z)) :
    td (F ∘ translate t) z = td F (translate t z) := by
  have hh := (has_td hf).comp z.1 ((hasDerivAt_id' z.1).const_add t)
  rw [mul_one] at hh
  exact hh.deriv

def around (t T : ℝ) (p : Space) (R : ℝ) :=
  {z : Event | |z.1-t| < T ∧ ‖z.2-p‖ < R}

lemma around_shift (t : ℝ) (hz : z ∈ cyl T p R) : translate t z ∈ around t T p R :=
  ⟨by simpa only [translate,add_sub_cancel_left] using hz.1,hz.2⟩

namespace Quasi

variable {Q : Quasi ι}

def matrix (Q : Quasi ι) (w : Base ι) : Principal ι := fun k i j => Q.A k i j w

structure Solution (Q : Quasi ι) (D : Set Event) (U : Column ι) : Prop where
  regular : ∀ i, ∀ z ∈ D, SmoothAt (U i) z
  valid : ∀ z ∈ D, Q.smooth (record U z)
  solve : ∀ z ∈ D, ∀ i, td (U i) z = Q.rhs z (sliceAt U z.1) i z.2

def freeze (Q : Quasi ι) (t : ℝ) (U : Column ι) : Coefficients ι :=
  fun k i j z => Q.A k i j (translate t z,evaluate U z)

structure Shifted (Q : Quasi ι) (t T : ℝ) (p : Space) (R : ℝ) (U : Column ι) : Prop where
  regular : ∀ i, Regular T p R (U i)
  valid : ∀ z ∈ cyl T p R, Q.smooth (translate t z,evaluate U z)
  solve : ∀ z ∈ cyl T p R, ∀ i, td (U i) z =
    act (Q.freeze t U) U i z + Q.F i (translate t z,evaluate U z)

theorem Solution.shifted (h : Q.Solution D U) (hd : around t T p R ⊆ D) :
    Q.Shifted t T p R (timed t U) := by
  refine ⟨fun i z hz => (h.regular i _ (hd (around_shift t hz))).comp z
      (translate_smooth t).contDiffAt,
    fun z hz => h.valid _ (hd (around_shift t hz)),fun z hz i => ?_⟩
  exact (timed_td (h.regular i _ (hd (around_shift t hz)))).trans
    (h.solve _ (hd (around_shift t hz)) i)

lemma Shifted.leading (h : Q.Shifted t T p R U) (k i j) :
    Regular T p R (Q.freeze t U k i j) := by
  intro z hz
  exact ((h.valid _ hz).1 k i j).1.comp (f:=fun y => (translate t y,evaluate U y)) z
    ((translate_smooth t).contDiffAt.prodMk (smooth_evaluate fun i => h.regular i _ hz))

end Quasi

theorem Equation.Patch.as_quasi {Q : Equation ι} {Y : Column (Slot ι)}
    (h : Q.Patch D Y) : Q.system.Solution D Y :=
  ⟨h.smooth,fun z hz => (h.valid z hz).smooth,h.solve⟩

end LocalWave
end Vacuum.Repair
