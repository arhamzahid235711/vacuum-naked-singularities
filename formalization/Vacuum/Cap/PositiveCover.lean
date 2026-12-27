module

public import Vacuum.Cap.PassingCharts

/-! Assembling the two positive optical charts for comparison. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Set Filter Topology Comparison

def positiveShell : Set Vec := {x | x 1 ∈ rangeV ∧ x 0 ∈ Ioc 0 (x 1 / 5)}

structure Extension (M : ℕ → Lorentz) (E : ℕ → Tetrad) (k : ℕ)
    (U : Set Vec) (L : Lorentz) (A : Tetrad) : Prop where
  order : 2 ≤ k
  regular : Realized M E k U L A
  domain : positiveShell ⊆ U
  gauge : Admitted M E U

def Joined (M N : ℕ → Lorentz) (E H : ℕ → Tetrad) :=
  ∀ x ∈ positiveShell, angles x ∈ punctured →
    ∀ᶠ y in 𝓝 x, ∀ᶠ j in atTop, TransitionAt (M j) (N j) (E j) (H j)
      changeChart changePhase y

variable {M N : ℕ → Lorentz} {E H : ℕ → Tetrad} {k l : ℕ} {U V : Set Vec}
    {L R : Lorentz} {A B : Tetrad} {x : Vec} {u v : ℝ} {ε : ℝ}

theorem shell_from_ratio (hv : x 1 ∈ rangeV) (hw : x 0/x 1 ∈ Icc 0 (1/5)) (hu : x 0 ≠ 0) :
    x ∈ positiveShell := by
  have hp := zero_lt_one.trans_le hv.1
  have hh := (le_div_iff₀ hp).mp hw.1
  simp only [zero_mul] at hh
  exact ⟨hv,lt_of_le_of_ne hh hu.symm,by linarith only [(div_le_iff₀ hp).mp hw.2]⟩

theorem shell_annular (hx : x ∈ positiveShell) : Annular x := by
  have hp := zero_lt_one.trans_le hx.1.1
  have hs : x 0/x 1 ≤ 1/3 :=
    (div_le_iff₀ hp).mpr (by linarith only [hx.2.2,hp])
  exact ⟨hx.1,⟨(div_pos hx.2.1 hp).ne',hs,
    (abs_of_pos (div_pos hx.2.1 hp)).le.trans (hs.trans (by norm_num))⟩⟩

namespace Extension

variable (h : Extension M E k U L A)
include h

theorem scope : Scope M E k U L A :=
  ⟨one_le_two.trans h.order,fun _ hx hu => h.domain (shell_from_ratio
    (RatioBand.strip_iff.mp hx).1 (RatioBand.strip_iff.mp hx).2.1 hu),h.regular⟩

theorem chart (hx : x ∈ positiveShell) : ClassicalAt L A 1 x :=
  (h.regular.point (h.domain hx)).classical (h.regular.gauge_near h.gauge (h.domain hx))
    h.regular.vacuum (shell_annular hx) h.order

theorem window (hx : x ∈ Round.window 0 (1/5)) (hu : x 0 ≠ 0) :
    NormalizedAt L A x :=
  (h.chart (shell_from_ratio (window_iff.mp hx).1 (window_iff.mp hx).2.1 hu)).toNormalizedAt

theorem atlas (g : Extension N H l V R B) (hp : Joined M N E H)
    (hv : v ∈ rangeV) (hu : u ∈ Ioc 0 (v/5)) : Atlas L R A B 0 u v := by
  have ht (z : Point) : place u v z ∈ positiveShell := ⟨hv,hu⟩
  refine ⟨fun z => (h.chart (ht z)).optical,fun z => (g.chart (ht z)).optical,
    h.regular.vacuum,g.regular.vacuum,
    fun z => (h.chart (ht z)).reserve,fun z => (g.chart (ht z)).reserve,?_⟩
  intro z hz
  refine h.regular.transition g.regular h.gauge g.gauge (h.domain (ht z)) ?_ (hp _ (ht z) ?_)
  · rw [Round.transition]
    exact g.domain (ht _)
  rwa [angle_place]

theorem pair (g : Extension N H l V R B)
    (hp : ∀ᶠ j in atTop, ShellData (M j) (E j) ε)
    (hq : ∀ᶠ j in atTop, ShellData (N j) (H j) ε)
    (hε : 0 ≤ ε) (he : ε ≤ 1/32768) (ht : Face.Common ⟨L,R,A,B⟩) :
    Face.Pair ⟨L,R,A,B⟩ 1 ε :=
  h.scope.pair g.scope h.gauge g.gauge h.order g.order hp hq hε he ht

end Extension
theorem positive_slab
    {M' N' : ℕ → Lorentz} {E' H' : ℕ → Tetrad} {k' l' : ℕ} {U' V' : Set Vec}
    {L' R' : Lorentz} {A' B' : Tetrad}
    (h : Extension M E k U L A) (g : Extension N H l V R B)
    (h' : Extension M' E' k' U' L' A') (g' : Extension N' H' l' V' R' B')
    (hm : Joined M M' E E') (hn : Joined N N' H H')
    (hp : ∀ᶠ j in atTop, ShellData (M j) (E j) ε)
    (hq : ∀ᶠ j in atTop, ShellData (N j) (H j) ε)
    (hp' : ∀ᶠ j in atTop, ShellData (M' j) (E' j) ε)
    (hq' : ∀ᶠ j in atTop, ShellData (N' j) (H' j) ε)
    (hε : 0 ≤ ε) (he : ε ≤ 1/32768)
    (ht : Face.Common ⟨L,R,A,B⟩) (ht' : Face.Common ⟨L',R',A',B'⟩) :
    Slab ⟨L,R,A,B⟩ ⟨L',R',A',B'⟩ 1 ε :=
  ⟨h.pair g hp hq hε he ht,h'.pair g' hp' hq' hε he ht',
    fun _ hv _ hu => ⟨h.atlas h' hm hv hu,g.atlas g' hn hv hu⟩,
    fun _ hx hu => ⟨h.window hx hu,h'.window hx hu,g.window hx hu,g'.window hx hu⟩⟩

end Vacuum.Cap
