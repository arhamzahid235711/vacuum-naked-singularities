module

public import Vacuum.Cap.ShellCollar

/-!
# Selection of the actual unscaled two-chart limits

The assumptions are high estimates on three consecutive normalized
shells, the change of scale between representations of the same
fields, and the chart transition. No metric, frame or transition
of the limiting spacetime is given as data.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Front Set Filter Topology

def Neighbor (M N : ℕ → Lorentz) (E F : ℕ → Tetrad) (c a b : ℝ) (k : ℕ) :=
  ∃ L R A B d n, Twin L R A B a b d n k ∧
    ChangeUnits M L E A c (reach c a b) ∧ ChangeUnits N R F B c (reach c a b)

structure Triple (M N : ℕ → Lorentz) (E F : ℕ → Tetrad)
    (a b d : ℝ) (n k : ℕ) : Prop where
  core : Twin M N E F a b d n (k+2)
  early : Neighbor M N E F 2 a b (k+2)
  late : Neighbor M N E F (1/2) a b (k+2)

variable {M N : ℕ → Lorentz} {E F : ℕ → Tetrad} {a b d c : ℝ} {n k : ℕ}

theorem Neighbor.other (h : Neighbor M N E F c a b k) : Neighbor N M F E c a b k := by
  obtain ⟨L,R,A,B,d,n,hu,he,hf⟩ := h
  exact ⟨R,L,B,A,d,n,hu.other,hf,he⟩

theorem Neighbor.control (h : Neighbor M N E F c a b k) (hc : 0 < c) :
    Controlled M N E F k (reach c a b) := by
  obtain ⟨L,R,A,B,d,n,hu,he,hf⟩ := h
  refine hu.control.units hc (fun _ hy => hy) ?_ he hf
  intro y hy
  change dilate c (changeChart y) ∈ band a b
  rw [← Units.commute]
  exact angular_band hy

namespace Triple

variable (h : Triple M N E F a b d n k)
include h

theorem other : Triple N M F E a b d n k := ⟨h.core.other,h.early.other,h.late.other⟩

theorem control : Controlled M N E F (k+2) (wide a b) :=
  ((h.early.control (by norm_num)).glue h.core.control (reach_closed ..) (band_closed ..)).glue
    (h.late.control (by norm_num)) ((reach_closed ..).union (band_closed ..)) (reach_closed ..)

theorem gauge : Admitted M E (regularBand a b) := by
  intro x hx
  exact h.control.gauge.mono fun _ hj => (hj _ (interior_subset hx.1)).1

theorem joined (hb : 1/5 < b) : Joined M N E F := by
  intro x hx hp
  have ha := h.core.left.lower.trans (show -(1/2:ℝ) ≤ 0 by norm_num)
  filter_upwards [(openBand ..).eventually_mem (through_shell ha hb hx),Switch.here hp]
    with y hy hh
  exact h.control.transition.mono fun _ hj => hj _ (interior_subset hy.1) hh

theorem local_bound {x : Vec} (hx : x ∈ regularBand a b) :
    ∃ K, x ∈ interior K ∧ Coordinates M E (k+2+1) K := by
  obtain ⟨K,hK,hx',hu⟩ := exists_compact_subset (openBand ..) hx
  exact ⟨K,hx',h.control.coordinates _ (fun _ hy => interior_subset (hu hy).1)
    hK (fun _ hy => (hu hy).2)⟩

theorem atlas : FrameAtlas M E k (regularBand a b) := by
  refine ⟨openBand ..,?_,?_,?_⟩
  · intro x hx
    filter_upwards [h.gauge x hx,h.core.left.high] with j hj hp
    exact ⟨hj.null,hp.2.1⟩
  · intro x hx i l
    obtain ⟨K,hh,hr⟩ := h.local_bound hx
    exact ⟨_,hh,(hr.metric i l).patch isOpen_interior interior_subset⟩
  intro x hx i l
  obtain ⟨K,hh,hr⟩ := h.local_bound hx
  exact ⟨_,hh,((hr.frame i l).lower (Nat.le_succ _)).patch isOpen_interior interior_subset⟩

end Triple

theorem dyadic_selection {ι : Type*} [Countable ι]
    {M N : ι → ℕ → Lorentz} {E F : ι → ℕ → Tetrad}
    {k n : ι → ℕ} {a b d : ι → ℝ}
    (h : ∀ i, Triple (M i) (N i) (E i) (F i) (a i) (b i) (d i) (n i) (k i)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∃ L : ι → Lorentz, ∀ i, Realized (M i ∘ σ) (E i ∘ σ) (k i)
        (regularBand (a i) (b i)) (L i) (frameLimit (E i ∘ σ))) ∧
      ∀ i, Crossed (M i ∘ σ) (E i ∘ σ) (k i+2) (zone (a i) (b i)) := by
  obtain ⟨σ,hσ,hL,hc,_⟩ := cross_selection (κ:=Empty) (fun i => (h i).atlas)
    (fun i => shell_trace (h i).core.left) Empty.elim Empty.elim Empty.elim
  exact ⟨σ,hσ,hL,hc⟩

end Vacuum.Cap
