module

public import Vacuum.Cap.ActualSlab

/-!
# End the high annular estimates exactly at the seam

The central construction keeps the polar chart near q=2/3. Its
ordinary compact regularity there is enough for the open extension
at s=1/5. No high integral estimate beyond that ratio is used.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Set Filter Topology Comparison

def seamCut : Set Vec := {x | x 1 ∈ rangeV ∧ x 0 = x 1 / 5}

structure PolarCollar (M N : ℕ → Lorentz) (E F : ℕ → Tetrad) (k : ℕ)
    (V : Set Vec) : Prop where
  regular : IsOpen V
  seam : seamCut ⊆ V
  left : Admitted M E V
  right : Admitted N F V
  transition : ∀ x ∈ V, ∀ᶠ j in atTop, joined (M j) (N j) (E j) (F j) (x 0) (x 1)
  coordinates : ∀ x ∈ V, ∃ K, x ∈ interior K ∧
    Coordinates M E (k+3) K ∧ Coordinates N F (k+3) K

def collared (a : ℝ) (V : Set Vec) := regularBand a (1/5) ∪ V

variable {M N : ℕ → Lorentz} {E F : ℕ → Tetrad} {a d : ℝ} {n k : ℕ}
  {V : Set Vec} {x : Vec} (p : PolarCollar M N E F k V)
include p

theorem PolarCollar.other : PolarCollar N M F E k V := by
  refine ⟨p.regular,p.seam,p.right,p.left,?_,?_⟩
  · exact fun _ hx => (p.transition _ hx).mono fun _ hj => Switch.reverse hj
  intro x hx
  obtain ⟨K,hk,hl,hr⟩ := p.coordinates x hx
  exact ⟨K,hk,hr,hl⟩

theorem PolarCollar.covers (ha : a ≤ 0) : positiveShell ⊆ collared a V := by
  intro y hy
  rcases lt_or_eq_of_le hy.2.2 with hh|hh
  · have hp := zero_lt_one.trans_le hy.1.1
    have hs : y 0/y 1 < 1/5 := (div_lt_iff₀ hp).mpr (by linarith)
    exact .inl ⟨covered ⟨by linarith [hy.1.1],by linarith [hy.1.2]⟩
      ⟨ha.trans_lt (div_pos hy.2.1 hp),hs⟩,hy.2.1.ne'⟩
  exact .inr (p.seam ⟨hy.1,hh⟩)

variable (h : Triple M N E F a (1/5) d n k)
include h

theorem PolarCollar.gauge : Admitted M E (collared a V) := by
  intro y hy
  exact hy.elim (h.gauge y) (p.left y)

theorem PolarCollar.join : Joined M N E F := by
  have ho := (openBand a (1/5)).union p.regular
  have hs := p.covers (a:=a) (by linarith [h.core.left.lower])
  intro y hy hp
  filter_upwards [ho.eventually_mem (hs hy),Switch.here hp] with z hz hh
  rcases hz with hz|hz
  · exact h.control.transition.mono fun _ hj => hj _ (interior_subset hz.1) hh
  filter_upwards [p.transition z hz] with j hj
  simpa only [place_angles] using hj _ hh

theorem PolarCollar.atlas : FrameAtlas M E k (collared a V) := by
  refine ⟨(openBand ..).union p.regular,?_,?_,?_⟩
  · intro y hy
    filter_upwards [p.gauge h y hy,h.core.left.high] with j hj hr
    exact ⟨hj.null,hr.2.1⟩
  · rintro y (hy|hy) i l
    · exact h.atlas.metric _ hy i l
    obtain ⟨K,hk,hp,_⟩ := p.coordinates _ hy
    exact ⟨_,hk,(hp.metric i l).patch isOpen_interior interior_subset⟩
  rintro y (hy|hy) i l
  · exact h.atlas.frame _ hy i l
  obtain ⟨K,hk,hp,_⟩ := p.coordinates _ hy
  exact ⟨_,hk,((hp.frame i l).lower (Nat.le_succ _)).patch isOpen_interior interior_subset⟩

end Vacuum.Cap
