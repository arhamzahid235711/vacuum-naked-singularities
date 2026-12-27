module

public import Vacuum.Geometry.AngularWindow
import Mathlib.Tactic.Abel

/-!
Exact identity on a full normalized annulus. The two integrated
divergences, measured on the recovering unit squares, give the
physical exterior faces, including the signed time faces. No cut
value of a commuted curvature field is prescribed.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical

open Calc MeasureTheory Set Filter Shell Round

variable {a b c d : ℝ} {M N : Lorentz} {E F : Tetrad} {n : ℕ}

theorem Calc.SmoothPiece.smaller {S T : Set Vec} (h : SmoothPiece M E n S)
    (hc : IsCompact T) (ht : T ⊆ S) : SmoothPiece M E n T :=
  ⟨hc,fun _ hx => h.chart _ (ht hx),fun _ hx => h.high _ (ht hx),fun _ hx => h.frame_high _ (ht hx)⟩

namespace Round

theorem to_window (a b : ℝ) : RatioBand.strip a b ⊆ window a b :=
  (window_square a b).symm.subset.trans inter_subset_right

theorem unit_mem (a b : ℝ) : RatioBand.strip a b ⊆ unitSquare :=
  (window_square a b).symm.subset.trans inter_subset_left

abbrev Window (n : ℕ) (M N : Lorentz) (E F : Tetrad) (a b : ℝ) :=
  AngularPiece n M N E F Wedge.ratio (base a) (top b)

theorem part (h : Window n M N E F a b) (ha : a ≤ c) (hb : d ≤ b) (hc : c ≤ d) :
    Window n M N E F c d :=
  ⟨⟨rfl,rfl,rfl,rfl⟩,window_range hc,
    h.front.smaller (Wedge.ratio.strip_compact ..) (window_mono ha hb),
    h.back.smaller (Wedge.ratio.strip_compact ..) (window_mono ha hb),
    h.vacuum,h.other,fun x hx => h.charts x ⟨window_mono ha hb hx.1,hx.2⟩⟩

def annularFaces (a b : ℝ) (M : Lorentz) (X : Vec → Vec) :=
  outerFlux Wedge.ratio Wedge.ratio M M X X (base a) (top 0) (base 0) (top b)

def blendedDiv (n : ℕ) (C : Cutoff) (a b : ℝ) (M : Lorentz) (E : Tetrad) :=
  ∫ x, M.divergence (hierarchy n C M E) x ∂blended (M.volumeOn (RatioBand.strip a b))

theorem blended_add (h : SmoothPiece M E n (RatioBand.strip a b))
    (ha : a ≤ 0) (hb : 0 ≤ b) (C : Cutoff) :
    blendedDiv n C a b M E = blendedDiv n C a 0 M E + blendedDiv n C 0 b M E := by
  have hi := (h.hierarchy_integrable C).mono_measure (blended_le _)
  rw [blended_volume ha hb] at hi
  rw [blendedDiv,blended_volume ha hb,integral_add_measure
    (hi.mono_measure (Measure.le_add_right le_rfl))
    (hi.mono_measure (Measure.le_add_left le_rfl))]
  rfl

theorem window_gauss (h : Window n M N E F a b)
    (hs : b ≤ 0 ∨ 0 ≤ a) (C : Cutoff) :
    blendedDiv n C a b M E + blendedDiv n C a b N F =
      timeNet Wedge.ratio M (hierarchy n C M E) (base a) (top b) +
      timeNet Wedge.ratio N (hierarchy n C N F) (base a) (top b) := by
  have hh := h.blended_gauss hs C
  change (∫ x, M.divergence (hierarchy n C M E) x
      ∂blended ((M.volumeOn (window a b)).restrict unitSquare)) +
    (∫ x, N.divergence (hierarchy n C N F) x
      ∂blended ((N.volumeOn (window a b)).restrict unitSquare)) = _ at hh
  rw [window_volume,window_volume] at hh
  exact hh

theorem annular_gauss (h : Window n M N E F a b)
    (ha : a ≤ 0) (hb : 0 ≤ b) (C : Cutoff) :
    blendedDiv n C a b M E + blendedDiv n C a b N F =
      annularFaces a b M (hierarchy n C M E) + annularFaces a b N (hierarchy n C N F) := by
  have hs := h.front.smaller (RatioBand.compact _ _) (to_window a b)
  have ht := h.back.smaller (RatioBand.compact _ _) (to_window a b)
  rw [blended_add hs ha hb,blended_add ht ha hb,add_add_add_comm,
    window_gauss (part h le_rfl hb ha) (.inl le_rfl),
    window_gauss (part h ha le_rfl hb) (.inr le_rfl),add_add_add_comm,
    outer_cancel _ _ (window_match M _ a b),outer_cancel _ _ (window_match N _ a b)]
  rfl

end Round
end Vacuum.Geometry.Spin.Spherical
