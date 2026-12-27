module

public import Vacuum.Cap.Slice

/-!
The limit word family consists exactly of the classical derivatives
off the front and of the actual tangential derivatives up to and on it.
In particular the high finite orders are obtained from the input order,
rather than postulated for the limit spacetime.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Set Filter Topology

namespace Limits

variable {edge : Bool} {k : ℕ} {f : ℕ → Vec → ℝ} {U : Set Vec}
    {g : List (Fin 4) → Vec → ℝ} {w : List (Fin 4)}

theorem word_regularity (h : Limits edge k f U g) (hw : Admits edge k w)
    {m : ℕ} (hm : m + w.length ≤ k) (r : ℝ) :
    ContDiffOn ℝ m (g w ∘ slice edge r) (slice edge r ⁻¹' U) := by
  induction m generalizing w with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact (h.cont hw).comp (slice_cont edge r).continuousOn fun _ hz => hz
  | succ m ih =>
    let V := slice edge r ⁻¹' U
    have hU : IsOpen V := h.bounds.openSet.preimage (slice_cont edge r)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    have hk : w.length < k := by omega
    refine ⟨fun x hx => (h.derivative hw hk hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have hc (i : Fin 4) (hi : edge = true → i ≠ 0) :
        ContDiffOn ℝ m (fun x => g (i :: w) (slice edge r x) • coord i) V := by
      have hiw : Admits edge k (i :: w) :=
        ⟨hk, fun e => by simp [Ne.symm (hi e),hw.2 e]⟩
      exact (ih hiw (by simp; omega)).smul contDiffOn_const
    have h0 : ContDiffOn ℝ m
        (fun x => (if edge then (0 : ℝ) else g (0 :: w) (slice edge r x)) • coord 0) V := by
      cases edge
      · exact hc 0 (by simp)
      · simp only [ite_true,zero_smul]
        exact contDiffOn_const
    apply (((h0.add (hc 1 (by simp))).add (hc 2 (by simp))).add (hc 3 (by simp))).congr
    exact fun x hx => (h.derivative hw hk hx).fderiv

theorem regular (h : Limits edge k f U g) (r : ℝ) :
    ContDiffOn ℝ k (g [] ∘ slice edge r) (slice edge r ⁻¹' U) :=
  h.word_regularity (admits_nil _ _) (by simp) r

theorem identify (h : Limits edge k f U g) (hw : Admits edge k w) (r : ℝ) :
    EqOn (jet w (g [] ∘ slice edge r)) (g w ∘ slice edge r) (slice edge r ⁻¹' U) := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons i w ih =>
    have hw' : Admits edge k w := by
      refine ⟨Nat.le_of_succ_le hw.1, fun he hx => hw.2 he (List.mem_cons_of_mem i hx)⟩
    have hi : edge = true → i ≠ 0 := fun he hi => hw.2 he (by simp [hi])
    have hU := h.bounds.openSet.preimage (slice_cont edge r)
    intro x hx
    have heq := D_congr (eventually_of_mem (hU.mem_nhds hx)
      (fun y hy => ih hw' hy)) (axis i)
    rw [jet_cons, heq, D, (h.derivative hw' hw.1 hx).fderiv, gradient_axis _ _ hi]
    rfl

theorem smoothOn {g : List (Fin 4) → Vec → ℝ} (h : Limits false k f U g) :
    ContDiffOn ℝ k (g []) U := by
  simpa [slice_false] using h.regular 0

theorem ordinary {g : List (Fin 4) → Vec → ℝ} (h : Limits false k f U g)
    (hw : w.length ≤ k) :
    TendstoLocallyUniformlyOn (fun n => jet w (f n)) (jet w (g [])) atTop U := by
  have ha : Admits false k w := ⟨hw, by simp⟩
  refine (h.tends w ha).congr_right ?_
  simpa [slice_false] using (h.identify ha 0).symm

theorem trace (h : Limits edge k f U g) (hw : Admits edge k w) {x : Vec} (hx : x ∈ U)
    {y : ℕ → Vec} (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => jet w (f n) (y n)) atTop
      (𝓝 (jet w (g [] ∘ slice edge (x 0)) x)) := by
  have hx' : slice edge (x 0) x ∈ U := by simpa
  rw [h.identify hw (x 0) hx', Function.comp_apply, slice_self]
  exact h.moving hw hx hy

end Limits

/-- Agreement of limits on overlaps follows even when the transition
depends on the approximation. -/
theorem overlap {edge edge' : Bool} {k k' : ℕ}
    {f f' : ℕ → Vec → ℝ} {U U' : Set Vec} {g g' : List (Fin 4) → Vec → ℝ}
    (h : Limits edge k f U g) (h' : Limits edge' k' f' U' g')
    {x x' : Vec} (hx : x ∈ U) (hx' : x' ∈ U')
    {y y' : ℕ → Vec} (hy : Tendsto y atTop (𝓝 x)) (hy' : Tendsto y' atTop (𝓝 x'))
    (he : ∀ᶠ n in atTop, f n (y n) = f' n (y' n)) :
    g [] x = g' [] x' :=
  tendsto_nhds_unique ((h.moving (admits_nil _ _) hx hy).congr' he)
    (h'.moving (admits_nil _ _) hx' hy')

end Vacuum.Cap
