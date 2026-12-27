module

public import Vacuum.Cap.Radial

/-! Every admissible coordinate word on every patch has the modulus
needed for simultaneous extraction. Central or regular annular patches
use all coordinate words. A transverse patch uses tangential words and
one weighted normal derivative. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Set Filter Topology

def Admits (edge : Bool) (k : ℕ) (w : List (Fin 4)) : Prop :=
  w.length ≤ k ∧ (edge = true → 0 ∉ w)

theorem admits_nil (edge : Bool) (k : ℕ) : Admits edge k [] := by simp [Admits]

/-- The local size assumptions on one scalar component. The start of the
tail, the bound, and the retained differentiation order can vary with
each physical tile, component and word. -/
structure Patch (edge : Bool) (k : ℕ) (f : ℕ → Vec → ℝ) (U : Set Vec) : Prop where
  openSet : IsOpen U
  regular : ∀ᶠ n in atTop, ∀ z ∈ U, ContDiffAt ℝ (k+1 : ℕ) (f n) z
  bound : ∀ w, Admits edge k w → ∃ A ≥ 0, ∀ᶠ n in atTop, ∀ z ∈ U,
    |jet w (f n) z| ≤ A ∧
    (∀ i, (edge = true → i ≠ 0) → |jet (i :: w) (f n) z| ≤ A) ∧
    (edge = true → Normal (jet w (f n)) A z)

namespace Patch

variable {edge : Bool} {k : ℕ} {f : ℕ → Vec → ℝ} {U : Set Vec} {w : List (Fin 4)}

theorem subseq (h : Patch edge k f U) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    Patch edge k (f ∘ σ) U := by
  refine ⟨h.openSet, hσ.tendsto_atTop.eventually h.regular, fun v hv => ?_⟩
  obtain ⟨M,hM,hb⟩ := h.bound v hv
  exact ⟨M,hM,hσ.tendsto_atTop.eventually hb⟩

theorem diff (h : Patch edge k f U) (hw : Admits edge k w) :
    ∀ᶠ n in atTop, ∀ z ∈ U, DifferentiableAt ℝ (jet w (f n)) z := by
  filter_upwards [h.regular] with n hn z hz
  have hw' := hw.1
  exact (jet_regular (m := 1) w (hn z hz) (by omega)).differentiableAt (by simp)

theorem modulus (h : Patch edge k f U) (hw : Admits edge k w) :
    Oscillation (fun n => jet w (f n)) U := by
  obtain ⟨A,hA,hb⟩ := h.bound w hw
  refine Oscillation.of_radial (fun x hx =>
    ⟨A,hb.mono fun n hn => (hn x hx).1⟩) (fun x hx => ?_)
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.1 h.openSet x hx
  by_cases H : edge = true ∧ x 0 ≠ 0
  · let a := |x 0|/2
    have ha : 0 < a := half_pos (abs_pos.mpr H.2)
    let B := A * (1 + a ^ (-1/3 : ℝ))
    have hab : A ≤ B := le_mul_of_one_le_right hA (le_add_of_nonneg_right (by positivity))
    refine ⟨B, hA.trans hab, min r a, lt_min hr ha, ?_⟩
    filter_upwards [h.diff hw,hb] with n hd hn z hz
    obtain ⟨hzr,hza⟩ := lt_min_iff.mp (Metric.mem_ball.mp hz)
    have hu := hr' (Metric.mem_ball.mpr hzr)
    refine ⟨hd z hu, fun i _ => ?_, fun he => (H.2 he).elim⟩
    by_cases hi : i = 0
    · subst i
      have hd0 : |z 0 - x 0| < a := by
        rw [dist_eq_norm_sub] at hza
        simpa using (lt_of_le_of_lt (norm_le_pi_norm (z-x) 0) hza)
      have hz0 : a ≤ |z 0| := by
        unfold a at *
        linarith [abs_sub_abs_le_abs_sub (x 0) (z 0), abs_sub_comm (x 0) (z 0)]
      have h0 := (hn z hu).2.2 H.1 (abs_pos.mp (ha.trans_le hz0))
      exact h0.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (Real.rpow_le_rpow_of_nonpos ha hz0 (by norm_num))) hA)
    · exact ((hn z hu).2.1 i fun _ => hi).trans hab
  · refine ⟨A,hA,r,hr,?_⟩
    filter_upwards [h.diff hw,hb] with n hd hn z hz
    have hu := hr' hz
    refine ⟨hd z hu, fun i hi => (hn z hu).2.1 i (fun he => hi.resolve_right
      (fun hx' => H ⟨he,hx'⟩)), fun _ => ?_⟩
    by_cases he : edge = true
    · exact (hn z hu).2.2 he
    · intro _
      exact ((hn z hu).2.1 0 (by simp [he])).trans
        (le_mul_of_one_le_right hA (le_add_of_nonneg_right (by positivity)))

end Patch

/-- Limits are recorded only on open physical coordinate patches. -/
structure Limits (edge : Bool) (k : ℕ) (f : ℕ → Vec → ℝ) (U : Set Vec)
    (g : List (Fin 4) → Vec → ℝ) : Prop where
  bounds : Patch edge k f U
  tends : ∀ w, Admits edge k w →
    TendstoLocallyUniformlyOn (fun n => jet w (f n)) (g w) atTop U

/-- A common extraction, in the original marked labels. -/
theorem extract {ι : Type*} [Countable ι] {f : ι → ℕ → Vec → ℝ}
    {U : ι → Set Vec} {edge : ι → Bool} {k : ι → ℕ}
    (h : ∀ i, Patch (edge i) (k i) (f i) (U i)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : ι → List (Fin 4) → Vec → ℝ,
      ∀ i, Limits (edge i) (k i) (f i ∘ σ) (U i) (g i) := by
  classical
  let I := Σ i, {w // Admits (edge i) (k i) w}
  let F (n : ℕ) (p : I) := jet p.2.1 (f p.1 n)
  obtain ⟨σ,hσ,G,hG⟩ := atlasSubsequence F (fun p => U p.1)
    (fun p => (h p.1).modulus p.2.2)
  let g (i : ι) (w : List (Fin 4)) :=
    if hw : Admits (edge i) (k i) w then G ⟨i,w,hw⟩ else (fun _ => 0)
  refine ⟨σ,hσ,g, fun i => ⟨(h i).subseq hσ, fun w hw => ?_⟩⟩
  simpa only [g, dite_eq_left hw, Function.comp_apply, F] using hG ⟨i,w,hw⟩

end Vacuum.Cap
