module

public import Vacuum.Cap.Track

/-! Products, linear maps and nonlinear composition of moving jets. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Set Filter Topology

namespace Track

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k : ℕ} {y : ℕ → Vec} {x : Vec}
    {F G : ℕ → Vec → E} {f g : Vec → E}

theorem build (hs : ∀ᶠ j in atTop, ContDiffAt ℝ k (F j) (y j))
    (ht : ContDiffAt ℝ k f x)
    (hv : Tendsto (fun j => F j (y j)) atTop (𝓝 (f x)))
    (hd : ∀ m : ℕ, k = m+1 →
      ∀ i, Track m y x (fun j => D (axis i) (F j)) (D (axis i) f)) :
    Track k y x F f := by
  cases k with
  | zero => exact zero (by simpa using hs) (by simpa using ht) hv
  | succ k => exact step hs ht hv (hd k rfl)

theorem add (h : Track k y x F f) (r : Track k y x G g) :
    Track k y x (fun j z => F j z + G j z) (fun z => f z + g z) := by
  induction k using Nat.strong_induction_on generalizing F f G g with
  | ind k ih =>
    apply build ((h.source.and r.source).mono fun _ hh => hh.1.add hh.2)
      (h.target.add r.target) (h.values.add r.values)
    rintro m rfl i
    apply (ih m (Nat.lt_succ_self m) (h.axisD i) (r.axisD i)).congr
    · filter_upwards [h.source_diff,r.source_diff] with j hj rj
      exact (hj.and rj).mono fun _ hx => (D_add _ hx.1 hx.2).symm
    exact (h.target_diff.and r.target_diff).mono fun _ hx => (D_add _ hx.1 hx.2).symm

theorem apply {A : ℕ → Vec → E →L[ℝ] H} {a : Vec → E →L[ℝ] H}
    (ha : Track k y x A a) (h : Track k y x F f) :
    Track k y x (fun j z => A j z (F j z)) (fun z => a z (f z)) := by
  induction k using Nat.strong_induction_on generalizing F f A a with
  | ind k ih =>
    apply build ((ha.source.and h.source).mono fun _ hh => hh.1.clm_apply hh.2)
      (ha.target.clm_apply h.target) (eval_limit ha.values h.values)
    rintro m rfl i
    apply ((ih m (Nat.lt_succ_self m) (ha.axisD i) (h.reduce (Nat.le_succ _))).add
      (ih m (Nat.lt_succ_self m) (ha.reduce (Nat.le_succ _)) (h.axisD i))).congr
    · filter_upwards [ha.source_diff,h.source_diff] with j hj rj
      exact (hj.and rj).mono fun _ hx => (D_apply _ hx.1 hx.2).symm
    exact (ha.target_diff.and h.target_diff).mono fun _ hx => (D_apply _ hx.1 hx.2).symm

theorem linear (h : Track k y x F f) (L : E →L[ℝ] H) :
    Track k y x (fun j z => L (F j z)) (fun z => L (f z)) :=
  (const L).apply h

theorem neg (h : Track k y x F f) :
    Track k y x (fun j z => -F j z) (fun z => -f z) :=
  h.linear (-(ContinuousLinearMap.id ℝ E))

theorem sub (h : Track k y x F f) (r : Track k y x G g) :
    Track k y x (fun j z => F j z - G j z) (fun z => f z - g z) := by
  simp only [sub_eq_add_neg]
  exact h.add r.neg

theorem prod {J : ℕ → Vec → H} {j : Vec → H} (h : Track k y x F f)
    (r : Track k y x J j) :
    Track k y x (fun p z => (F p z,J p z)) (fun z => (f z,j z)) := by
  let A := (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] H)
  let B := (0 : H →L[ℝ] E).prod (ContinuousLinearMap.id ℝ H)
  have ha := (h.linear A).add (r.linear B)
  simpa [A,B] using ha

theorem comp {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {J : ℕ → Vec → P} {j : Vec → P}
    {g : P → Q} (h : Track k y x J j) (hg : ContDiffAt ℝ k g (j x)) :
    Track k y x (fun p => g ∘ J p) (g ∘ j) := by
  induction k using Nat.strong_induction_on generalizing Q with
  | ind k ih =>
    have he := h.values.eventually (hg.eventually (by simp))
    apply build ((he.and h.source).mono fun _ hh => hh.1.comp _ hh.2)
      (hg.comp _ h.target) (hg.continuousAt.tendsto.comp h.values)
    rintro m rfl i
    have hd := ih m (Nat.lt_succ_self m) (g := fderiv ℝ g) (h.reduce (Nat.le_succ m))
      (hg.fderiv_right (by simp))
    apply (hd.apply (h.axisD i)).congr
    · filter_upwards [he,h.source,h.source_diff] with p hp hj ha
      have hc := hj.continuousAt.eventually (hp.eventually (by simp))
      exact (hc.and ha).mono fun _ hz =>
        (D_comp _ (hz.1.differentiableAt (by simp)) hz.2).symm
    have hc := h.target.continuousAt.eventually (hg.eventually (by simp))
    exact (hc.and h.target_diff).mono fun _ hz =>
      (D_comp _ (hz.1.differentiableAt (by simp)) hz.2).symm

end Track
end Vacuum.Cap
