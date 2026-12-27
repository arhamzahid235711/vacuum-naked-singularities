module

public import Vacuum.Flow.Comparison

/-!
# Simultaneous solution on a compact angular patch

The same constants control every direction. The initial values may
differ even when the limiting comparison region is an exterior region.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {X : Type*} {U : Set X} {S : Set E} {a b r ε : ℝ} {K L : ℝ≥0}
  {u v : ℝ → X → E} {f g : ℝ → E → E} {p q : X → E}

abbrev strip (a b : ℝ) (U : Set X) := Icc a b ×ˢ U

structure Bunch (a b : ℝ) (U : Set X) (S : Set E) (f : ℝ → E → E)
    (p : X → E) (u : ℝ → X → E) : Prop where
  initial : ∀ x ∈ U, u a x = p x
  solution : ∀ x ∈ U, Solves f a b (fun t => u t x)
  inside : MapsTo (Function.uncurry u) (strip a b U) S

namespace Bunch

theorem mem (h : Bunch a b U S f p u) {t : ℝ} (ht : t ∈ Icc a b)
    {x : X} (hx : x ∈ U) : u t x ∈ S := h.inside (show (t,x) ∈ strip a b U from ⟨ht,hx⟩)

theorem comparison (h : Bunch a b U S f p u) (h' : Bunch a b U S g q v)
    (hl : ∀ t ∈ Icc a b, LipschitzOnWith K (g t) S) (he : 0 ≤ ε)
    (hp : ∀ x ∈ U, dist (p x) (q x) ≤ ε)
    (hd : ∀ z ∈ strip a b S, dist (Function.uncurry f z) (Function.uncurry g z) ≤ ε)
    (z : ℝ × X) (hz : z ∈ strip a b U) :
    dist (Function.uncurry u z) (Function.uncurry v z) ≤ factor K (b-a) * ε := by
  have hu := h.solution z.2 hz.2
  have hv := h'.solution z.2 hz.2
  exact hu.compare hv (fun t ht => h.mem ht hz.2)
    (fun t ht => h'.mem ht hz.2) hl he
    (by rw [h.initial _ hz.2,h'.initial _ hz.2]; exact hp _ hz.2)
    (fun t ht => hd (t,u t z.2) ⟨ht,h.mem ht hz.2⟩) _ hz.1

theorem exists_close [CompleteSpace E] (h : Bunch a b U S f p u)
    (hab : a ≤ b) (hr : 0 < r)
    (hs : ∀ z ∈ strip a b U, closedBall (Function.uncurry u z) r ⊆ S)
    (hc : ContinuousOn (Function.uncurry g) (strip a b S))
    (hb : ∀ t ∈ Icc a b, ∀ y ∈ S, ‖g t y‖ ≤ L)
    (hl : ∀ t ∈ Icc a b, LipschitzOnWith K (g t) S)
    (he : 0 ≤ ε) (hε : factor (K*2:ℝ≥0) (b-a) * ε ≤ r)
    (hp : ∀ x ∈ U, dist (p x) (q x) ≤ ε)
    (hd : ∀ z ∈ strip a b S, dist (Function.uncurry f z) (Function.uncurry g z) ≤ ε) :
    ∃ v, Bunch a b U S g q v := by
  have hx : ∀ x, ∃ w : ℝ → E, x ∈ U →
      w a = q x ∧ Solves g a b w ∧ MapsTo w (Icc a b) S := by
    intro x
    by_cases hu : x ∈ U
    · obtain ⟨w,hi,hw,hm,_⟩ := continue_in_tube hab hr (h.solution x hu)
        (fun t ht => hs (t,x) ⟨ht,hu⟩) hc hb hl he hε (y := q x)
        (by rw [h.initial _ hu]; exact hp _ hu)
        (fun t ht => hd (t,u t x) ⟨ht,h.mem ht hu⟩)
      exact ⟨w,fun _ => ⟨hi,hw,hm⟩⟩
    exact ⟨fun _ => q x,fun he => (hu he).elim⟩
  choose W hW using hx
  exact ⟨fun t x => W x t,fun x hx => (hW x hx).1,fun x hx => (hW x hx).2.1,
    fun z hz => (hW z.2 hz.2).2.2 hz.1⟩

variable {ι : Type*} {l : Filter ι} {F : ι → ℝ → E → E} {P : ι → X → E}
    {Y : ι → ℝ → X → E}

theorem uniform (h : Bunch a b U S f p u) (hab : a ≤ b)
    (hy : ∀ᶠ i in l, Bunch a b U S (F i) (P i) (Y i))
    (hl : ∀ᶠ i in l, ∀ t ∈ Icc a b, LipschitzOnWith K (F i t) S)
    (hp : TendstoUniformlyOn P p l U)
    (hd : TendstoUniformlyOn (fun i => Function.uncurry (F i))
      (Function.uncurry f) l (strip a b S)) :
    TendstoUniformlyOn (fun i => Function.uncurry (Y i)) (Function.uncurry u)
      l (strip a b U) := by
  refine tendstoUniformlyOn_iff.mpr ?_
  intro ε he
  have hA := factor_pos K.coe_nonneg (sub_nonneg.mpr hab)
  have hh := div_pos (half_pos he) hA
  filter_upwards [hy,hl,tendstoUniformlyOn_iff.mp hp _ hh,tendstoUniformlyOn_iff.mp hd _ hh]
    with i hi hl' hp' hd' z hz
  refine (h.comparison hi hl' hh.le (fun x hx => (hp' x hx).le)
    (fun y hy => (hd' y hy).le) _ hz).trans_lt ?_
  rw [mul_div_cancel₀ _ hA.ne']
  exact half_lt_self he

theorem stable [CompleteSpace E] (h : Bunch a b U S f p u) (hab : a ≤ b) (hr : 0 < r)
    (hs : ∀ z ∈ strip a b U, closedBall (Function.uncurry u z) r ⊆ S)
    (hc : ∀ᶠ i in l, ContinuousOn (Function.uncurry (F i)) (strip a b S))
    (hb : ∀ᶠ i in l, ∀ t ∈ Icc a b, ∀ y ∈ S, ‖F i t y‖ ≤ L)
    (hl : ∀ᶠ i in l, ∀ t ∈ Icc a b, LipschitzOnWith K (F i t) S)
    (hp : TendstoUniformlyOn P p l U)
    (hd : TendstoUniformlyOn (fun i => Function.uncurry (F i))
      (Function.uncurry f) l (strip a b S)) :
    ∃ Y : ι → ℝ → X → E, (∀ᶠ i in l, Bunch a b U S (F i) (P i) (Y i)) ∧
      TendstoUniformlyOn (fun i => Function.uncurry (Y i))
        (Function.uncurry u) l (strip a b U) := by
  have hA := factor_pos (K*2 : ℝ≥0).coe_nonneg (sub_nonneg.mpr hab)
  have hh := div_pos hr hA
  have hw : ∀ᶠ i in l, ∃ y, Bunch a b U S (F i) (P i) y := by
    filter_upwards [hc,hb,hl,tendstoUniformlyOn_iff.mp hp _ hh,
      tendstoUniformlyOn_iff.mp hd _ hh] with i hci hbi hli hpi hdi
    exact h.exists_close hab hr hs hci hbi hli hh.le (mul_div_cancel₀ _ hA.ne').le
      (fun _ hx => (hpi _ hx).le) (fun _ hx => (hdi _ hx).le)
  choose! Y hY using show ∀ i, (∃ y, Bunch a b U S (F i) (P i) y) →
    ∃ y, Bunch a b U S (F i) (P i) y from fun _ hx => hx
  have he := hw.mono fun i hi => hY i hi
  exact ⟨Y,he,h.uniform hab he hl hp hd⟩

end Bunch
end Vacuum.Flow
