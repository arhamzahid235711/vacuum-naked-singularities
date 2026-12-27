module

public import Vacuum.Flow.Angular
public import Vacuum.Clock.Uniform

/-!
# Uniform convergence through a finite order of state derivatives

The first jet includes the value. Iterating the operation therefore
records every order through n. A time variable is kept external to
the differential. Neither time regularity of the highest derivative
beyond continuity nor analyticity of any kind is needed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow

universe u
variable {ι : Type*} {l : Filter ι} {X Y E V : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} {S : Set X} {U : Set Y}
    {F G : ι → ℝ → X → E} {f g : ℝ → X → E} {n : ℕ}

def first (f : ℝ → X → E) (t : ℝ) (x : X) := (f t x,fderiv ℝ (f t) x)

structure Base (l : Filter ι) (a b : ℝ) (S : Set X) (F : ι → ℝ → X → E)
    (f : ℝ → X → E) : Prop where
  ref : ContinuousOn (Function.uncurry f) (strip a b S)
  app : ∀ᶠ i in l, ContinuousOn (Function.uncurry (F i)) (strip a b S)
  limit : TendstoUniformlyOn (fun i => Function.uncurry (F i))
    (Function.uncurry f) l (strip a b S)

def Active (a b : ℝ) (S : Set X) (f : ℝ → X → E) : Prop :=
  ∀ t ∈ Icc a b, ∀ x ∈ S, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (f t) y

def Jets (l : Filter ι) (a b : ℝ) (S : Set X) :
    ℕ → {E : Type u} → [NormedAddCommGroup E] → [NormedSpace ℝ E] →
    (ι → ℝ → X → E) → (ℝ → X → E) → Prop
  | 0, _, _, _, F, f => Base l a b S F f
  | n+1, _, _, _, F, f => Base l a b S F f ∧ Active a b S f ∧
    (∀ᶠ i in l, Active a b S (F i)) ∧ Jets l a b S n (fun i => first (F i)) (first f)

omit [NormedSpace ℝ X] [NormedSpace ℝ E] in
theorem Base.mono (h : Base l a b S F f) {T : Set X} (ht : T ⊆ S) :
    Base l a b T F f := by
  have hm : strip a b T ⊆ strip a b S := fun _ hz => ⟨hz.1,ht hz.2⟩
  exact ⟨h.ref.mono hm,h.app.mono fun _ hi => hi.mono hm,h.limit.mono hm⟩

namespace Jets

theorem zero : Jets l a b S 0 F f ↔ Base l a b S F f := by rw [Jets]

theorem succ : Jets l a b S (n+1) F f ↔ Base l a b S F f ∧ Active a b S f ∧
    (∀ᶠ i in l, Active a b S (F i)) ∧
      Jets l a b S n (fun i => first (F i)) (first f) := by rw [Jets]

theorem base (h : Jets l a b S n F f) : Base l a b S F f := by
  cases n with
  | zero => exact zero.mp h
  | succ _ => exact (succ.mp h).1

theorem lower (h : Jets l a b S (n+1) F f) :
    Jets l a b S n (fun i => first (F i)) (first f) :=
  (succ.mp h).2.2.2

theorem mono (h : Jets l a b S n F f) {T : Set X} (ht : T ⊆ S) :
    Jets l a b T n F f := by
  induction n generalizing E with
  | zero => exact zero.mpr (h.base.mono ht)
  | succ n ih =>
    obtain ⟨_,hr,hi,hl⟩ := succ.mp h
    exact succ.mpr ⟨h.base.mono ht,fun _ ha _ hb => hr _ ha _ (ht hb),
      hi.mono fun _ h' _ ha _ hb => h' _ ha _ (ht hb),ih hl⟩

theorem fields {F : ι → ℝ → X → X} {f : ℝ → X → X}
    (h : Jets l a b S (n+1) F f) : Converges l a b S F f := by
  obtain ⟨h0,h1,h2,h3⟩ := succ.mp h
  have hu := h3.base
  refine ⟨⟨h0.ref,fun _ ht _ hx => (h1 _ ht _ hx).self_of_nhds,hu.ref.snd⟩,
    ?_,h0.limit,?_⟩
  · filter_upwards [h0.app,h2,hu.app] with i hi hi' hd
    exact ⟨hi,fun _ ht _ hx => (hi' _ ht _ hx).self_of_nhds,hd.snd⟩
  · apply tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [tendstoUniformlyOn_iff.mp hu.limit _ he] with i hi z hz
    exact lt_of_le_of_lt (le_max_right _ _) (show max (dist (f z.1 z.2) (F i z.1 z.2))
      (dist (D f z.1 z.2) (D (F i) z.1 z.2)) < ε from by
        have hh := hi z hz
        rw [Prod.dist_eq] at hh
        exact hh)

end Jets

def Agree (a b : ℝ) (S : Set X) (f g : ℝ → X → E) : Prop :=
  ∀ t ∈ Icc a b, ∀ x ∈ S, f t =ᶠ[𝓝 x] g t

theorem Agree.first_eq (h : Agree a b S f g) :
    Agree a b S (first f) (first g) := by
  intro t ht x hx
  filter_upwards [(h t ht x hx).eventuallyEq_nhds] with y he
  exact Prod.ext he.eq_of_nhds he.fderiv_eq

omit [NormedSpace ℝ X] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem Agree.onStrip (h : Agree a b S f g) :
    EqOn (Function.uncurry f) (Function.uncurry g) (strip a b S) :=
  fun _ hz => (h _ hz.1 _ hz.2).eq_of_nhds

theorem Agree.active (h : Agree a b S f g) (hf : Active a b S f) :
    Active a b S g := by
  intro t ht x hx
  filter_upwards [hf t ht x hx,(h t ht x hx).eventuallyEq_nhds] with y hd he
  exact hd.congr_of_eventuallyEq he.symm

omit [NormedSpace ℝ X] [NormedSpace ℝ E] in
theorem Base.congr (h : Base l a b S F f) (hf : Agree a b S f g)
    (hF : ∀ᶠ i in l, Agree a b S (F i) (G i)) :
    Base l a b S G g :=
  ⟨h.ref.congr hf.onStrip.symm,(h.app.and hF).mono fun _ hi =>
    hi.1.congr hi.2.onStrip.symm,
    (h.limit.congr_right hf.onStrip).congr (hF.mono fun _ hi => hi.onStrip)⟩

theorem Jets.congr (h : Jets l a b S n F f) (hf : Agree a b S f g)
    (hF : ∀ᶠ i in l, Agree a b S (F i) (G i)) :
    Jets l a b S n G g := by
  induction n generalizing E with
  | zero => exact Jets.zero.mpr (h.base.congr hf hF)
  | succ n ih =>
    obtain ⟨h0,h1,h2,h3⟩ := Jets.succ.mp h
    exact Jets.succ.mpr ⟨h0.congr hf hF,hf.active h1,
      (hF.and h2).mono fun _ hi => hi.1.active hi.2,
      ih h3 hf.first_eq (hF.mono fun _ hi => hi.first_eq)⟩

end Vacuum.Flow
