module

public import Vacuum.Flow.Joint

/-!
# Joint convergence for a solved field and its angular variation

All evaluations of the right hand side are made at the respective
solutions. The compactness step is taken in the fixed state cylinder.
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

variable {K L : Set X} {S : Set E} {f : ℝ → E → E} {F : ι → ℝ → E → E}
  {p : X → E} {P : ι → X → E} {y : ℝ → X → E} {Z : ι → ℝ → X → E}

def speed (f : ℝ → E → E) (y : ℝ → X → E) (t : ℝ) (x : X) := f t (y t x)

omit [NormedSpace ℝ X] [NormedSpace ℝ E] in
theorem Base.speed {F : ι → ℝ → E → E} {f : ℝ → E → E}
    (h : Base l a b K Z y) (hf : Base l a b S F f) (hc : IsCompact S)
    (hs : MapsTo (Function.uncurry y) (strip a b K) S)
    (hh : ∀ᶠ i in l, MapsTo (Function.uncurry (Z i)) (strip a b K) S) :
    Base l a b K (fun i => speed (F i) (Z i)) (speed f y) := by
  let r := fun t : ℝ × X => (t.1,Function.uncurry y t)
  let R := fun i (t : ℝ × X) => (t.1,Function.uncurry (Z i) t)
  have hm : MapsTo r (strip a b K) (strip a b S) := fun _ hz => ⟨hz.1,hs hz⟩
  have hi : ∀ᶠ i in l, MapsTo (R i) (strip a b K) (strip a b S) :=
    hh.mono fun _ h' _ hz => ⟨hz.1,h' hz⟩
  have hd : TendstoUniformlyOn (fun _ : ι => @Prod.fst ℝ X) Prod.fst l (strip a b K) :=
    tendstoUniformlyOn_iff.mpr (fun _ he => Eventually.of_forall fun _ _ _ => by simpa)
  exact ⟨hf.ref.comp (continuousOn_fst.prodMk h.ref) hm,
    (hf.app.and (h.app.and hi)).mono fun _ h' =>
      h'.1.comp (continuousOn_fst.prodMk h'.2.1) h'.2.2,
    Clock.compose (isCompact_Icc.prod hc) hf.ref hf.limit (Band.uniform_pair hd h.limit) hm hi⟩

omit [NormedSpace ℝ X] [NormedAddCommGroup X] in
theorem Bunch.shrink (h : Bunch a b K S f p y) (hl : L ⊆ K) :
    Bunch a b L S f p y :=
  ⟨fun _ hx => h.initial _ (hl hx),fun _ hx => h.solution _ (hl hx),
    fun _ hz => h.mem hz.1 (hl hz.2)⟩

variable {T : Set (ℝ × X)}

theorem Bunch.joint [FiniteDimensional ℝ X] (h : Bunch a b K S f p y)
    (hc : IsCompact S) (hf : Base l a b S F f)
    (hz : ∀ᶠ i in l, Bunch a b K S (F i) (P i) (Z i))
    (hy : Jets l a b K (n+1) Z y) (ht : IsCompact T) (hi : T ⊆ interior (strip a b K)) :
    Data l T 1 (fun i => Function.uncurry (Z i)) (Function.uncurry y) := by
  have hw := hy.base.speed hf hc h.inside (hz.mono fun _ hi => hi.inside)
  exact hy.joint hw (fun _ hx => h.solution _ hx)
    (hz.mono fun _ hi _ hx => hi.solution _ hx) ht hi

/-- Nested angular domains do not change the time interval. -/
theorem angular_margin [FiniteDimensional ℝ X] (ht : IsCompact T)
    (hi : T ⊆ interior (strip a b K)) :
    ∃ L : Set X, IsCompact L ∧ L ⊆ interior K ∧ T ⊆ interior (strip a b L) := by
  rw [strip,interior_prod_eq] at hi
  obtain ⟨L,hL,hl,hk⟩ := exists_compact_between (ht.image continuous_snd) isOpen_interior
    (show Prod.snd '' T ⊆ interior K from image_subset_iff.mpr fun _ hx => (hi hx).2)
  refine ⟨L,hL,hk,?_⟩
  rw [strip,interior_prod_eq]
  exact fun _ hx => ⟨(hi hx).1,hl (mem_image_of_mem _ hx)⟩

theorem Bunch.joint_first [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    (h : Bunch a b K S f p y) (hab : a ≤ b) (hc : IsCompact S) (hs : Convex ℝ S)
    (hK : IsCompact K) (hf : Jets l a b S (n+2+1) F f) (hp : Data l K (n+2) P p)
    (hz : ∀ᶠ i in l, Bunch a b K S (F i) (P i) (Z i))
    (ht : IsCompact T) (hi : T ⊆ interior (strip a b K)) :
    Data l T 1 (fun i => Function.uncurry (first (Z i))) (Function.uncurry (first y)) := by
  obtain ⟨L,hL,hLK,hl⟩ := angular_margin ht hi
  have hJ := h.iterate hab hc hs hK hL hLK hf hp hz
  obtain ⟨R,hr,_,ha,hA⟩ := h.variations hab hc hs hK hLK hf.fields hp hz
  exact ha.joint hr (hf.tangent hc R).base hA hJ.lower ht hl

end Vacuum.Flow
