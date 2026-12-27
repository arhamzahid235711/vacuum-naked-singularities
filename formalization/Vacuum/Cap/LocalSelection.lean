module

public import Vacuum.Cap.PointGauge

/-!
Common compactness on all regular patches of a countable family.
The neighborhoods need not be named in advance, or have a common
tail, or stay uniformly far from the characteristic surface.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Set Filter Topology

def Eligible (edge : Bool) (k : ℕ) (F : ℕ → Vec → ℝ) (x : Vec) :=
  ∃ U, x ∈ U ∧ Patch edge k F U

def Settled (edge : Bool) (k : ℕ) (F : ℕ → Vec → ℝ) (x : Vec) :=
  ∃ U, x ∈ U ∧ ∃ g, Limits edge k F U g

def profileAt (F : ℕ → Vec → ℝ) (w : List (Fin 4)) (x : Vec) :=
  limUnder atTop (fun j => jet w (F j) x)

theorem pick {ι : Type*} [Countable ι] (edge : ι → Bool)
    (k : ι → ℕ) (F : ι → ℕ → Vec → ℝ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ i x, Eligible (edge i) (k i) (F i) x → Settled (edge i) (k i) (F i ∘ σ) x := by
  let I (i : ι) := {U : Set Vec // Patch (edge i) (k i) (F i) U}
  have he (i : ι) := TopologicalSpace.isOpen_iUnion_countable
    (fun U : I i => U.val) (fun U => U.2.openSet)
  choose S hS hU using he
  let (i : ι) : Countable (S i) := (hS i).to_subtype
  let J := Σ i, S i
  obtain ⟨σ,hσ,G,hG⟩ := extract (ι:=J)
    (f:=fun j => F j.1) (U:=fun j => j.2.val.val)
    (edge:=fun j => edge j.1) (k:=fun j => k j.1) (fun j => j.2.val.property)
  refine ⟨σ,hσ,?_⟩
  rintro i x ⟨U,hx,hh⟩
  have ht : x ∈ ⋃ V : I i, V.val := mem_iUnion.mpr ⟨⟨U,hh⟩,hx⟩
  rw [← hU i] at ht
  obtain ⟨V,hV,hx'⟩ := mem_iUnion₂.mp ht
  exact ⟨V.val,hx',_,hG ⟨i,⟨V,hV⟩⟩⟩

namespace Settled

variable {edge : Bool} {k : ℕ} {F : ℕ → Vec → ℝ} {x : Vec} {w : List (Fin 4)}

theorem near (h : Settled edge k F x) : ∀ᶠ y in 𝓝 x, Settled edge k F y := by
  obtain ⟨U,hx,g,hg⟩ := h
  exact (hg.bounds.openSet.eventually_mem hx).mono fun _ hy => ⟨U,hy,g,hg⟩

theorem values (h : Settled edge k F x) (hw : Admits edge k w) :
    Tendsto (fun j => jet w (F j) x) atTop (𝓝 (profileAt F w x)) := by
  obtain ⟨U,hx,g,hg⟩ := h
  have he := (hg.tends w hw).tendsto_at hx
  rwa [profileAt,he.limUnder_eq]

theorem continuous (h : Settled edge k F x) (hw : Admits edge k w) :
    ContinuousAt (profileAt F w) x := by
  obtain ⟨U,hx,g,hg⟩ := h
  have hu := hg.bounds.openSet.mem_nhds hx
  apply ((hg.cont hw).continuousAt hu).congr
  exact (hg.bounds.openSet.eventually_mem hx).mono fun _ hy =>
    ((hg.tends w hw).tendsto_at hy).limUnder_eq.symm

theorem moving (h : Settled edge k F x) (hw : Admits edge k w)
    {y : ℕ → Vec} (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun j => jet w (F j) (y j)) atTop (𝓝 (profileAt F w x)) := by
  obtain ⟨U,hx,g,hg⟩ := h
  rw [profileAt,((hg.tends w hw).tendsto_at hx).limUnder_eq]
  exact hg.moving hw hx hy

theorem track (h : Settled false k F x) {y : ℕ → Vec} (hy : Tendsto y atTop (𝓝 x)) :
    Track k y x F (profileAt F []) := by
  obtain ⟨U,hx,g,hg⟩ := h
  have he : g [] =ᶠ[𝓝 x] profileAt F [] :=
    (hg.bounds.openSet.eventually_mem hx).mono fun _ hz =>
      ((hg.tends [] (admits_nil ..)).tendsto_at hz).limUnder_eq.symm
  refine Track.congr (f:=g []) ?_ (Eventually.of_forall fun _ => EventuallyEq.rfl) he
  apply Track.real
  · filter_upwards [hg.bounds.regular,hy.eventually (hg.bounds.openSet.eventually_mem hx)]
      with j hj hy'
    exact (hj _ hy').of_le (Nat.cast_le.mpr (Nat.le_succ _))
  · exact hg.smoothOn.contDiffAt (hg.bounds.openSet.mem_nhds hx)
  intro w hw
  simpa [slice_false] using hg.trace (show Admits false k w from ⟨hw,by simp⟩) hx hy

end Settled
end Vacuum.Cap
