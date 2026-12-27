module

public import Vacuum.Cap.PhysicalSelection
public import Vacuum.Geometry.AnnularConnection

/-!
Extraction on a normalized family of angular shells straight from
the two propagated high-order estimates. The regular part of
each unit square is open. The edge observables also converge
through the characteristic surface.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Set Filter Topology

def zone (a b : ℝ) := interior (RatioBand.strip a b)
def regularZone (a b : ℝ) := zone a b ∩ {x : Vec | x 0 ≠ 0}

theorem zone_open (a b : ℝ) : IsOpen (regularZone a b) :=
  isOpen_interior.inter (isOpen_ne_fun (continuous_apply 0) continuous_const)

variable {M : ℕ → Lorentz} {E : ℕ → Tetrad} {a b B : ℝ} {n k : ℕ}

theorem shell_atlas (h : AnnularTail M E a b B n (k+2)) :
    FrameAtlas M E k (regularZone a b) := by
  refine ⟨zone_open ..,?_,?_,?_⟩
  · intro x hx
    filter_upwards [h.high] with j hj
    exact ⟨(hj.1.chart x (interior_subset hx.1)).near.self_of_nhds,hj.2.1⟩
  · intro x hx i l
    obtain ⟨K,hK,hx',hs⟩ := exists_compact_subset (zone_open ..) hx
    have hd : K ⊆ RatioBand.strip a b := fun _ hz => interior_subset (hs hz).1
    have hh := h.metric hK hd (fun _ hz => (hs hz).2) i l
    exact ⟨interior K,hx',hh.patch isOpen_interior interior_subset⟩
  intro x hx i l
  obtain ⟨K,hK,hx',hs⟩ := exists_compact_subset (zone_open ..) hx
  have hd : K ⊆ RatioBand.strip a b := fun _ hz => interior_subset (hs hz).1
  have hh := h.frame hK hd (fun _ hz => (hs hz).2) i l
  exact ⟨interior K,hx',(hh.lower (Nat.le_succ _)).patch isOpen_interior interior_subset⟩

def part (j : Bool) := if j then Complex.imCLM else Complex.reCLM
def observable (M : ℕ → Lorentz) (E : ℕ → Tetrad) (t : U1) (j : Bool) :=
  fun p => part j ∘ t.value (M p) (E p)

structure Crossed (M : ℕ → Lorentz) (E : ℕ → Tetrad) (k : ℕ) (U : Set Vec) : Prop where
  traces : ∀ x ∈ U, ∀ t j, Settled true k (observable M E t j) x

def TraceAtlas (M : ℕ → Lorentz) (E : ℕ → Tetrad) (k : ℕ) (U : Set Vec) : Prop :=
  ∀ x ∈ U, ∀ t j, Eligible true k (observable M E t j) x

theorem shell_trace (h : AnnularTail M E a b B n k) : TraceAtlas M E k (zone a b) := by
  intro x hx t j
  exact ⟨_,hx,h.crossing isOpen_interior interior_subset t (part j)⟩

theorem cross_selection {ι κ : Type*} [Countable ι] [Countable κ]
    {M : ι → ℕ → Lorentz} {E : ι → ℕ → Tetrad} {k m : ι → ℕ} {U V : ι → Set Vec}
    (h : ∀ i, FrameAtlas (M i) (E i) (k i) (U i))
    (ht : ∀ i, TraceAtlas (M i) (E i) (m i) (V i))
    (edge : κ → Bool) (r : κ → ℕ) (F : κ → ℕ → Vec → ℝ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∃ L : ι → Lorentz, ∀ i, Realized (M i ∘ σ) (E i ∘ σ) (k i) (U i)
        (L i) (frameLimit (E i ∘ σ))) ∧
      (∀ i, Crossed (M i ∘ σ) (E i ∘ σ) (m i) (V i)) ∧
      ∀ i x, Eligible (edge i) (r i) (F i) x → Settled (edge i) (r i) (F i ∘ σ) x := by
  let I := ι × U1 × Bool
  let G : I ⊕ κ → ℕ → Vec → ℝ :=
    Sum.elim (fun i => observable (M i.1) (E i.1) i.2.1 i.2.2) F
  obtain ⟨σ,hσ,hL,hG⟩ := simultaneous h (Sum.elim (fun _ => true) edge)
    (Sum.elim (fun i => m i.1) r) G
  refine ⟨σ,hσ,hL,?_,fun i => hG (.inr i)⟩
  exact fun i => ⟨fun x hx t j => hG (.inl ⟨i,t,j⟩) x (ht i x hx t j)⟩

theorem shells {ι : Type*} [Countable ι] {M : ι → ℕ → Lorentz} {E : ι → ℕ → Tetrad}
    {k n : ι → ℕ} {a b B : ι → ℝ}
    (h : ∀ i, AnnularTail (M i) (E i) (a i) (b i) (B i) (n i) (k i+2)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∃ L : ι → Lorentz, ∀ i, Realized (M i ∘ σ) (E i ∘ σ) (k i)
        (regularZone (a i) (b i)) (L i) (frameLimit (E i ∘ σ))) ∧
      ∀ i, Crossed (M i ∘ σ) (E i ∘ σ) (k i+2) (zone (a i) (b i)) := by
  obtain ⟨σ,hσ,hL,hc,_⟩ := cross_selection (κ:=Empty) (fun i => shell_atlas (h i))
    (fun i => shell_trace (h i)) Empty.elim Empty.elim Empty.elim
  exact ⟨σ,hσ,hL,hc⟩

end Vacuum.Cap
