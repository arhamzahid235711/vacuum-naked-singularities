module

public import Vacuum.Cap.Signature

/-! Classical metric convergence, including evaluation on moving
points and ordered derivatives of the actual limit metric. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Set Filter Topology

def entry (M : Lorentz) (i j : Fin 4) (x : Vec) := M.g x (axis i) (axis j)

/-- Pointwise bound on the normalized frame. One bound is enough for
all four columns at a fixed point. -/
def FrameBound (M : ℕ → Lorentz) (U : Set Vec) : Prop :=
  ∀ x ∈ U, ∃ A, ∀ᶠ n in atTop, ∃ E : Fin 4 → Vec, (∀ i, ‖E i‖ ≤ A) ∧
      ∀ i j, (M n).g x (E i) (E j) = Spin.normalGram i j

theorem FrameBound.of_null {M : ℕ → Lorentz} {U : Set Vec} {E : ℕ → Spin.Tetrad}
    (hf : ∀ᶠ n in atTop, ∀ x ∈ U, Spin.NullAt (M n) (E n) x)
    (hb : ∀ x ∈ U, ∃ A, ∀ᶠ n in atTop, ∀ i, ‖E n i x‖ ≤ A) :
    FrameBound M U := by
  intro x hx
  obtain ⟨A,hA⟩ := hb x hx
  refine ⟨A, ?_⟩
  filter_upwards [hf,hA] with n hn hA'
  exact ⟨fun i => E n i x,hA',(hn x hx).gram⟩

theorem FrameBound.subseq {M : ℕ → Lorentz} {U : Set Vec}
    (h : FrameBound M U) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    FrameBound (M ∘ σ) U := by
  intro x hx
  obtain ⟨A,hA⟩ := h x hx
  exact ⟨A,hσ.tendsto_atTop.eventually hA⟩

/-- Classical convergence through the retained order, in one physical
chart. This is a conclusion of extraction on every regular open patch. -/
structure Classical (M : ℕ → Lorentz) (L : Lorentz) (k : ℕ) : Prop where
  inside : ∀ᶠ n in atTop, L.domain ⊆ (M n).domain
  regular : ∀ x ∈ L.domain, ContDiffAt ℝ k L.g x
  tends : ∀ i j w, w.length ≤ k →
    TendstoLocallyUniformlyOn (fun n => jet w (entry (M n) i j))
      (jet w (entry L i j)) atTop L.domain

/-- Reconstruct an actual chart, without assuming the limiting
tetrad is a basis or postulating differentiability of the limit. -/
theorem chart {M : ℕ → Lorentz} {U : Set Vec} {k : ℕ} (hk : 2 ≤ k)
    (hi : ∀ᶠ n in atTop, U ⊆ (M n).domain) (hb : FrameBound M U)
    {g : Fin 4 → Fin 4 → List (Fin 4) → Vec → ℝ}
    (h : ∀ i j, Limits false k (fun n => entry (M n) i j) U (g i j)) :
    ∃ L : Lorentz, L.domain = U ∧ Classical M L k ∧
      ∀ i j, entry L i j = g i j [] := by
  let G (x : Vec) := tensor fun i j => g i j [] x
  have hU := (h 0 0).bounds.openSet
  have hG (x : Vec) (hx : x ∈ U) : ContDiffAt ℝ k G x :=
    tensor_regular (v := fun i j => g i j []) fun i j =>
      (h i j).smoothOn.contDiffAt (hU.mem_nhds hx)
  have hE (x : Vec) (hx : x ∈ U) :
      ∃ E : Vec ≃L[ℝ] Vec, ∀ a b, G x (E a) (E b) = minkowski a b := by
    obtain ⟨A,hA⟩ := hb x hx
    refine signature_bounded (tensor_limit fun i j => ?_) hA
    rw [show G x (axis i) (axis j) = g i j [] x by simp [G]]
    exact ((h i j).tends [] (admits_nil _ _)).tendsto_at hx
  let L : Lorentz := ⟨U,hU,G,fun x hx => (hG x hx).of_le (by exact_mod_cast hk),hE⟩
  have eq (i j : Fin 4) : entry L i j = g i j [] := by
    funext x
    simp [entry,L,G]
  refine ⟨L,rfl,⟨hi,hG,fun i j w hw => ?_⟩,eq⟩
  rw [eq]
  exact (h i j).ordinary hw

namespace Classical

variable {M : ℕ → Lorentz} {L : Lorentz} {k : ℕ} {x : Vec} {y : ℕ → Vec}

theorem in_domain (h : Classical M L k) (hx : x ∈ L.domain)
    (hy : Tendsto y atTop (𝓝 x)) : ∀ᶠ n in atTop, y n ∈ (M n).domain := by
  filter_upwards [h.inside,hy.eventually (L.isOpen.eventually_mem hx)] with n hi hn
  exact hi hn

theorem component (h : Classical M L k) (hx : x ∈ L.domain)
    (hy : Tendsto y atTop (𝓝 x)) (i j : Fin 4) {w : List (Fin 4)} (hw : w.length ≤ k) :
    Tendsto (fun n => jet w (entry (M n) i j) (y n)) atTop (𝓝 (jet w (entry L i j) x)) := by
  have hc := ((h.regular x hx).clm_apply (contDiffAt_const (c := axis i))).clm_apply
    (contDiffAt_const (c := axis j))
  have h' := (jet_regular (m := 0) w hc (by simpa)).continuousAt
  exact (h.tends i j w hw).tendsto_comp h'.continuousWithinAt hx
    (by simpa only [L.isOpen.nhdsWithin_eq hx] using hy)

theorem values (h : Classical M L k) (hx : x ∈ L.domain)
    (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => (M n).g (y n)) atTop (𝓝 (L.g x)) :=
  tensor_limit (fun i j => h.component hx hy i j (w := []) (by simp))

end Classical

end Vacuum.Cap
