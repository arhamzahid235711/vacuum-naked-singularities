module

public import Vacuum.Cap.ShellPass

/-!
Transition of the actual optical gauges in the limit. Eventual
validity at each point is sufficient. The approximation index
at which a chart is available may depend on the point.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Set Filter Topology MeasureTheory Comparison

variable {M N : ℕ → Lorentz} {E H : ℕ → Tetrad} {k l : ℕ} {U V : Set Vec}
    {L R : Lorentz} {A B : Tetrad} {x : Vec} {Φ : Vec → Vec} {q : Vec → ℂ}

structure ContactAt (L R : Lorentz) (A B : Tetrad) (Φ : Vec → Vec) (q : Vec → ℂ) (x : Vec) :
    Prop where
  metric : ∀ a b, R.g (Φ x) (D a Φ x) (D b Φ x) = L.g x a b
  normal : ∀ a, Spin.Normal a → B a (Φ x) = D (A a x) Φ x
  phase : Complex.normSq (q x) = 1
  first : B 2 (Φ x) = D (rotated₁ A x (q x)) Φ x
  second : B 3 (Φ x) = D (rotated₂ A x (q x)) Φ x

theorem Realized.frameAt (h : Realized M E k U L A) (hg : Admitted M E U)
    (hx : x ∈ U) : FrameAt L A x :=
  ⟨(h.gauge_near hg hx).mono fun _ hy => hy.null,fun i =>
    ((h.point hx).frame i).target.differentiableAt (by simp)⟩

theorem Realized.contactAt (h : Realized M E k U L A) (g : Realized N H l V R B)
    (hx : x ∈ U) (hy : Φ x ∈ V)
    (hp : ∀ᶠ j in atTop, TransitionAt (M j) (N j) (E j) (H j) Φ q x) :
    ContactAt L R A B Φ q x := by
  have ha := h.point hx
  have hb := g.point hy
  have hd (i : Slot) := (ha.lower i).values
  have hf (i : Slot) := (hb.lower i).values
  have ht := (fderiv ℝ Φ x).continuous
  obtain ⟨_,hj⟩ := hp.exists
  refine ⟨?_,?_,hj.turn.self_of_nhds.1,?_,?_⟩
  · intro a b
    have hu := eval_limit (eval_limit hb.metric.values
      (tendsto_const_nhds (x:=D a Φ x))) (tendsto_const_nhds (x:=D b Φ x))
    have hv := eval_limit (eval_limit ha.metric.values
      (tendsto_const_nhds (x:=a))) (tendsto_const_nhds (x:=b))
    exact tendsto_nhds_unique_of_eventuallyEq hu hv
      (hp.mono fun _ hh => hh.isometry.metric.self_of_nhds a b)
  · intro a hn
    exact tendsto_nhds_unique_of_eventuallyEq (hf a) (ht.continuousAt.tendsto.comp (hd a))
      (hp.mono fun _ hh => hh.normal.self_of_nhds a hn)
  · have hq := ((hd 2).const_smul (q x).re).sub ((hd 3).const_smul (q x).im)
    exact tendsto_nhds_unique_of_eventuallyEq (hf 2) (ht.continuousAt.tendsto.comp hq)
      (hp.mono fun _ hh => hh.turn.self_of_nhds.2.1)
  have hq := ((hd 2).const_smul (q x).im).add ((hd 3).const_smul (q x).re)
  exact tendsto_nhds_unique_of_eventuallyEq (hf 3) (ht.continuousAt.tendsto.comp hq)
    (hp.mono fun _ hh => hh.turn.self_of_nhds.2.2)

theorem Realized.transition (h : Realized M E k U L A) (g : Realized N H l V R B)
    (ha : Admitted M E U) (hb : Admitted N H V)
    (hx : x ∈ U) (hy : Φ x ∈ V)
    (hp : ∀ᶠ y in 𝓝 x, ∀ᶠ j in atTop,
      TransitionAt (M j) (N j) (E j) (H j) Φ q y) :
    TransitionAt L R A B Φ q x := by
  obtain ⟨_,hr⟩ := hp.self_of_nhds.exists
  have hs := hr.isometry.smooth
  have hu : IsOpen U := h.domain ▸ L.isOpen
  have hv : IsOpen V := g.domain ▸ R.isOpen
  have ht : ∀ᶠ y in 𝓝 x, ContactAt L R A B Φ q y := by
    filter_upwards [hu.eventually_mem hx,hs.continuousAt.eventually (hv.eventually_mem hy),hp]
      with y h₁ h₂ hh
    exact h.contactAt g h₁ h₂ hh
  exact ⟨⟨h.domain.symm ▸ hx,g.domain.symm ▸ hy,hs,ht.mono fun _ hh => hh.metric⟩,
    h.frameAt ha hx,g.frameAt hb hy,ht.mono fun _ hh => hh.normal,
    ht.mono fun _ hh => ⟨hh.phase,hh.first,hh.second⟩⟩

end Vacuum.Cap
