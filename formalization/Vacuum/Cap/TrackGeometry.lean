module

public import Vacuum.Cap.TrackSynthesis

/-! The actual inverse, Levi-Civita connection and curvature at every prescribed finite order. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Set Filter Topology

namespace Track

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k : ℕ} {y : ℕ → Vec} {x : Vec}
    {F G : ℕ → Vec → E} {f g : Vec → E}

variable {M : ℕ → Lorentz} {L : Lorentz}

theorem sharp (h : Track k y x (fun j => (M j).g) L.g) (hx : x ∈ L.domain) :
    Track k y x (fun j => (M j).sharp) L.sharp := by
  change Track k y x (fun j => ContinuousLinearMap.inverse ∘ (M j).g)
    (ContinuousLinearMap.inverse ∘ L.g)
  apply h.comp
  obtain ⟨e,he⟩ := L.g_equiv hx
  rw [he]
  exact contDiffAt_map_inverse e

theorem connection (h : Track (k+1) y x (fun j => (M j).g) L.g) (hx : x ∈ L.domain) :
    Track k y x (fun j => (M j).Γ) L.Γ := by
  apply columns
  intro p
  apply columns
  intro q
  simp only [Lorentz.Γ_apply]
  apply ((h.reduce (Nat.le_succ k)).sharp hx).apply
  apply columns
  intro r
  simp only [Lorentz.lowered_apply]
  have ht (i j l : Fin 4) := ((h.axisD i).apply (const (axis j))).apply (const (axis l))
  exact (const (1/2:ℝ)).mul (((ht p q r).add (ht q p r)).sub (ht r p q))

variable {A B C Dv : ℕ → Vec → Vec} {a b c d : Vec → Vec}

theorem cov (h : Track (k+1) y x (fun j => (M j).g) L.g) (hx : x ∈ L.domain)
    (ha : Track k y x A a) (hb : Track (k+1) y x B b) :
    Track k y x (fun j z => (M j).cov id (A j z) (B j) z)
      (fun z => L.cov id (a z) b z) := by
  simp only [Lorentz.cov,D_id,id_eq]
  exact (hb.moving ha).add (((h.connection hx).apply ha).apply (hb.reduce (Nat.le_succ k)))

theorem curvature (h : Track (k+2) y x (fun j => (M j).g) L.g) (hx : x ∈ L.domain)
    (ha : Track k y x A a) (hb : Track k y x B b) (hc : Track k y x C c) :
    Track k y x (fun j z => (M j).R z (A j z) (B j z) (C j z))
      (fun z => L.R z (a z) (b z) (c z)) := by
  have hΓ := h.connection hx
  have hl := hΓ.reduce (Nat.le_succ k)
  have h₁ := ((hΓ.moving ha).apply hb).apply hc
  have h₂ := ((hΓ.moving hb).apply ha).apply hc
  have h₃ := (hl.apply ha).apply ((hl.apply hb).apply hc)
  have h₄ := (hl.apply hb).apply ((hl.apply ha).apply hc)
  exact ((h₁.sub h₂).add h₃).sub h₄

theorem rm (h : Track (k+2) y x (fun j => (M j).g) L.g) (hx : x ∈ L.domain)
    (ha : Track k y x A a) (hb : Track k y x B b)
    (hc : Track k y x C c) (hd : Track k y x Dv d) :
    Track k y x (fun j z => (M j).rm z (A j z) (B j z) (C j z) (Dv j z))
      (fun z => L.rm z (a z) (b z) (c z) (d z)) :=
  ((h.reduce (show k ≤ k+2 by omega)).apply (h.curvature hx ha hb hd)).apply hc

end Track
/-- Recover full tensor convergence from the ordinary coordinate limits. -/
theorem Classical.moving {M : ℕ → Lorentz} {L : Lorentz} {k : ℕ} {y : ℕ → Vec} {x : Vec}
    (h : Classical M L k) (hx : x ∈ L.domain) (hy : Tendsto y atTop (𝓝 x))
    (hr : ∀ᶠ j in atTop, ContDiffAt ℝ k (M j).g (y j)) :
    Track k y x (fun j => (M j).g) L.g := by
  apply Track.columns
  intro p
  apply Track.columns
  intro q
  refine Track.real ?_ ?_ (fun w hw => h.component hx hy p q hw)
  · exact hr.mono fun _ hj =>
      (hj.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  exact ((h.regular _ hx).clm_apply contDiffAt_const).clm_apply contDiffAt_const

end Vacuum.Cap
