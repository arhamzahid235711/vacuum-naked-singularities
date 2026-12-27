module

public import Vacuum.Cap.ShellSelection

/-!
Identification of the crossing quantities with the actual spin
fields on either regular side, also for moving evaluation points.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Set Filter Topology

variable {M : ℕ → Lorentz} {E : ℕ → Tetrad} {U V : Set Vec} {k m : ℕ}
    {A : Tetrad} {L : Lorentz} {w : List Slot} {x : Vec} {y : ℕ → Vec}

def traceJet (M : ℕ → Lorentz) (E : ℕ → Tetrad) (t : U1) (w : List Slot)
    (x : Vec) : ℂ :=
  ⟨profileAt (observable M E t false) w x,profileAt (observable M E t true) w x⟩

theorem Crossed.continuous (h : Crossed M E m V) (t : U1)
    (hw : Admits true m w) : ContinuousOn (traceJet M E t w) V := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have he (a b : ℝ) : (a:ℂ) + b * Complex.I = ⟨a,b⟩ := Complex.re_add_im ⟨a,b⟩
  simpa only [ContinuousAt,traceJet,Function.comp_def,Complex.equivRealProdCLM_symm_apply,he] using!
    Complex.equivRealProdCLM.symm.continuous.continuousAt.tendsto.comp
      (((h.traces x hx t false).continuous hw).tendsto.prodMk_nhds
        ((h.traces x hx t true).continuous hw).tendsto)

theorem Realized.point (h : Realized M E k U L A) (hx : x ∈ U) :
    MovingFrame M L E A k (fun _ => x) x := h.moving x hx _ tendsto_const_nhds

theorem Realized.jet (h : Realized M E k U L A) (hx : x ∈ U)
    (t : U1) (hw : Admits true k w) :
    traceJet M E t w x = iter w (t.value L A) x := by
  have hh := (h.point hx).observed t
  have he (j : Bool) :
      profileAt (observable M E t j) w x = part j (iter w (t.value L A) x) := by
    rw [← jet_tangent (part j) hh.target (hw.2 rfl) hw.1]
    exact ((hh.linear (part j)).real_jets w hw.1).limUnder_eq
  exact Complex.ext (he false) (he true)

theorem Realized.value (h : Realized M E k U L A) (hx : x ∈ U) (t : U1) :
    traceJet M E t [] x = t.value L A x := h.jet hx t (admits_nil ..)

theorem Realized.angle (h : Realized M E k U L A) (hx : x ∈ U)
    (t : U1) (hk : 1 ≤ k) {i : Slot} (hi : Horizontal i) :
    traceJet M E t [i] x = D (axis i) (t.value L A) x := by
  have hz : i ≠ 0 := by rcases hi with rfl|rfl <;> decide
  rw [h.jet hx t (show Admits true k [i] from ⟨hk,by simp [Ne.symm hz]⟩),
    iter,iter,du,conormal,ite_eq_right hz]

theorem Settled.slice {F : ℕ → Vec → ℝ} (h : Settled true k F x) (hw : Admits true k w) :
    jet w (profileAt F [] ∘ Cap.slice true (x 0)) x = profileAt F w x := by
  obtain ⟨U,hx,g,hg⟩ := h
  have hh : profileAt F [] =ᶠ[𝓝 x] g [] :=
    (hg.bounds.openSet.eventually_mem hx).mono fun _ hz =>
      ((hg.tends [] (admits_nil ..)).tendsto_at hz).limUnder_eq
  have ht := (slice_cont true (x 0)).continuousAt (x:=x)
  have hd : Tendsto (Cap.slice true (x 0)) (𝓝 x) (𝓝 x) := by
    simpa only [slice_self] using ht.tendsto
  rw [Ordinary.jet_germ (hh.comp_tendsto hd)]
  exact (hg.trace hw hx (y:=fun _ => x) tendsto_const_nhds).limUnder_eq.symm

end Vacuum.Cap
