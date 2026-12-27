module

public import Vacuum.Geometry.JetComparison
import Mathlib.Tactic.Positivity

/-! Ordinary Cartesian launch bounds imply uniform complex jet comparison
with a smooth model evaluated on a fixed compact subset of its domain. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Complex
open scoped Topology ContDiff

variable {P : Type*} {s : Table P} {n : ℕ} {K : Set Vec} {x : Vec}

theorem jetC_lift {f : Vec → ℝ} (w : List Slot) (hf : ContDiffAt ℝ n f x)
    (hw : w.length ≤ n) : jetC w (fun y => ↑(f y)) x = ↑(Cap.jet w f x) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    simp only [List.length_cons] at hw
    have he : jetC w (fun y => ↑(f y)) =ᶠ[𝓝 x] (ofRealCLM ∘ Cap.jet w f) :=
      (hf.eventually (by simp)).mono fun _ hy => ih hy (by omega)
    have hd := (Cap.jet_regular w hf (m:=1) (by omega)).differentiableAt (by simp)
    rw [jetC,D_congr he,D_comp _ ofRealCLM.differentiableAt hd]
    simp [D]

theorem jetC_sub {f g : Scalar} (w : List Slot) (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) (hw : w.length ≤ n) :
    jetC w (fun y => f y-g y) x = jetC w f x - jetC w g x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    simp only [List.length_cons] at hw
    have he : jetC w (fun y => f y-g y) =ᶠ[𝓝 x] (fun y => jetC w f y-jetC w g y) := by
      filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with _ ha hb
      exact ih ha hb (by omega)
    simp only [jetC]
    rw [D_congr he,D_sub _
      ((jetC_regular w hf (k:=1) (by omega)).differentiableAt (by simp))
      ((jetC_regular w hg (k:=1) (by omega)).differentiableAt (by simp))]

theorem fixed {f : Scalar} (hc : IsCompact K) (hm : ∀ p, s.x p ∈ K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ n f x) :
    Close s n (fun _ => f) (fun _ => f) := by
  have hr := fun p => hf _ (hm p)
  refine ⟨hr,hr,?_⟩
  intro w hw
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (f:=jetC w f) (fun x hx =>
    (jetC_regular w (hf _ hx) (k:=0) (by omega)).continuousAt.continuousWithinAt)
  exact Cost.from_model (abs_nonneg C) (fun p => (hC _ (hm p)).trans (le_abs_self _))
    (fun p => by simpa using s.pos p)

theorem compare {f : P → Vec → ℝ} {g : Vec → ℝ} (hc : IsCompact K)
    (hm : ∀ p, s.x p ∈ K) (hf : ∀ p, ContDiffAt ℝ n (f p) (s.x p))
    (hg : ∀ x ∈ K, ContDiffAt ℝ n g x)
    (hb : ∀ p w, w.length ≤ n → |Cap.jet w (fun x => f p x-g x) (s.x p)| ≤ s.e p) :
    Close s n (fun p x => ↑(f p x)) (fun _ x => ↑(g x)) := by
  have h₁ : ∀ p, ContDiffAt ℝ n (fun x => (↑(f p x) : ℂ)) (s.x p) :=
    fun p => ofRealCLM.contDiff.contDiffAt.comp _ (hf p)
  have h₂ : ∀ x ∈ K, ContDiffAt ℝ n (fun y => (↑(g y) : ℂ)) x :=
    fun x hx => ofRealCLM.contDiff.contDiffAt.comp _ (hg _ hx)
  have hh := fixed hc hm h₂
  refine ⟨h₁,hh.second,?_⟩
  intro w hw
  obtain ⟨C,hC,hc⟩ := hh.bound w hw
  refine Cost.from_model hC (fun p => (hc p).1) ?_
  intro p
  rw [← jetC_sub w (h₁ p) (h₂ _ (hm p)) hw]
  simp only [← ofReal_sub]
  rw [jetC_lift w ((hf p).sub (hg _ (hm p))) hw,norm_real,Real.norm_eq_abs]
  exact hb p w hw

abbrev RClose (s : Table P) (n : ℕ) (f g : P → Vec → ℝ) :=
  Close s n (fun p x => ↑(f p x)) (fun p x => ↑(g p x))

namespace RClose

variable {f g u v : P → Vec → ℝ}

theorem const (s : Table P) (n : ℕ) (c : ℝ) :
    RClose s n (fun _ _ => c) (fun _ _ => c) := Close.const s n c

theorem add (h : RClose s n f g) (k : RClose s n u v) :
    RClose s n (fun p x => f p x+u p x) (fun p x => g p x+v p x) := by
  unfold RClose at *
  simpa only [ofReal_add] using h.add k

theorem sub (h : RClose s n f g) (k : RClose s n u v) :
    RClose s n (fun p x => f p x-u p x) (fun p x => g p x-v p x) := by
  unfold RClose at *
  simpa only [ofReal_sub] using h.sub k

theorem mul (h : RClose s n f g) (k : RClose s n u v) :
    RClose s n (fun p x => f p x*u p x) (fun p x => g p x*v p x) := by
  unfold RClose at *
  simpa only [ofReal_mul] using h.mul k

theorem sum {ι : Type*} (J : Finset ι) {a b : ι → P → Vec → ℝ}
    (h : ∀ i ∈ J, RClose s n (a i) (b i)) :
    RClose s n (fun p x => ∑ i ∈ J, a i p x) (fun p x => ∑ i ∈ J, b i p x) := by
  unfold RClose at *
  simpa only [ofReal_sum] using Close.sum J
    (a:=fun i p x => ↑(a i p x)) (b:=fun i p x => ↑(b i p x)) h

theorem first (h : RClose s n f g) (p : P) : ContDiffAt ℝ n (f p) (s.x p) := by
  have he := reCLM.contDiff.contDiffAt.comp (s.x p) (Close.first h p)
  exact he

theorem second (h : RClose s n f g) (p : P) : ContDiffAt ℝ n (g p) (s.x p) :=
  reCLM.contDiff.contDiffAt.comp (s.x p) (Close.second h p)

theorem der (h : RClose s (n+1) f g) (i : Slot) :
    RClose s n (fun p => D (axis i) (f p)) (fun p => D (axis i) (g p)) := by
  refine (Close.der h i).congr ?_ ?_
  · intro p
    filter_upwards [(RClose.first h p).eventually (by simp)] with x hx
    exact (jetC_lift [i] hx (by simp)).symm
  intro p
  filter_upwards [(RClose.second h p).eventually (by simp)] with x hx
  exact (jetC_lift [i] hx (by simp)).symm

theorem congr (h : RClose s n f g) (hf : ∀ p, u p =ᶠ[𝓝 (s.x p)] f p)
    (hg : ∀ p, v p =ᶠ[𝓝 (s.x p)] g p) : RClose s n u v :=
  Close.congr h (fun p => (hf p).mono fun _ he => congrArg _ he)
    (fun p => (hg p).mono fun _ he => congrArg _ he)

theorem of_le {k : ℕ} (h : RClose s n f g) (hk : k ≤ n) : RClose s k f g :=
  Close.of_le h hk

end RClose
end Vacuum.Geometry.Spin.Spherical.Launch
