module

public import Vacuum.Cap.Atlas

/-!
Finite-order convergence of genuine fields at moving arguments.
Ordered derivatives are read from inside to outside, so the
first letter is the first partial derivative taken. This is
the reverse order from the notation in the compactness argument.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def path : List (Fin 4) → (Vec → E) → Vec → E
  | [], f => f
  | i :: w, f => path w (D (axis i) f)

theorem path_last (w : List (Fin 4)) (i : Fin 4) (f : Vec → E) :
    path (w ++ [i]) f = D (axis i) (path w f) := by
  induction w generalizing f with
  | nil => rfl
  | cons j w ih => exact ih (D (axis j) f)

theorem path_jet (w : List (Fin 4)) (f : Vec → ℝ) :
    path w.reverse f = jet w f := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.reverse_cons,path_last,ih,jet_cons]

theorem path_near {f g : Vec → E} {x : Vec} (h : f =ᶠ[𝓝 x] g) (w : List (Fin 4)) :
    path w f =ᶠ[𝓝 x] path w g := by
  induction w generalizing f g with
  | nil => exact h
  | cons i w ih => exact ih (h.eventuallyEq_nhds.mono fun _ ht => D_congr ht _)

structure Track (k : ℕ) (y : ℕ → Vec) (x : Vec) (F : ℕ → Vec → E) (f : Vec → E) : Prop where
  source : ∀ᶠ j in atTop, ContDiffAt ℝ k (F j) (y j)
  target : ContDiffAt ℝ k f x
  jets : ∀ w : List (Fin 4), w.length ≤ k →
    Tendsto (fun j => path w (F j) (y j)) atTop (𝓝 (path w f x))

namespace Track

variable {k m : ℕ} {y : ℕ → Vec} {x : Vec} {F G : ℕ → Vec → E} {f g : Vec → E}

theorem values (h : Track k y x F f) :
    Tendsto (fun j => F j (y j)) atTop (𝓝 (f x)) := h.jets [] (by simp)

theorem reduce (h : Track k y x F f) (hm : m ≤ k) : Track m y x F f :=
  ⟨h.source.mono fun _ hj => hj.of_le (Nat.cast_le.mpr hm),
    h.target.of_le (Nat.cast_le.mpr hm),fun w hw => h.jets w (hw.trans hm)⟩

theorem axisD (h : Track (k+1) y x F f) (i : Fin 4) :
    Track k y x (fun j => D (axis i) (F j)) (D (axis i) f) :=
  ⟨h.source.mono fun _ hj => D_regular _ hj (by simp),
    D_regular _ h.target (by simp),fun w hw => h.jets (i::w) (by simpa)⟩

theorem zero (hs : ∀ᶠ j in atTop, ContDiffAt ℝ 0 (F j) (y j)) (ht : ContDiffAt ℝ 0 f x)
    (hv : Tendsto (fun j => F j (y j)) atTop (𝓝 (f x))) : Track 0 y x F f := by
  refine ⟨by simpa using hs,by simpa using ht,fun w hw => ?_⟩
  simp at hw
  subst w
  exact hv

theorem step (hs : ∀ᶠ j in atTop, ContDiffAt ℝ (↑(k+1:ℕ)) (F j) (y j))
    (ht : ContDiffAt ℝ (↑(k+1:ℕ)) f x)
    (hv : Tendsto (fun j => F j (y j)) atTop (𝓝 (f x)))
    (hd : ∀ i, Track k y x (fun j => D (axis i) (F j)) (D (axis i) f)) :
    Track (k+1) y x F f := by
  refine ⟨hs,ht,fun w hw => ?_⟩
  cases w with
  | nil => exact hv
  | cons i w => exact (hd i).jets w (by simpa using hw)

theorem congr (h : Track k y x F f) (hs : ∀ᶠ j in atTop, F j =ᶠ[𝓝 (y j)] G j)
    (ht : f =ᶠ[𝓝 x] g) : Track k y x G g := by
  refine ⟨(h.source.and hs).mono fun _ hh => hh.1.congr_of_eventuallyEq hh.2.symm,
    h.target.congr_of_eventuallyEq ht.symm,fun w hw => ?_⟩
  rw [← (path_near ht w).eq_of_nhds]
  exact (h.jets w hw).congr' (hs.mono fun _ hj => (path_near hj w).eq_of_nhds)

theorem fixed (hy : Tendsto y atTop (𝓝 x)) (hf : ContDiffAt ℝ k f x) :
    Track k y x (fun _ => f) f := by
  refine ⟨hy.eventually (hf.eventually (by simp)),hf,fun w hw => ?_⟩
  suffices ContinuousAt (path w f) x from this.tendsto.comp hy
  clear hy
  induction w generalizing f k with
  | nil => exact hf.continuousAt
  | cons i w ih =>
    cases k with
    | zero => simp at hw
    | succ k => exact ih (k:=k) (D_regular (axis i) hf (by simp)) (by simpa using hw)

theorem const (v : E) : Track k y x (fun _ _ => v) (fun _ => v) := by
  refine ⟨Eventually.of_forall fun _ => contDiffAt_const,contDiffAt_const,fun w _ => ?_⟩
  have hc (l : List (Fin 4)) (v : E) : ∃ t, path l (fun _ => v) = fun _ => t := by
    induction l generalizing v with
    | nil => exact ⟨v,rfl⟩
    | cons i l ih =>
      rw [path,show D (axis i) (fun _ => v) = fun _ => 0 from funext (D_const (axis i) v)]
      exact ih _
  obtain ⟨t,ht⟩ := hc w v
  rw [ht]
  exact tendsto_const_nhds

theorem real {F : ℕ → Vec → ℝ} {f : Vec → ℝ}
    (hs : ∀ᶠ j in atTop, ContDiffAt ℝ k (F j) (y j)) (ht : ContDiffAt ℝ k f x)
    (hv : ∀ w : List (Fin 4), w.length ≤ k →
      Tendsto (fun j => jet w (F j) (y j)) atTop (𝓝 (jet w f x))) : Track k y x F f := by
  refine ⟨hs,ht,fun w hw => ?_⟩
  have hi := hv w.reverse (by simpa using hw)
  simpa only [← path_jet,List.reverse_reverse] using hi

theorem real_jets {F : ℕ → Vec → ℝ} {f : Vec → ℝ} (h : Track k y x F f)
    (w : List (Fin 4)) (hw : w.length ≤ k) :
    Tendsto (fun j => jet w (F j) (y j)) atTop (𝓝 (jet w f x)) := by
  simpa only [path_jet] using h.jets w.reverse (by simpa using hw)

theorem source_diff (h : Track (k+1) y x F f) :
    ∀ᶠ j in atTop, ∀ᶠ z in 𝓝 (y j), DifferentiableAt ℝ (F j) z :=
  h.source.mono fun _ hj =>
    (hj.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by simp)

theorem target_diff (h : Track (k+1) y x F f) :
    ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z :=
  (h.target.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by simp)

end Track
end Vacuum.Cap
