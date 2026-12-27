module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Positivity

/-! Local quantitative jets for the regular optical launch. The
norms are ordinary Fréchet norms on the physical chart. Smoothness
is qualitative. Only the listed finite order is priced. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Transport

open Set Filter Metric
open scoped Topology ContDiff
universe u

variable {X E F G : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {n m : ℕ} {x : X} {f g : X → E} {h : X → F}
  {A B C : ℝ}

structure Size (n : ℕ) (f : X → E) (x : X) (A : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  jet : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ A

namespace Size

theorem value (h : Size n f x A) : ‖f x‖ ≤ A := by
  simpa only [norm_iteratedFDeriv_zero] using h.jet 0 (Nat.zero_le _)

theorem nonneg (h : Size n f x A) : 0 ≤ A := (norm_nonneg _).trans h.value

theorem mono (h : Size n f x A) (hA : A ≤ B) : Size n f x B :=
  ⟨h.smooth,fun i hi => (h.jet i hi).trans hA⟩

theorem lower (h : Size n f x A) (hm : m ≤ n) : Size m f x A :=
  ⟨h.smooth,fun i hi => h.jet i (hi.trans hm)⟩

theorem zero (h : ContDiffAt ℝ ∞ f x) (hv : ‖f x‖ ≤ A) : Size 0 f x A :=
  ⟨h,by intro i hi; obtain rfl := Nat.eq_zero_of_le_zero hi; simpa using hv⟩

theorem derivative (h : Size (n+1) f x A) : Size n (fderiv ℝ f) x A :=
  ⟨h.smooth.fderiv_right (by simp),fun i hi => by
    rw [norm_iteratedFDeriv_fderiv]
    exact h.jet _ (Nat.succ_le_succ hi)⟩

theorem succ (hs : ContDiffAt ℝ ∞ f x) (hv : ‖f x‖ ≤ A)
    (hd : Size n (fderiv ℝ f) x A) : Size (n+1) f x A := by
  refine ⟨hs,?_⟩
  intro i hi
  cases i with
  | zero => simpa using hv
  | succ i =>
    rw [← norm_iteratedFDeriv_fderiv]
    exact hd.jet _ (Nat.le_of_succ_le_succ hi)

theorem congr (hf : Size n f x A) (he : f =ᶠ[𝓝 x] g) : Size n g x A := by
  refine ⟨hf.smooth.congr_of_eventuallyEq he.symm,fun i hi => ?_⟩
  rw [← (he.iteratedFDeriv (𝕜:=ℝ) i).self_of_nhds]
  exact hf.jet _ hi

theorem pair (hf : Size n f x A) (hh : Size n h x B) :
    Size n (fun p => (f p,h p)) x (max A B) := by
  refine ⟨hf.smooth.prodMk hh.smooth,fun i hi => ?_⟩
  rw [iteratedFDeriv_prodMk hf.smooth hh.smooth (by simp),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (hf.jet i hi) (hh.jet i hi)

theorem add (hf : Size n f x A) (hg : Size n g x B) : Size n (f+g) x (A+B) := by
  refine ⟨hf.smooth.add hg.smooth,fun i hi => ?_⟩
  rw [iteratedFDeriv_add_apply (hf.smooth.of_le (by simp)) (hg.smooth.of_le (by simp))]
  exact (norm_add_le ..).trans (add_le_add (hf.jet i hi) (hg.jet i hi))

theorem post (hf : Size n f x A) (L : E →L[ℝ] F) :
    Size n (L ∘ f) x (‖L‖*A) :=
  ⟨L.contDiff.contDiffAt.comp x hf.smooth,fun i hi =>
    (L.norm_iteratedFDeriv_comp_left hf.smooth (n:=i) (by simp)).trans
      (mul_le_mul_of_nonneg_left (hf.jet i hi) (norm_nonneg _))⟩

end Size

structure Near (n : ℕ) (f g : X → E) (x : X) (A : ℝ) : Prop where
  ref : ContDiffAt ℝ ∞ g x
  error : Size n (f-g) x A

namespace Near

theorem smooth (hf : Near n f g x A) : ContDiffAt ℝ ∞ f x := by
  simpa using hf.error.smooth.add hf.ref

theorem value (hf : Near n f g x A) : dist (f x) (g x) ≤ A := by
  rw [dist_eq_norm]
  exact hf.error.value

theorem lower (hf : Near n f g x A) (hm : m ≤ n) : Near m f g x A :=
  ⟨hf.ref,hf.error.lower hm⟩

theorem mono (hf : Near n f g x A) (hA : A ≤ B) : Near n f g x B :=
  ⟨hf.ref,hf.error.mono hA⟩

theorem derivative (hf : Near (n+1) f g x A) :
    Near n (fderiv ℝ f) (fderiv ℝ g) x A := by
  refine ⟨hf.ref.fderiv_right (by simp),hf.error.derivative.congr ?_⟩
  have hu (v : X → E) (hv : ContDiffAt ℝ ∞ v x) :
      ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v y :=
    ((hv.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
      (fun _ h => h.differentiableAt one_ne_zero)
  filter_upwards [hu f hf.smooth,hu g hf.ref] with y hy hz
  exact fderiv_sub hy hz

theorem pair {k : X → F} (hf : Near n f g x A) (hh : Near n h k x B) :
    Near n (fun p => (f p,h p)) (fun p => (g p,k p)) x (max A B) :=
  ⟨hf.ref.prodMk hh.ref,hf.error.pair hh.error⟩

end Near

end Vacuum.Geometry.Transport
