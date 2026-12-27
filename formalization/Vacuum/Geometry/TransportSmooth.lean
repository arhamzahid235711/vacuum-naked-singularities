module

public import Vacuum.Geometry.TransportTangent

/-! Smooth endpoint dependence for a state-space ODE. This is valid
for each fixed smooth repair, even when derivatives above the finite
reserve are unbounded along the family. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Transport

open Set Filter Metric Vacuum.Flow
open scoped Topology ContDiff NNReal
universe u

variable {X E : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  {f g : E → E} {p q : X → E} {x : X} {y z : ℝ → X → E}
  {K L : Set X} {S : Set E} {A B t : ℝ}

abbrev paths (K : Set X) (S : Set E) (f : E → E) (p : X → E) (y : ℝ → X → E) :=
  Bunch 0 1 K S (fun _ => f) p y

def Regular (S : Set E) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : E → F) := ∀ x ∈ S, ContDiffAt ℝ ∞ h x

theorem field (hf : Regular S f) : Flow.Field 0 1 S (fun _ => f) := by
  refine ⟨?_,fun _ _ x hx => (hf x hx).differentiableAt (by simp),?_⟩
  · intro z hz
    exact ((hf _ hz.2).continuousAt.comp continuousAt_snd).continuousWithinAt
  intro z hz
  exact (((hf _ hz.2).fderiv_right (by simp : ∞+1 ≤ ∞)).continuousAt.comp
    continuousAt_snd).continuousWithinAt

theorem seed_regular (hp : Regular K p) : Regular K (Flow.seed p) :=
  fun x hx => (hp x hx).prodMk ((hp x hx).fderiv_right (by simp))

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ X] in
theorem paths.lifted (h : paths K S f p y)
    (hs : IsCompact S) (hv : Convex ℝ S) (hl : L ⊆ interior K)
    (hf : Regular S f) (hp : Regular K p)
    (hA : 0 ≤ A) (ha : ∀ x ∈ S, ‖fderiv ℝ f x‖ ≤ A)
    (hB : 0 ≤ B) (hb : ∀ x ∈ K, ‖fderiv ℝ p x‖ ≤ B) :
    paths L (S ×ˢ closedBall (0 : X →L[ℝ] E) (factor A (1-0)*B))
      (lift X f) (Flow.seed p) (Flow.first y) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  exact h.lift zero_le_one (field hf) hs hv hl
    (fun x hx => (hp x hx).differentiableAt (by simp)) hA (fun z hz => ha _ hz.2) hB hb

theorem paths.regular (h : paths K S f p y)
    (hk : IsCompact K) (hs : IsCompact S) (hv : Convex ℝ S)
    (hf : Regular S f) (hp : Regular K p) (ht : t ∈ Icc (0:ℝ) 1)
    (hx : x ∈ interior K) : ContDiffAt ℝ ∞ (y t) x := by
  rw [contDiffAt_infty]
  intro n
  induction n generalizing E K with
  | zero =>
    have he := field hf
    obtain ⟨D,hd⟩ := he.lip hs hv
    have hc := h.cont hd (fun _ hu => (hp _ hu).continuousAt.continuousWithinAt)
    rw [Nat.cast_zero,contDiffAt_zero]
    exact ⟨K,mem_interior_iff_mem_nhds.mp hx,hc.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hu => ⟨ht,hu⟩)⟩
  | succ n ih =>
    let _ := FiniteDimensional.completeSpace ℝ E
    obtain ⟨L,hL,hl,hl'⟩ := exists_compact_between (isCompact_singleton (x:=x))
      isOpen_interior (singleton_subset_iff.mpr hx)
    obtain ⟨A,hA,ha⟩ := compact_size 1 hs hf
    obtain ⟨B,hB,hb⟩ := compact_size 1 hk hp
    have hh := h.lifted hs hv hl' hf hp hA (fun _ hu => (ha _ hu).derivative.value)
      hB (fun _ hu => (hb _ hu).derivative.value)
    have hh' := ih hh hL (hs.prod (isCompact_closedBall _ _))
      (hv.prod (convex_closedBall _ _)) (fun _ hu => lift_regular (hf _ hu.1))
      (fun _ hu => seed_regular hp _ (interior_subset (hl' hu))) (hl (mem_singleton _))
    have hh'' := h.first_active zero_le_one (field hf) hs hv (Subset.rfl (s:=interior K))
      (fun _ hu => (hp _ hu).differentiableAt (by simp)) _ ht _ hx
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨fderiv ℝ (y t),⟨_,hh'',fun _ hu => DifferentiableAt.hasFDerivAt hu⟩,hh'.snd⟩

end Vacuum.Geometry.Transport
