module

public import Vacuum.Geometry.TubeBounds
import Mathlib.Tactic.Positivity

/-! Uniform endpoint stability on a compact tube for varying
fields. It uses one additional state derivative in the absolute
size only. No high norms of the unknown trajectories enter. -/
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

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]

theorem rate (n : ℕ) (hk : IsCompact K) (hl : IsCompact L) (hm : L ⊆ interior K)
    (hs : IsCompact S) (hv : Convex ℝ S) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f g p q y z A}, paths K S f p y → paths K S g q z →
      Control (n+1) n S f g B A → Control n n K p q B A → 0 ≤ A →
      ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ L, Near n (y t) (z t) x (C*A) := by
  induction n generalizing E K B with
  | zero =>
    let U : ℝ≥0 := ⟨B,hB⟩
    refine ⟨factor U (1-0),(factor_pos hB (by norm_num)).le,?_⟩
    intro f g p q y z A hy hz hf hp hA t ht x hx
    have hy' := hy.regular hk hs hv (fun _ hu => (hf.left _ hu).smooth)
      (fun _ hu => (hp.left _ hu).smooth) ht (hm hx)
    have hz' := hz.regular hk hs hv (fun _ hu => (hf.right _ hu).smooth)
      (fun _ hu => (hp.right _ hu).smooth) ht (hm hx)
    refine ⟨hz',Size.zero (hy'.sub hz') ?_⟩
    have hr := hy.comparison hz (fun _ _ => Size.lipschitz hB hv hf.right) hA
      (fun _ hu => (hp.relative _ hu).value) (fun _ hu => (hf.relative _ hu.2).value)
      (t,x) ⟨ht,interior_subset (hm hx)⟩
    rw [dist_eq_norm] at hr
    exact hr
  | succ n ih =>
    obtain ⟨V,hV,h₁,h₂⟩ := exists_compact_between hl isOpen_interior hm
    let R := factor B (1-0)*B
    let T := S ×ˢ closedBall (0 : X →L[ℝ] E) R
    have ht : IsCompact T := hs.prod (isCompact_closedBall _ _)
    have hc : Convex ℝ T := hv.prod (convex_closedBall _ _)
    obtain ⟨U,D,hU,hD,hd⟩ := Control.lifted (n+1) n X hs R
    obtain ⟨C,hC,hr⟩ := ih hV h₁ ht hc (show 0 ≤ max (U*B) B by positivity)
    refine ⟨C*max D 1,by positivity,?_⟩
    intro f g p q y z A hy hz hf hp hA t ht' x hx
    have hy' := hy.lifted hs hv h₂ (fun _ hu => (hf.left _ hu).smooth)
      (fun _ hu => (hp.left _ hu).smooth) hB (fun _ hu => (hf.left _ hu).derivative.value)
      hB (fun _ hu => (hp.left _ hu).derivative.value)
    have hz' := hz.lifted hs hv h₂ (fun _ hu => (hf.right _ hu).smooth)
      (fun _ hu => (hp.right _ hu).smooth) hB (fun _ hu => (hf.right _ hu).derivative.value)
      hB (fun _ hu => (hp.right _ hu).derivative.value)
    have hd' := (hd hf).mono (le_max_left (U*B) B)
      (mul_le_mul_of_nonneg_right (le_max_left D 1) hA)
    have hq' := (hp.seed (h₂.trans interior_subset)).mono (le_max_right (U*B) B)
      (le_mul_of_one_le_left hA (le_max_right D 1))
    rw [mul_assoc]
    exact Near.from_seed (hr hy' hz' hd' hq' (by positivity) t ht' x hx)

end Vacuum.Geometry.Transport
