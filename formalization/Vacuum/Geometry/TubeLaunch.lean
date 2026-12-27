module

public import Vacuum.Geometry.TubeRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Existence, smooth persistence and a linear comparison estimate
for a fixed reference trajectory in a strict state tube. Neither
constants nor trajectory selection use a derivative above n+1. -/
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

theorem Near.size (hh : Near n p q x A) (hq : Size n q x B) : Size n p x (A+B) := by
  simpa only [sub_add_cancel] using hh.error.add hq

theorem control_of_near {m : ℕ} (hm : m ≤ n) (ha : 0 ≤ A)
    (hh : ∀ x ∈ K, Near n p q x A) (hq : ∀ x ∈ K, Size n q x B) :
    Control n m K p q (A+B) A :=
  ⟨fun _ hx => (hh _ hx).size (hq _ hx),
    fun _ hx => (hq _ hx).mono (le_add_of_nonneg_left ha),
    fun _ hx => (hh _ hx).lower hm⟩

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]

theorem launch (n : ℕ) (hk : IsCompact K) (hl : IsCompact L) (hm : L ⊆ interior K)
    (hs : IsCompact S) (hv : Convex ℝ S) (hf : Regular S f) (hp : Regular K p)
    (hy : paths K S f p y)
    (hi : MapsTo (Function.uncurry y) (strip 0 1 K) (interior S)) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ {g q A}, 0 ≤ A → A ≤ δ →
      (∀ x ∈ S, Near (n+1) g f x A) → (∀ x ∈ K, Near n q p x A) →
      ∃ z, paths K S g q z ∧
        ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ L, Near n (z t) (y t) x (C*A) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  obtain ⟨F,hF,hf'⟩ := compact_size (n+1) hs hf
  obtain ⟨P,hP,hp'⟩ := compact_size n hk hp
  let B : ℝ≥0 := ⟨1+max F P,by positivity⟩
  have hf₁ : F ≤ B := (le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one)
  have hlip := Size.lipschitz B.coe_nonneg hv (fun x hx => (hf' x hx).mono hf₁)
  have hc := hy.cont (fun _ _ => hlip)
    (fun _ hx => (hp _ hx).continuousAt.continuousWithinAt)
  have hu := (isCompact_Icc.prod hk).image_of_continuousOn hc
  obtain ⟨r,hr,ha⟩ := hu.exists_cthickening_subset_open isOpen_interior hi.image_subset
  have hr' (u) (hu : u ∈ strip (0:ℝ) 1 K) :
      closedBall (Function.uncurry y u) r ⊆ S :=
    (closedBall_subset_cthickening (mem_image_of_mem _ hu) _).trans
      (ha.trans interior_subset)
  let L₀ := factor (↑(B*2 : ℝ≥0)) (1-0)
  have hL : 0 < L₀ := factor_pos (by positivity) (by norm_num)
  obtain ⟨C,hC,hrate⟩ := rate n hk hl hm hs hv B.coe_nonneg
  refine ⟨min 1 (r/L₀),C,lt_min one_pos (div_pos hr hL),hC,?_⟩
  intro g q A hA hδ hg hq
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hδ
  have hfg := (control_of_near (Nat.le_succ n) hA hg hf').mono
    (show A+F ≤ B from add_le_add h₁ (le_max_left _ _)) le_rfl
  have hpq := (control_of_near le_rfl hA hq hp').mono
    (show A+P ≤ B from add_le_add h₁ (le_max_right _ _)) le_rfl
  have hc' := (field (f:=g) (S:=S) (fun _ hx => (hg _ hx).smooth)).cont
  have hh : L₀*A ≤ r := (mul_comm ..).trans_le ((le_div_iff₀ hL).mp h₂)
  obtain ⟨z,hz⟩ := hy.exists_close (q:=q) (g:=fun _ => g) (K:=B) (L:=B)
    zero_le_one hr hr' hc' (fun _ _ _ hx => (hfg.left _ hx).value)
    (fun _ _ => Size.lipschitz B.coe_nonneg hv hfg.left) hA hh
    (fun _ hx => (dist_comm ..).trans_le (hq _ hx).value)
    (fun _ hx => (dist_comm ..).trans_le (hg _ hx.2).value)
  exact ⟨z,hz,hrate hz hy hfg hpq hA⟩

end Vacuum.Geometry.Transport
