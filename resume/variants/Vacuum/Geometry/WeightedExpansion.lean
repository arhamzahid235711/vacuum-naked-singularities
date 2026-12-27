module

public import Vacuum.Geometry.PrincipalCommutator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Uniform weighted quadratic estimates for smooth-coefficient expansions.
Only the regular coefficients are bounded on a compact set. The estimate
itself is two-sided in u and only asserted off the exceptional surface.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Complex Set Shell

structure Annular (x : Vec) : Prop where
  scale : x 1 ∈ Icc (1:ℝ) 2
  band : Band (x 0/x 1)

theorem Annular.inside {x : Vec} (h : Annular x) : x ∈ patch := by
  have hp : 0 < x 1 := zero_lt_one.trans_le h.scale.1
  have hh := (div_le_iff₀ hp).mp ((le_abs_self _).trans h.band.upper)
  exact ⟨show 0 < x 1-x 0 from by linarith,hp⟩

variable {Q : Type*} {R : Test Q} {A : Atoms Q} {f : Family Q} {e : Q → Vec → ℝ}
    {K : Set Vec} {w : Vec → ℝ}

def Charge (R : Test Q) (K : Set Vec) (w : Vec → ℝ) (e : Q → Vec → ℝ)
    (f : Family Q) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ q x, x ∈ K → R q x → Annular x → w x * normSq (f q x) ≤ C * e q x

theorem Span.charge (h : Span R A f) (hc : IsCompact K) (hk : K ⊆ patch)
    (hn : ∀ x, Annular x → 0 ≤ w x) (hb : ∀ g, A g → Charge R K w e g) :
    Charge R K w e f := by
  induction h with
  | basic he => exact hb _ he
  | zero => exact ⟨0,le_rfl,fun _ _ _ _ _ => by simp⟩
  | add _ _ ha hg =>
    obtain ⟨C,hC,hf⟩ := ha
    obtain ⟨D,hD,hh⟩ := hg
    refine ⟨2*C+2*D,by positivity,fun q x hx hr he => ?_⟩
    exact (mul_le_mul_of_nonneg_left (norm_add ..) (hn x he)).trans
      (by linarith only [hf q x hx hr he,hh q x hx hr he])
  | @mul a g ha _ h =>
    obtain ⟨C,hC,hf⟩ := h
    have hcont : ContinuousOn a K :=
      fun x hx => (ha x (hk hx)).continuousAt.continuousWithinAt
    obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hcont
    refine ⟨B^2*C,by positivity,fun q x hx hr he => ?_⟩
    have h₀ := pow_le_pow_left₀ (norm_nonneg _) (hB x hx) 2
    rw [← normSq_eq_norm_sq] at h₀
    rw [normSq_mul,mul_left_comm,mul_assoc]
    exact mul_le_mul h₀ (hf q x hx hr he) (mul_nonneg (hn x he) (normSq_nonneg _))
      (sq_nonneg _)
  | eq _ he h =>
    obtain ⟨C,hC,hf⟩ := h
    refine ⟨C,hC,fun q x hx hr hq => ?_⟩
    rw [← he q x (hk hx) hr]
    exact hf q x hx hr hq

theorem RowsBound.charge {B : Scale Q} {n : ℕ} {F : Q → Vec → Lie.Rows}
    (h : RowsBound B n F) (hc : IsCompact K) (hk : K ⊆ patch)
    (hb : ∀ i : Slot, ∀ f, B.atoms n i.val f →
      Charge (B.test n) K (fun x => equationWeight (x 0/x 1) i.val) e f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q x, x ∈ K → B.test n q x → Annular x →
      rowEnergy (x 0/x 1) (F q x) ≤ C * e q x := by
  have ha (i : Slot) (x : Vec) (he : Annular x) :=
    (equation_allowed he.band).nonneg i.val
  have hl (i : Slot) := (h.left.get i).charge hc hk (ha i) (hb i)
  have hr (i : Slot) := (h.right.get i).charge hc hk (ha i) (hb i)
  unfold Charge at hl hr
  choose C hC hh using hl
  choose D hD hd using hr
  refine ⟨∑ i, (C i+D i),Finset.sum_nonneg (fun i _ => add_nonneg (hC i) (hD i)),
    fun q x hx ht he => ?_⟩
  rw [rowEnergy,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_add,add_mul,show rowWeight (x 0/x 1) i = equationWeight (x 0/x 1) i.val by
    simp [rowWeight,equationWeight]]
  exact add_le_add (hh i q x hx ht he) (hd i q x hx ht he)

end Vacuum.Geometry.Spin.Spherical.Calc
