module

public import Vacuum.Geometry.ConormalRaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite squared derivative budgets through order n. All constants in
the estimates are uniform on a compact chart for every individual
regularization within the stated differentiability class.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Complex Set

def bundle : ℕ → Finset (List Slot)
  | 0 => {[]}
  | n+1 => insert [] (Finset.univ.biUnion fun i => (bundle n).image (i :: ·))

theorem mem_bundle (n : ℕ) (I : List Slot) : I ∈ bundle n ↔ I.length ≤ n := by
  induction n generalizing I with
  | zero => simp [bundle]
  | succ n ih =>
    cases I with
    | nil => simp [bundle]
    | cons i I => simp [bundle,ih]

def sumSq (n : ℕ) (f : Scalar) (x : Vec) := ∑ I ∈ bundle n, normSq (iter I f x)

theorem sumSq_nonneg (n : ℕ) (f : Scalar) (x : Vec) : 0 ≤ sumSq n f x :=
  Finset.sum_nonneg (fun _ _ => normSq_nonneg _)

theorem sumSq_ge {I : List Slot} {n : ℕ} (hI : I.length ≤ n) (f : Scalar) (x : Vec) :
    normSq (iter I f x) ≤ sumSq n f x :=
  Finset.single_le_sum (f:=fun J => normSq (iter J f x))
    (fun _ _ => normSq_nonneg _) ((mem_bundle n I).mpr hI)

variable {Q : Type*} {R : Test Q} {A : Atoms Q} {f : Family Q}
  {K : Set Vec} {e : Q → Vec → ℝ}

def Budget (R : Test Q) (K : Set Vec) (e : Q → Vec → ℝ) (f : Family Q) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ q x, x ∈ K → R q x → normSq (f q x) ≤ C * e q x

theorem Span.budget (h : Span R A f) (hc : IsCompact K) (hp : K ⊆ patch)
    (hn : ∀ q x, 0 ≤ e q x) (hb : ∀ g, A g → ∀ q x, normSq (g q x) ≤ e q x) :
    Budget R K e f := by
  have hg (g : Family Q) (ha : A g) : Bound R K (fun q x => Real.sqrt (e q x)) g := by
    refine ⟨1,zero_le_one,fun q x _ _ => ?_⟩
    rw [one_mul]
    apply Real.le_sqrt_of_sq_le
    rw [← normSq_eq_norm_sq]
    exact hb g ha q x
  obtain ⟨C,_,hC⟩ := h.bound hc hp hg
  refine ⟨C^2,sq_nonneg _,fun q x hx hr => ?_⟩
  have he := pow_le_pow_left₀ (norm_nonneg _) (hC q x hx hr) 2
  rwa [← normSq_eq_norm_sq,mul_pow,Real.sq_sqrt (hn q x)] at he

theorem Budget.add {g : Family Q} (hf : Budget R K e f) (hg : Budget R K e g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q x, x ∈ K → R q x →
      normSq (f q x) + normSq (g q x) ≤ C * e q x := by
  obtain ⟨C,hC,hc⟩ := hf
  obtain ⟨D,hD,hd⟩ := hg
  refine ⟨C+D,add_nonneg hC hD,fun q x hx hr => ?_⟩
  rw [add_mul]
  exact add_le_add (hc q x hx hr) (hd q x hx hr)

namespace Repair

def errorCost (n : ℕ) (i : Slot) (P : Scalar) (x : Vec) :=
  sumSq n P x + if i=0 ∧ 0<n then sumSq (n-1) (normal P) x else 0

theorem error_budget {n : ℕ} {F : Family Scalar} (i : Slot) (h : Level scale n i.val F)
    (hc : IsCompact K) (hk : K ⊆ patch) : Budget (test n) K (errorCost n i) F := by
  have hn (P : Scalar) (x : Vec) :
      0 ≤ if i=0 ∧ 0<n then sumSq (n-1) (normal P) x else 0 := by
    split
    · exact sumSq_nonneg ..
    · exact le_rfl
  apply (corrected_terms i h).budget hc hk
  · exact fun P x => add_nonneg (sumSq_nonneg ..) (hn P x)
  · intro g hg P x
    rcases hg with ⟨J,hJ,rfl⟩|⟨hi,J,hJ,rfl⟩
    · exact (sumSq_ge hJ P x).trans (le_add_of_nonneg_right (hn P x))
    · rw [errorCost,ite_eq_left (And.intro hi (by omega))]
      exact (sumSq_ge (I:=J) (n:=n-1) (by omega) _ _).trans
        (le_add_of_nonneg_left (sumSq_nonneg ..))

theorem exceptional_budget (J : List Mode) (i : Slot) (hc : IsCompact K)
    (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P x, x ∈ K → test J.length P x →
      normSq ((error J P x).1 i) + normSq ((error J P x).2 i) ≤
        C * errorCost J.length i P x :=
  (error_budget i ((correction J).left.get i) hc hk).add
    (error_budget i ((correction J).right.get i) hc hk)

end Repair
end Vacuum.Geometry.Spin.Spherical.Calc
