module

public import Vacuum.Geometry.WeightedExpansion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The complete low/high estimate for the commutator of a general
conormal first-order defect. It does not require smallness, a field
equation, or any control of an ordinary normal derivative of a defect.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Complex Set Shell

def low (n : ℕ) := (n+1)/2

theorem low_split {a b n : ℕ} (h : a + b ≤ n+1) : a ≤ low n ∨ b ≤ low n := by
  unfold low
  omega

theorem low_le (n : ℕ) : low n ≤ n := by unfold low; omega

def fieldSum (n : ℕ) (Y : Vec → Pack) (x : Vec) :=
  packInputs.total (equationWeight (x 0/x 1)) n Y x

theorem fieldSum_nonneg (n : ℕ) (Y : Vec → Pack) {x : Vec} (hx : Annular x) :
    0 ≤ fieldSum n Y x := by
  unfold fieldSum Inputs.total
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg ((equation_allowed hx.band).nonneg _) (sumSq_nonneg ..)

theorem fieldSum_ge (Y : Vec → Pack) (r : Fin 5) {x : Vec} (hx : Annular x)
    {n : ℕ} {J : List Slot} (hJ : J.length ≤ n) :
    equationWeight (x 0/x 1) r.val * normSq (iter J (packInputs.field r Y) x) ≤
      fieldSum n Y x := by
  have he := (equation_allowed hx.band).nonneg
  exact (mul_le_mul_of_nonneg_left (sumSq_ge hJ _ _) (he _)).trans
    (Finset.single_le_sum
      (f:=fun i : Fin 5 =>
        equationWeight (x 0/x 1) i.val * sumSq n (packInputs.field i Y) x)
      (fun _ _ => mul_nonneg (he _) (sumSq_nonneg ..)) (Finset.mem_univ r))

theorem fieldSum_le (n : ℕ) (Y : Vec → Pack) {x : Vec} (hx : Annular x) :
    fieldSum n Y x ≤ curvatureSum n Y x := by
  rw [fieldSum,← curvature_total,Inputs.total,Inputs.total]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sumSq_nonneg ..)
  unfold equationWeight curvatureWeight
  split_ifs <;> first | exact le_rfl | exact hx.band.strong

namespace Defect

def velocitySum (n : ℕ) (b : Drift) (x : Vec) :=
  ∑ i, sumSq n (velocities.field i b) x

theorem velocitySum_nonneg (n : ℕ) (b : Drift) (x : Vec) : 0 ≤ velocitySum n b x :=
  Finset.sum_nonneg fun _ _ => sumSq_nonneg ..

theorem velocitySum_ge (b : Drift) (i : Slot × Slot) (x : Vec)
    {n : ℕ} {I : List Slot} (hI : I.length ≤ n) :
    normSq (iter I (velocities.field i b) x) ≤ velocitySum n b x :=
  (sumSq_ge hI _ _).trans (Finset.single_le_sum
    (f:=fun i => sumSq n (velocities.field i b) x)
    (fun _ _ => sumSq_nonneg ..) (Finset.mem_univ i))

def cost (n : ℕ) (q : Data) (x : Vec) :=
  velocitySum (low n) q.1 x * fieldSum n q.2 x +
    velocitySum n q.1 x * fieldSum (low n) q.2 x

theorem cost_nonneg (n : ℕ) (q : Data) {x : Vec} (hx : Annular x) : 0 ≤ cost n q x :=
  add_nonneg (mul_nonneg (velocitySum_nonneg ..) (fieldSum_nonneg _ _ hx))
    (mul_nonneg (velocitySum_nonneg ..) (fieldSum_nonneg _ _ hx))

theorem term_cost (i : Slot × Slot) (r : Fin 5) {I J : List Slot} {n : ℕ} (q : Data)
    {x : Vec} (hx : Annular x) (hI : I.length ≤ n) (hJ : J.length ≤ n)
    (hs : I.length + J.length ≤ n+1) :
    equationWeight (x 0/x 1) r.val * normSq (term i r I J q x) ≤ cost n q x := by
  rw [term,normSq_mul,mul_left_comm,cost]
  have hn := mul_nonneg ((equation_allowed hx.band).nonneg r.val)
    (normSq_nonneg (iter J (packInputs.field r q.2) x))
  rcases low_split hs with ha|ha
  · exact (mul_le_mul (velocitySum_ge _ _ _ ha) (fieldSum_ge _ _ hx hJ) hn
      (velocitySum_nonneg ..)).trans (le_add_of_nonneg_right
        (mul_nonneg (velocitySum_nonneg ..) (fieldSum_nonneg _ _ hx)))
  · exact (mul_le_mul (velocitySum_ge _ _ _ hI) (fieldSum_ge _ _ hx ha) hn
      (velocitySum_nonneg ..)).trans (le_add_of_nonneg_left
        (mul_nonneg (velocitySum_nonneg ..) (fieldSum_nonneg _ _ hx)))

theorem estimate (J : List Mode) {K : Set Vec} (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q x, x ∈ K → test J.length q x → Annular x →
      rowEnergy (x 0/x 1) (error J q x) ≤ C * cost J.length q x := by
  apply (expansion J).charge hc hk
  rintro h _ ⟨i,r,I,L,hI,hL,hs,rfl⟩
  refine ⟨4^h.val,by positivity,fun q x _ _ hx => ?_⟩
  simp only [weight,U,normSq_mul,map_pow,normSq_ofReal,← sq]
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right
    ((equation_allowed hx.band).leak hx.scale hx.band h.val r.val) (normSq_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (term_cost i r q hx hI hL hs) (by positivity)

end Defect
end Vacuum.Geometry.Spin.Spherical.Calc
