module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Two steps of MS-R7a. The curvature decomposition, regular cone isometry,
homothetic double-null coordinates and the metric comparison are analytic
inputs. We check the axial stabilizer and the two strict graph comparisons.
-/

namespace Vacuum.MarkedCut

/-- A transverse component of [E+iB,W+iD]=0 after removing the nonzero
eigenvalue multiplier 3. No lower bound on the electric part is needed. -/
theorem transverse {e b w d : ℝ} (hb : b ≠ 0)
    (hr : e*w - b*d = 0) (hi : e*d + b*w = 0) : w = 0 ∧ d = 0 := by
  have h : e^2 + b^2 ≠ 0 := by
    have : 0 < b^2 := sq_pos_of_ne_zero hb
    linarith [sq_nonneg e]
  constructor
  · apply (mul_eq_zero.mp (show (e^2+b^2)*w = 0 by
      linear_combination e * hr + b * hi)).resolve_left h
  · apply (mul_eq_zero.mp (show (e^2+b^2)*d = 0 by
      linear_combination -b * hr + e * hi)).resolve_left h

/-- Invariance of dI evaluated on the third spatial basis vector. In
particular the transverse derivatives p,q need not vanish. -/
theorem no_boost {e b wx wy dx dy dz p q t : ℝ} (hb : b ≠ 0)
    (hx : e*wx - b*dx = 0) (ix : e*dx + b*wx = 0)
    (hy : e*wy - b*dy = 0) (iy : e*dy + b*wy = 0)
    (ht : t ≠ 0) (hi : dz*t + wy*p - wx*q = 0) :
    wx = 0 ∧ wy = 0 ∧ dx = 0 ∧ dy = 0 ∧ dz = 0 := by
  obtain ⟨rfl,rfl⟩ := transverse hb hx ix
  obtain ⟨rfl,rfl⟩ := transverse hb hy iy
  simpa [ht] using hi

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- At U=-1 on the strict set let h be minus the second optical label of
the longer interior evaluated on the shorter graph, extended by zero.
L is V_λ, O is Ω², B and K differentiate h along the shift and rotation,
respectively, Q is the squared angular gradient. The equations are the
squared norm of d(V+ρh) and the two possible null graph identities.
No derivative of h on the boundary of the strict set is required. -/
def Side (a b h : X → ℝ) : Prop :=
  Continuous h ∧ (∀ x, 0 < h x ↔ a x < b x) ∧
  ∀ x, a x < b x →
    ∃ (L O Q B K N : ℝ) (s r : ℝ → X),
      0 < L ∧ 0 < O ∧ 0 ≤ Q ∧ s 0 = x ∧ r 0 = x ∧
      HasDerivAt (h ∘ s) B 0 ∧ HasDerivAt (h ∘ r) K 0 ∧
      h x - B + O*Q = O*L^2*N ∧
      (N = 0 ∨ K = -L*N)

theorem ordered {a b h : X → ℝ} (D : Side a b h) : ∀ x, b x ≤ a x := by
  obtain ⟨hc,hp,hd⟩ := D
  intro x
  by_contra! hlt
  obtain ⟨m,_,hm⟩ := isCompact_univ.exists_isMaxOn ⟨x,Set.mem_univ x⟩ hc.continuousOn
  have hpos : 0 < h m := lt_of_lt_of_le ((hp x).mpr hlt) (hm (Set.mem_univ x))
  obtain ⟨L,O,Q,B,K,N,s,r,hL,hO,hQ,hs,hr,ds,dr,eq,hn⟩ := hd m ((hp m).mp hpos)
  have vanish : ∀ (f : ℝ → X) (P : ℝ), f 0 = m →
      HasDerivAt (h ∘ f) P 0 → P = 0 := by
    intro f P hf hd'
    have hmax : IsLocalMax (h ∘ f) 0 := by
      apply Filter.Eventually.of_forall
      intro t
      simp only [Function.comp_apply, hf]
      exact hm (Set.mem_univ (f t))
    exact hmax.hasDerivAt_eq_zero hd'
  have hz : N = 0 := by
    rcases hn with hz | hz
    · exact hz
    · rw [vanish r K hr dr, eq_comm] at hz
      exact (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr hL.ne')
  rw [vanish s B hs ds, hz, mul_zero, sub_zero] at eq
  exact (ne_of_gt (add_pos_of_pos_of_nonneg hpos (mul_nonneg hO.le hQ))) eq

theorem same_terminal_cut {a b h₂ h₁ : X → ℝ}
    (D₂ : Side a b h₂) (D₁ : Side b a h₁) : a = b :=
  funext fun x => le_antisymm (ordered D₁ x) (ordered D₂ x)


end Vacuum.MarkedCut
