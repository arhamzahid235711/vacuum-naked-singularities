module

public import Vacuum.Fixed.CurlCoordinates
public import Vacuum.Fixed.MarkedCurl
import Mathlib.Tactic.Linarith

/-!
# Ranges of the projections in the marked sphere

For a cutoff ℓ₀ we keep precisely the degrees 2 through ℓ₀ in
the first row and the degrees strictly above ℓ₀ in the second.
The coefficient package uses n = ⌊ℓ₀/2⌋. This section includes
every odd degree in the geometric statements.
-/

@[expose] public section
noncomputable section
namespace Vacuum.Fixed.Zonal

def LowEq (l : ℕ) (f g : ℝ → ℝ) := ∀ j, 2 ≤ j → j ≤ l → moment f j = moment g j
def HighEq (l : ℕ) (f g : ℝ → ℝ) := ∀ j, l < j → moment f j = moment g j

variable {k : ℕ} {a b : Coeff} {f g : ℝ → ℝ}

theorem low_iff (l : ℕ) (ha : Represents k a f) (hb : Represents k b g)
    (hf : Invariant f) (hg : Invariant g) : project (l/2) a = project (l/2) b ↔ LowEq l f g := by
  constructor
  · intro h j h₂ hl
    by_cases he : j % 2 = 0
    · let i : Fin (l/2) := ⟨j/2-1,by omega⟩
      have hdeg : 2*(i.val+1) = j := by dsimp [i]; omega
      have heq := congrFun h i
      rw [project,project,ha.coordinate,hb.coordinate,hdeg] at heq
      exact mul_left_cancel₀ (pow_pos (freq_pos _) k).ne'
        (mul_left_cancel₀ (pow_pos (freq_pos _) 2).ne' heq)
    rw [show j = 2*(j/2)+1 by omega,moment_odd hf,moment_odd hg]
  intro h
  funext i
  have hi := i.isLt
  rw [project,project,ha.coordinate,hb.coordinate,h _ (by omega) (by omega)]

theorem high_iff (l : ℕ) (ha : Represents k a f) (hb : Represents k b g)
    (hf : Invariant f) (hg : Invariant g) :
    high (l/2+1) a = high (l/2+1) b ↔ HighEq l f g := by
  constructor
  · intro h j hl
    by_cases he : j % 2 = 0
    · have heq := congrArg (fun x : Coeff => x (j/2)) h
      have hi : ¬ j/2 < l/2+1 := by omega
      rw [high_apply,high_apply,ite_eq_right hi,ite_eq_right hi,ha.coordinate,hb.coordinate,
        show 2*(j/2) = j by omega] at heq
      exact mul_left_cancel₀ (pow_pos (freq_pos _) k).ne' heq
    rw [show j = 2*(j/2)+1 by omega,moment_odd hf,moment_odd hg]
  intro h
  apply lp.ext
  funext i
  rw [high_apply,high_apply]
  split
  · rfl
  rw [ha.coordinate,hb.coordinate,h _ (by omega)]

theorem Represents.congr (h : Represents k a f) (he : Set.EqOn f g heights) :
    Represents k a g := by
  intro i
  rw [h i]
  exact pair_congr he (fun _ _ => rfl)

theorem Invariant.congr (h : Invariant f) (he : Set.EqOn f g heights) : Invariant g := by
  intro x hx
  rw [← he (show -x ∈ heights from abs_le.mp (by rwa [abs_neg])),
    ← he (abs_le.mp hx),h x hx]

end Vacuum.Fixed.Zonal
