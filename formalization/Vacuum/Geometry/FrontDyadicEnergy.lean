module

public import Vacuum.Geometry.FrontSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Number-independent dyadic iteration at every angular order and
reconstruction of the full coordinate angular norm. The rotation
word on the companion chart is the actual opposite word. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set MeasureTheory Complex
open scoped Topology

variable {n m N p : ℕ} {β A : ℝ} {I : List Direction}
    {E L : ℕ → Tetrad} {F G : ℕ → Scalar}

theorem dyadic_word (p m : ℕ) (hi : I.length ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N β A E L F G, Steps n p m N β A E L F G →
      ∀ i ≤ N, ∀ v ∈ doubled, slice 0 v (plain (turns I m (F i))) ≤ C * A := by
  have ho : (I.map opposite).length ≤ n := by simpa
  obtain ⟨R,hR,hr⟩ := pay_word p m hi
  obtain ⟨S,hS,hs⟩ := pay_word p m ho
  obtain ⟨U,hU,hu⟩ := start_word m hi
  obtain ⟨V,hV,hv⟩ := start_word m ho
  let C := 16*U + 64*(16*V) + 2*(R+64*S)
  refine ⟨C,by unfold C; positivity,fun N β A E L F G h i => ?_⟩
  let H (i : ℕ) := turns I m (F i)
  let J (i : ℕ) := turns (I.map opposite) m (G i)
  have hh (j : ℕ) (hj : j ≤ N) : WordBand 1 (H j) :=
    (h.left j hj).smooth.turn _ (by omega)
  have hj (j : ℕ) (hj : j ≤ N) : WordBand 1 (J j) :=
    (h.right j hj).smooth.turn _ (by simpa using Nat.lt_succ_of_le hi)
  have hw (j : ℕ) (ht : j ≤ N) : Shared m (H j) (J j) :=
    (h.shared j ht).words (h.left _ ht).smooth (h.right _ ht).smooth (by omega)
  have hA := h.size
  have ht (j : ℕ) (hd : j ≤ N) (v : ℝ) (h₀ : v ∈ doubled) :
      energy p (H j) v ≤ energy p (H j) 1 + (R+64*S)*A := by
    have he := moving_front p h.small (h.left _ hd).frame (h.right _ hd).frame
      (hh _ hd) (hj _ hd) (h.clock _ hd) (hw _ hd) h₀
    apply he.trans
    rw [add_mul,mul_assoc 64]
    exact add_le_add le_rfl (add_le_add (hr _ _ _ _ h.small (h.left _ hd))
      (mul_le_mul_of_nonneg_left (hs _ _ _ _ h.small (h.right _ hd)) (by norm_num)))
  have hl : ∀ i ≤ N, ∀ v ∈ doubled, energy p (H i) v ≤ C*A := by
    intro j
    induction j with
    | zero =>
      intro h₀ v hy
      have he := energy_start p (hh _ h₀) (hj _ h₀) (hw _ h₀)
      have ha := hu _ _ (h.left _ h₀).smooth h.leftInitial
      have hb := hv _ _ (h.right _ h₀).smooth h.rightInitial
      change slice 0 1 (plain (H 0)) ≤ _ at ha
      change slice 0 1 (plain (J 0)) ≤ _ at hb
      unfold C
      linarith only [ha,hb,he,ht 0 h₀ v hy,mul_nonneg hR hA,mul_nonneg hS hA]
    | succ j ih =>
      intro hn v hy
      have h₀ : j ≤ N := by omega
      have he : energy p (H (j+1)) 1 = (1/2)*energy p (H j) 2 :=
        ((h.seam j hn).words (h.left _ h₀).smooth (h.left _ hn).smooth m
          (J:=I) (by omega)).half
      have hp := ih h₀ 2 (by constructor <;> norm_num)
      unfold C at hp ⊢
      linarith only [he,hp,ht _ hn v hy,mul_nonneg hU hA,mul_nonneg hV hA]
  exact fun hi v hy => (energy_lower p (hh i hi) hy).trans (hl i hi v hy)

def realized (n p m : ℕ) : Transfer.Claim := fun f u v A =>
  u = 0 ∧ v ∈ doubled ∧ ∃ N β E L F G i,
    Steps n p m N β A E L F G ∧ i ≤ N ∧ f = F i

theorem dyadic_angular (n p m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N β A E L F G, Steps n p m N β A E L F G →
      ∀ i ≤ N, ∀ v ∈ doubled, slice 0 v (cutSq n (F i)) ≤ C * A := by
  have ht : ∀ I : List Direction, I.length ≤ n → ∃ C : ℝ, 0 ≤ C ∧ ∀ f u v d,
      onTile base u v → sliceReg (n+1) f u v → realized n p m f u v d →
      slice u v (plain (turns I m f)) ≤ C*d := by
    intro J hJ
    obtain ⟨C,hC,hb⟩ := dyadic_word p m hJ
    refine ⟨C,hC,?_⟩
    rintro f _ v d _ _ ⟨rfl,hv,N,β,E,L,F,G,i,h,hi,rfl⟩
    exact hb _ _ _ _ _ _ _ h _ hi v hv
  obtain ⟨C,hC,hb⟩ := inverse m compact inside ht
  refine ⟨C,hC,fun N β A E L F G h i hi v hv => ?_⟩
  exact hb _ _ _ _ (valid hv) ((h.left i hi).smooth _ hv)
    ⟨rfl,hv,N,β,E,L,F,G,i,h,hi,rfl⟩

end Vacuum.Geometry.Spin.Spherical.Round.Front
