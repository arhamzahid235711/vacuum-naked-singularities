module

public import Vacuum.Global.ChronologicalPush

/-!
# Flattening a countable sequence of finite timelike paths

No bound on the number of segments in each piece is needed. The
specified events occur along a subsequence of the integer times.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient

variable {X I : Type*} [TopologicalSpace X] {M : Ambient X I}
  {x y : X} {p : ℕ → X}

theorem StrictPath.enumerate (h : M.StrictPath x y) :
    ∃ l : ℕ, 0 < l ∧ ∃ f : ℕ → X, f 0 = y ∧ f l = x ∧
      ∀ i < l, M.Before (f (i+1)) (f i) := by
  induction h with
  | @single y h =>
    refine ⟨1,by decide,fun i => if i = 0 then y else x,rfl,rfl,?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    exact h
  | @tail y z _ h ih =>
    obtain ⟨l,_,f,h₀,hl,hs⟩ := ih
    let g : ℕ → X := fun i => if i = 0 then z else f (i-1)
    refine ⟨l+1,by omega,g,rfl,hl,?_⟩
    intro i hi
    cases i with
    | zero => simpa [g,h₀]
    | succ i => exact hs i (by omega)

theorem blocks (l : ℕ → ℕ) (hl : ∀ n, 0 < l n) :
    ∃ T : ℕ → ℕ, StrictMono T ∧ T 0 = 0 ∧ (∀ n, T (n+1) = T n + l n) ∧
      ∀ m, ∃ n, T n ≤ m ∧ m < T (n+1) := by
  let T := Nat.rec (motive := fun _ => ℕ) 0 (fun n a => a+l n)
  have ht (n) : T (n+1) = T n + l n := rfl
  have hs : StrictMono T :=
    strictMono_nat_of_lt_succ fun n => by rw [ht]; exact Nat.lt_add_of_pos_right (hl n)
  refine ⟨T,hs,rfl,ht,?_⟩
  intro m
  have hb : ∃ n, m < T (n+1) := ⟨m,lt_of_le_of_lt (hs.id_le m) (hs (Nat.lt_succ_self m))⟩
  have hn := Nat.find_spec hb
  refine ⟨Nat.find hb,?_,hn⟩
  cases he : Nat.find hb with
  | zero => exact Nat.zero_le _
  | succ n => exact Nat.le_of_not_lt (Nat.find_min hb (m := n) (by omega))

theorem StrictPath.sequence (hp : ∀ n, M.StrictPath (p (n+1)) (p n)) :
    ∃ (q : ℕ → X) (T : ℕ → ℕ), StrictMono T ∧
      (∀ n, q (T n) = p n) ∧ ∀ m, M.Before (q (m+1)) (q m) := by
  choose l hl f h₀ he ht using fun n => StrictPath.enumerate (hp n)
  obtain ⟨T,hs,_,hr,hb⟩ := blocks l hl
  choose j hj hk using hb
  let q (m : ℕ) := f (j m) (m - T (j m))
  have hq (m n : ℕ) (hm : T n ≤ m) (hn : m < T (n+1)) :
      q m = f n (m-T n) := by
    have h₁ := hs.lt_iff_lt.mp (lt_of_le_of_lt hm (hk m))
    have h₂ := hs.lt_iff_lt.mp (lt_of_le_of_lt (hj m) hn)
    unfold q
    rw [show j m = n by omega]
  have hv (n : ℕ) : q (T n) = p n := by
    rw [hq _ n le_rfl (hs (Nat.lt_succ_self _)),Nat.sub_self,h₀]
  refine ⟨q,T,hs,hv,?_⟩
  intro m
  let n := j m
  have h₁ : T n ≤ m := hj m
  have h₂ : m < T (n+1) := hk m
  have h₃ := hr n
  have ha := ht n (m-T n) (by omega)
  rw [hq m n h₁ h₂]
  rcases (show m+1 ≤ T (n+1) from h₂).eq_or_lt with hh|hh
  · rw [hh,hv,← he]
    rwa [show m - T n + 1 = l n by omega] at ha
  rw [hq _ n (by omega) hh,show m+1-T n = m-T n+1 by omega]
  exact ha

theorem StrictPath.chain (hp : ∀ n, M.StrictPath (p (n+1)) (p n)) :
    ∃ (γ : ℝ → X) (τ : ℕ → ℝ), M.TimelikeChain γ ∧ Tendsto τ atTop atBot ∧
      ∀ n, γ (τ n) = p n := by
  obtain ⟨q,T,ht,he,hs⟩ := StrictPath.sequence hp
  choose σ hσ h₀ h₁ using fun m => (hs m).segment
  obtain ⟨γ,hγ,hp⟩ := glue (p := q) (σ := σ) fun m => ⟨hσ m,h₀ m,h₁ m⟩
  exact ⟨γ,fun n => -(T n : ℝ),hγ,
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp ht.tendsto_atTop),
    fun n => (hp _).trans (he n)⟩

end Vacuum.Global.Ambient
