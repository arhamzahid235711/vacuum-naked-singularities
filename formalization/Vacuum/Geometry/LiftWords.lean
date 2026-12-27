module

public import Vacuum.Geometry.LiftOperator

/-!
Iterate the exact intertwining over arbitrary finite words. The
curvature input is C^(length+1), the zero-order generators C^length,
and the model frame C². No high connection derivative is needed in
this identity.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Lie

open Filter
open scoped Topology

def lifted : List Generator → (Vec → Pack) → Vec → Pack
  | [], Y => Y
  | G :: I, Y => G.lift (lifted I Y)

def transported : List Generator → (Vec → Rows) → Vec → Rows
  | [], R => R
  | G :: I, R => G.rows (transported I R)

structure Smooth (G : Generator) (n : ℕ) (x : Vec) : Prop where
  vector : ContDiffAt ℝ n G.Z x
  matrix : ContDiffAt ℝ n G.A x

structure Ready (I : List Generator) (E : Tetrad) (x : Vec) : Prop where
  adapted : ∀ G ∈ I, Adapted G E x
  smooth : ∀ G ∈ I, Smooth G I.length x

variable {M : Lorentz} {E : Tetrad} {x : Vec} {G : Generator} {I : List Generator}
  {Y : Vec → Pack} {R S : Vec → Rows} {n k : ℕ}

theorem Smooth.weaken (h : Smooth G n x) (hl : k ≤ n) : Smooth G k x :=
  ⟨h.vector.of_le (Nat.cast_le.mpr hl),h.matrix.of_le (Nat.cast_le.mpr hl)⟩

theorem Smooth.near (h : Smooth G n x) : ∀ᶠ y in 𝓝 x, Smooth G n y := by
  filter_upwards [h.vector.eventually (by simp),h.matrix.eventually (by simp)] with y a b
  exact ⟨a,b⟩

theorem Adapted.near (g : Adapted G E x) (h : Smooth G 1 x) :
    ∀ᶠ y in 𝓝 x, Adapted G E y := by
  filter_upwards [g.vector.eventually (by simp),h.near,eventually_eventually_nhds.mpr g.skew,
    eventually_eventually_nhds.mpr g.bracket] with y a b c d
  exact ⟨a,fun i => differentiableAt_pi.mp
    (differentiableAt_pi.mp (b.matrix.differentiableAt (by simp)) i),c,d⟩

theorem Ready.near (h : Ready I E x) : ∀ᶠ y in 𝓝 x, Ready I E y := by
  classical
  have hs : ∀ᶠ y in 𝓝 x, ∀ g ∈ I.toFinset, Adapted g E y ∧ Smooth g I.length y := by
    apply (eventually_all_finset _).mpr
    intro g hg
    have hm := List.mem_toFinset.mp hg
    have hl : 1 ≤ I.length := List.length_pos_of_mem hm
    exact ((h.adapted g hm).near ((h.smooth g hm).weaken hl)).and (h.smooth g hm).near
  filter_upwards [hs] with y hy
  exact ⟨fun g hg => (hy g (List.mem_toFinset.mpr hg)).1,
    fun g hg => (hy g (List.mem_toFinset.mpr hg)).2⟩

theorem Ready.tail (h : Ready (G :: I) E x) : Ready I E x :=
  ⟨fun g hg => h.adapted g (List.mem_cons_of_mem _ hg),
   fun g hg => (h.smooth g (List.mem_cons_of_mem _ hg)).weaken (by simp)⟩

theorem frame_near (h : FrameTwo M E x) : ∀ᶠ y in 𝓝 x, FrameTwo M E y := by
  have he (i : Slot) := (h.regular i).eventually (by simp)
  filter_upwards [h.frame_near,eventually_all.mpr he] with y a b
  exact ⟨a,b⟩

theorem Smooth.lift_reg (h : Smooth G n x) (hy : ContDiffAt ℝ (↑(n+1 : ℕ)) Y x) :
    ContDiffAt ℝ n (G.lift Y) x := by
  rw [Nat.cast_add,Nat.cast_one] at hy
  exact ((hy.fderiv_right le_rfl).clm_apply h.vector).add
    (action_regular h.matrix (hy.of_le le_self_add))

theorem lifted_reg (I : List Generator) (n : ℕ)
    (hs : ∀ g ∈ I, Smooth g (n + I.length - 1) x)
    (hy : ContDiffAt ℝ (↑(n+I.length : ℕ)) Y x) :
    ContDiffAt ℝ n (lifted I Y) x := by
  induction I generalizing n with
  | nil => simpa [lifted] using hy
  | cons g J ih =>
    have hg := (hs g (List.mem_cons_self ..)).weaken (k:=n) (by simp)
    apply hg.lift_reg
    apply ih
    · intro z hz
      exact (hs z (List.mem_cons_of_mem _ hz)).weaken (by simp)
    · rw [List.length_cons,show n+(J.length+1) = n+1+J.length by omega] at hy
      exact hy

theorem rows_congr (G : Generator) (he : R =ᶠ[𝓝 x] S) : G.rows R x = G.rows S x := by
  simp only [Generator.rows,he.self_of_nhds,D_congr he]

theorem transported_congr (I : List Generator) (he : R =ᶠ[𝓝 x] S) :
    transported I R x = transported I S x := by
  induction I generalizing x with
  | nil => exact he.self_of_nhds
  | cons g J ih =>
    apply rows_congr
    exact (eventually_eventually_nhds.mpr he).mono (fun _ h => ih h)

theorem Ready.intertwine (r : Ready I E x) (h : FrameTwo M E x)
    (hy : ContDiffAt ℝ (↑(I.length + 1 : ℕ)) Y x) :
    operator M E (lifted I Y) x = transported I (operator M E Y) x := by
  induction I generalizing x with
  | nil => rfl
  | cons g J ih =>
    have ht := r.tail
    have hs (z : Generator) (hz : z ∈ J) : Smooth z (2 + J.length - 1) x :=
      (r.smooth z (List.mem_cons_of_mem _ hz)).weaken (by simp; omega)
    have hy' : ContDiffAt ℝ (↑(2 + J.length : ℕ)) Y x := by
      rw [List.length_cons,show J.length + 1 + 1 = 2 + J.length by omega] at hy
      exact hy
    have hl := lifted_reg J 2 hs hy'
    rw [Nat.cast_ofNat] at hl
    rw [lifted,transported,(r.adapted g (List.mem_cons_self ..)).intertwine h hl]
    apply rows_congr
    filter_upwards [ht.near,frame_near h,hy.eventually (by simp)] with y h₁ h₂ h₃
    exact ih h₁ h₂ (h₃.of_le (Nat.cast_le.mpr (by simp)))

end Vacuum.Geometry.Spin.Lie
