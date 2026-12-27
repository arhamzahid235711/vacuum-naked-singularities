module

public import Vacuum.Cap.Vector
public import Vacuum.Geometry.ChartIsometry

/-! The transition equations survive passage to a common subsequence.
Closed subpatches of the target control margin to its coordinate edge.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Set Filter Topology

namespace VectorLimit

variable {F : ℕ → Vec → Vec} {G : Vec → Vec} {U : Set Vec} {k : ℕ}
     {x : Vec}

theorem target (h : VectorLimit F G U k) (hx : x ∈ U) {V : Set Vec}
    (hV : IsClosed V) (hi : ∀ᶠ n in atTop, F n x ∈ V) : G x ∈ V :=
  hV.mem_of_tendsto (h.moving hx (tendsto_const_nhds (x := x))) hi

/-- Pointwise cocycle on the retained triple overlap. -/
theorem cocycle (h : VectorLimit F G U k) (hx : x ∈ U)
    {H R : ℕ → Vec → Vec} {I S : Vec → Vec} {V W : Set Vec} {m l : ℕ}
    (hH : VectorLimit H I V m) (hR : VectorLimit R S W l)
    (hv : G x ∈ V) (hw : x ∈ W)
    (he : ∀ᶠ n in atTop, H n (F n x) = R n x) : I (G x) = S x :=
  tendsto_nhds_unique ((hH.moving hv (h.moving hx tendsto_const_nhds)).congr' he)
    (hR.moving hw tendsto_const_nhds)

/-- Two-sided transition inverses follow by applying this to both orders. -/
theorem inverse (h : VectorLimit F G U k) (hx : x ∈ U)
    {H : ℕ → Vec → Vec} {I : Vec → Vec} {V : Set Vec} {m : ℕ}
    (hH : VectorLimit H I V m) (hv : G x ∈ V)
    (he : ∀ᶠ n in atTop, H n (F n x) = x) : I (G x) = x :=
  tendsto_nhds_unique ((hH.moving hv (h.moving hx tendsto_const_nhds)).congr' he)
    tendsto_const_nhds

/-- The true isometry of the approximating open sets descends to an
isometry germ of the two classical vacuum charts. -/
theorem isometry (h : VectorLimit F G U k) (hk : 2 ≤ k) (hx : x ∈ U)
    {M N : ℕ → Lorentz} {L P : Lorentz} {m l : ℕ}
    (hM : Classical M L m) (hN : Classical N P l)
    (hu : x ∈ L.domain) (hv : G x ∈ P.domain)
    (he : ∀ᶠ n in atTop, ∀ y ∈ U, Lorentz.IsometryAt (M n) (N n) (F n) y) :
    Lorentz.IsometryAt L P G x := by
  refine ⟨hu,hv,(h.regular hx).of_le (by exact_mod_cast hk),?_⟩
  filter_upwards [h.openSet.eventually_mem hx,L.isOpen.eventually_mem hu,
    (h.regular hx).continuousAt.eventually (P.isOpen.eventually_mem hv)] with y hy hl hp
  intro a b
  have hg := hN.values hp (h.moving hy tendsto_const_nhds)
  have hd := h.direction (by omega) hy
  have hh := eval_limit (eval_limit hg (hd a)) (hd b)
  have hc := hM.values hl (tendsto_const_nhds (x := y))
  have hr := eval_limit (eval_limit hc (tendsto_const_nhds (x := a))) (tendsto_const_nhds (x := b))
  refine tendsto_nhds_unique (hh.congr' ?_) hr
  filter_upwards [he] with n hn using (hn y hy).pairing a b

end VectorLimit

end Vacuum.Cap
