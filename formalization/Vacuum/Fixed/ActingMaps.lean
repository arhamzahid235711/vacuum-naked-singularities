module

public import Vacuum.Fixed.Composition
import Mathlib.Tactic.Linarith

/-!
# The order-k array operator of a change of height

Each direction is defined by taking moments of the actual
composition. Their composition is the identity for mutually
inverse heights, by uniqueness of the scalar representative.
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal.Change

variable {k : ℕ} {F G : ℝ → ℝ} {r : Relabel}

namespace Acts

theorem linear (h : Acts k F) (hk : 3 ≤ k) :
    LinearRecord k (fun v => series k 0 v ∘ F) := by
  refine ⟨fun v => (series_cont hk v).comp h.cont h.maps,?_,?_,?_⟩
  · intro u v _ ht
    exact series_add hk u v (h.maps ht)
  · intro a v _ _
    exact series_smul _ _ _ _ _
  intro v
  obtain ⟨_,_,hu⟩ := h.estimate hk
  have hv : Estimate k (series k 0 v) ‖v‖ :=
    ⟨series_cont hk _,series_invariant _ _,v,series_represents hk _,le_rfl⟩
  obtain ⟨x,hx,_⟩ := (hu hv).coeff
  exact ⟨x,hx⟩

def op (h : Acts k F) (hk : 3 ≤ k) : Coeff →ₗ[ℝ] Coeff := (h.linear hk).operator

theorem coordinates (h : Acts k F) (hk : 3 ≤ k) (v : Coeff) :
    Represents k (h.op hk v) (series k 0 v ∘ F) := (h.linear hk).apply v

theorem invert (h : Acts k F) (j : Acts k G) (hk : 3 ≤ k) (he : LeftInvOn F G heights) :
    (j.op hk).comp (h.op hk) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  change j.op hk (h.op hk v) = v
  apply Represents.unique _ (series_represents hk v)
  apply (j.coordinates hk _).congr
  intro t ht
  have hu := (h.coordinates hk v).recover hk ((series_cont hk _).comp h.cont h.maps)
    (h.toHeight.even (series_invariant _ _))
  rw [Function.comp_apply,← hu (j.maps ht),Function.comp_apply,he ht]

theorem transport (h : Acts k F) (j : Acts k r.F) (hk : 3 ≤ k)
    (he : LeftInvOn F r.F heights) (hu : LeftInvOn r.F F heights) :
    ∃ e : Coeff ≃ₗ[ℝ] Coeff, Transport k r e ∧
      ∀ v, Represents k (e v) (series k 0 v ∘ F) := by
  let e : Coeff ≃ₗ[ℝ] Coeff := LinearEquiv.ofLinearMap (h.op hk) (j.op hk) (j.invert h hk hu) (h.invert j hk he)
  exact ⟨e,j.coordinates hk,h.coordinates hk⟩

end Acts

theorem right_inverse {a : Axis k} (hr : r.Regular) (ho : r.Equivariant) (he : r.F 1 = 1)
    (hl : LeftInvOn a.F r.F heights) : LeftInvOn r.F a.F heights := by
  have hs := hr.bijective (by rw [ho 1 (by norm_num),he,mul_one]) he
  intro t ht
  obtain ⟨x,hx,rfl⟩ := hs.surjOn ht
  rw [hl hx]

end Vacuum.Fixed.Zonal.Change
