module

public import Vacuum.Fixed.InverseEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded scalar transport in the reverse direction

Control of the measured inverse height alone suffices. The
induction applies each lower-order pullback to the transformed
Laplacian, which has a convergent classical expansion in the
original coordinate.
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal.Change.Reverse

variable {n m k : ℕ} {a : Axis k} {r : Relabel} {d e c : ℝ → ℝ} {p w : Fields k}
variable (h : Reverse m a r d e c p w)
include h

theorem reverse_bound (hm : 7 ≤ m) (hk : m ≤ k) (hn : n ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → ℝ} {A : ℝ}, Test f → Estimate (n+2) f A →
      Estimate n (reverseLap a w d e c f) (C*A) := by
  obtain ⟨P,hp⟩ := h.factors.slope.inv
  obtain ⟨B,hb⟩ := h.direct.remainder_mem (by omega) hk
  obtain ⟨E,he⟩ := h.factors.reciprocal_mem (by omega)
  have hp' := hp.nonneg
  have hb' := hb.nonneg
  have he' := he.nonneg
  let M := productBound n 1
  have hs : 0 ≤ M := productBound_nonneg n zero_le_one
  refine ⟨M*((1+M*(M*(4*P)*B))*E),by positivity,?_⟩
  intro f A hf ha
  have h₁ := scalar_product (hf.D_bound ha) (hf.derivative.mem _) hp hm hn
  have h₂ := scalar_product h₁ ((h.slope_mem (by omega) hf).lower (by omega)) hb hm hn
  have h₃ := ((smooth_laplace hf.smooth).2.lower ha).sub h₂
  have h₄ := (hf.lap.mem m).sub ((h.slope_mem (by omega) hf).mul
    (h.direct.remainder_mem (by omega) hk) (by omega))
  exact (scalar_product h₃ (h₄.lower (by omega)) he hm hn).mono (by unfold M; apply le_of_eq; ring)

theorem step (hm : 7 ≤ m) (hk : m ≤ k) (hn : n ≤ m)
    (hp : ∃ C, 0 ≤ C ∧ Controls n r.F C) :
    ∃ C, 0 ≤ C ∧ Controls (n+2) r.F C := by
  obtain ⟨C,hc,hpull⟩ := hp
  obtain ⟨B,hb,hlap⟩ := h.reverse_bound hm hk hn
  refine ⟨C+C*B,by positivity,?_⟩
  intro f A hf ha
  have hu := hpull hf (ha.lower_order (by omega))
  have hv := hpull.extend h.height hc ((h.reverse_mem (by omega) hk hf).lower (by omega))
    (hlap hf ha)
  apply (h.inverse_laplace (by omega) hk hf).lift hu.invariant
  exact (hu.sub hv).mono (by apply le_of_eq; ring)

theorem acts (hm : 7 ≤ m) (hk : m ≤ k) (hn : n ≤ m+2) : Acts n r.F := by
  refine ⟨h.height,?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨6,by norm_num,h.zero⟩
    | succ n =>
      cases n with
      | zero => exact ⟨6,by norm_num,h.one (by omega) hk⟩
      | succ n => exact h.step hm hk (by omega) (ih n (by omega) (by omega))

end Vacuum.Fixed.Zonal.Change.Reverse
