module

public import Vacuum.Geometry.AngularWedge
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Signed spherical wedge inequality with only the true boundary faces.
Each of the two charts may use independently extended fields on
the two signs of the optical front. The cancellation requires only
the metric one-jet and frame values there, as for a single chart.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc MeasureTheory Set Shell

def outerFlux (r q : Wedge) (M N : Lorentz) (X Y : Vec → Vec) (a b c d : Vec) :=
  q.face N (localize Y) c d 0 (d 0) - r.face M (localize X) a b 0 (a 0) +
    r.change M (localize X) a b 1 + q.change N (localize Y) c d 1

variable {M N : Lorentz} {X Y : Vec → Vec} {a b c d : Vec} {K : Set Vec} {D : ℝ}

theorem local_match (h : Lorentz.FrontMatch M N X Y a b c d) :
    Lorentz.FrontMatch M N (localize X) (localize Y) a b c d := by
  refine ⟨h.left,h.right,h.lower,h.upper,?_⟩
  intro y hy
  let x := (0 : Fin 4).insertNth (α:=fun _ => ℝ) 0 y
  have he : M.volumeDensity x * X x 0 = N.volumeDensity x * Y x 0 := h.normal y hy
  change M.volumeDensity x * localize X x 0 = N.volumeDensity x * localize Y x 0
  simp only [localize,Pi.smul_apply,smul_eq_mul]
  linear_combination partition x * he

theorem outer_cancel (r q : Wedge) (h : Lorentz.FrontMatch M N X Y a b c d) :
    timeNet r M X a b + timeNet q N Y c d = outerFlux r q M N X Y a b c d := by
  have he := (local_match h).cancel
  rw [h.left,h.right] at he
  simp only [timeNet,outerFlux,Wedge.change,h.left,h.right,Wedge.front,he]
  abel

theorem angular_signed (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) (hD : 0 ≤ D) :
    ∃ δ H A : ℝ, 0 < δ ∧ 1 ≤ H ∧ 0 ≤ A ∧
      ∀ {M N P Q : Lorentz} {E F G L : Tetrad} {a b c d : Vec} {r q : Wedge}
        {ε η ρ σ : ℝ},
      AngularPiece n M N E F r a b → AngularPiece n P Q G L q c d →
      Joint M P E G a b c d → Joint N Q F L a b c d →
      RecoveryNorms n M E (M.volumeOn (r.strip a b)) K D ε →
      RecoveryNorms n N F (N.volumeOn (r.strip a b)) K D η →
      RecoveryNorms n P G (P.volumeOn (q.strip c d)) K D ρ →
      RecoveryNorms n Q L (Q.volumeOn (q.strip c d)) K D σ →
      ε ≤ δ → η ≤ δ → ρ ≤ δ → σ ≤ δ → ∀ C : Cutoff,
      outerFlux r q M P (hierarchy n C M E) (hierarchy n C P G) a b c d +
      outerFlux r q N Q (hierarchy n C N F) (hierarchy n C Q L) a b c d +
      C.μ/(256*H) * (unitBulk n M E (r.strip a b) + unitBulk n N F (r.strip a b) +
        unitBulk n P G (q.strip c d) + unitBulk n Q L (q.strip c d)) ≤
      A * (ε^4 + η^4 + ρ^4 + σ^4) := by
  obtain ⟨δ,H,A,hδ,hH,hA,ha⟩ := angular_estimate n hc hk hD
  refine ⟨δ,H,A,hδ,hH,hA,?_⟩
  intro M N P Q E F G L a b c d r q ε η ρ σ hl hr hj hk hm hn hp hq he hf hg hh C
  rw [← outer_cancel r q (hj.wedge_normal hl.vacuum hr.vacuum hl.range hr.range
      hl.front hr.front C),
    ← outer_cancel r q (hk.wedge_normal hl.other hr.other hl.range hr.range hl.back hr.back C)]
  linear_combination ha hl (.inl hj.left.le) hm hn he hf C +
    ha hr (.inr hj.right.ge) hp hq hg hh C

end Vacuum.Geometry.Spin.Spherical.Round
