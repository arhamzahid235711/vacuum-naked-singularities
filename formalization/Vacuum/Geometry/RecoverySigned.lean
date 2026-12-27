module

public import Vacuum.Geometry.CorrectionRecovered
public import Vacuum.Geometry.HierarchyCoercive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Uniform signed-shell divergence and coercive bulk bound from (7)–(9)
and the two extra shear derivatives. No derivative norm of P is a
hypothesis. The two sides may have distinct regular extensions and
amplitudes.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set MeasureTheory Shell

variable {K : Set Vec} {D : ℝ}

theorem recovered_signed (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) (hD : 0 ≤ D) :
    ∃ δ H A : ℝ, 0 < δ ∧ 1 ≤ H ∧ 0 ≤ A ∧
      ∀ {M N : Lorentz} {E F : Tetrad} {a b c d : Vec} {ε η : ℝ},
      M.IsVacuum → N.IsVacuum → SmoothBox M E n a b → SmoothBox N F n c d →
      Joint M N E F a b c d →
      RecoveryNorms n M E (M.volumeOn (Icc a b)) K D ε →
      RecoveryNorms n N F (N.volumeOn (Icc c d)) K D η → ε ≤ δ → η ≤ δ → ∀ C : Cutoff,
      N.faceFlux (hierarchy n C N F) c d 0 (d 0) -
        M.faceFlux (hierarchy n C M E) a b 0 (a 0) +
        M.sideFlux (hierarchy n C M E) a b + N.sideFlux (hierarchy n C N F) c d +
        C.μ/(256*H) * (rawBulk n M E (M.volumeOn (Icc a b)) +
          rawBulk n N F (N.volumeOn (Icc c d))) ≤
      A * (ε^4 + η^4) := by
  obtain ⟨H,A,hH,hA,ha⟩ := coercive_signed n hc hk hD
  obtain ⟨B,hB,hb⟩ := recovered_shell n hc hk hD
  have hp : 0 < B := by linarith
  refine ⟨1/32768/B,H,A*B^4,by positivity,hH,by positivity,?_⟩
  intro M N E F a b c d ε η hm hn hl hr h hu hv he hf C
  have hh := ha hm hn hl hr h
    (hb hu ((le_div_iff₀' hp).mp he)) (hb hv ((le_div_iff₀' hp).mp hf)) C
  exact hh.trans_eq (by ring)

end Vacuum.Geometry.Spin.Spherical.Calc
