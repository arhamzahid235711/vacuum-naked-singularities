module

public import Vacuum.Geometry.TangentSum
public import Vacuum.Geometry.RecoverySigned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Trace estimate (G9) by the physical current on the negative region.
The raw conormal bulk keeps its sign. The remaining faces have
their true oriented physical fluxes; no angular boundary is dropped.
Only (7)–(9) and the extra shear derivatives are used as size inputs.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Shell MeasureTheory

variable {K : Set Vec} {D : ℝ}

theorem trace_recovered (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) (hD : 0 ≤ D) :
    ∃ δ H A T : ℝ, 0 < δ ∧ 1 ≤ H ∧ 0 ≤ A ∧ 0 ≤ T ∧
      ∀ {M : Lorentz} {E : Tetrad} {a b : Vec} {ε : ℝ},
      SmoothBox M E n a b → (∀ i, a i < b i) → b 0 = 0 →
      RecoveryNorms n M E (M.volumeOn (Icc a b)) K D ε → ε ≤ δ →
      (∀ y ∈ faceBox a b, FrontAt M E (plane y)) → ∀ C : Cutoff,
      traceSobolev n M E a b ≤ T *
        (A * ε^4 + M.faceFlux (hierarchy n C M E) a b 0 (a 0) -
          M.sideFlux (hierarchy n C M E) a b -
          C.μ/(256*H) * rawBulk n M E (M.volumeOn (Icc a b))) := by
  obtain ⟨T,hT,ht⟩ := trace_coercive n hc hk
  obtain ⟨B,hB,hb⟩ := recovered_shell n hc hk hD
  obtain ⟨H,hH,hh⟩ := comparison_integral n hc hk
  obtain ⟨A,hA,ha⟩ := box_estimate n hc hk hD
  have hp : 0 < B := by linarith
  refine ⟨1/32768/B,H,A*B^4,T,by positivity,hH,by positivity,hT,?_⟩
  intro M E a b ε s hw hu h hs hf C
  have hx := hb h ((le_div_iff₀' hp).mp hs)
  have hz : (0:ℝ) ∈ Icc (a 0) (b 0) := hu ▸ right_mem_Icc.mpr (s.ordered 0)
  apply (ht s hw hz hx hf C).trans
  apply mul_le_mul_of_nonneg_left _ hT
  have he := ha s (.inl hu.le) hx C
  rw [Lorentz.netFlux_split,Lorentz.fluxChange,hu,mul_pow] at he
  unfold bulkIntegral at he
  linarith only [he,hh hx C]

end Vacuum.Geometry.Spin.Spherical.Calc
