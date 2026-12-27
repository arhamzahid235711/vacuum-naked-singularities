module

public import Vacuum.Geometry.DensityMeasure
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
Integrate a geometric divergence in optical coordinates. A signed
box can use two one-sided extensions of the geometry or current. Only
the normal component of the densitized trace is needed for cancellation.
The derivative at the characteristic boundary u=0 is never used.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Lorentz

open Set Filter MeasureTheory
open scoped Topology

variable (M : Lorentz) (X : Vec → Vec) (a b : Vec)

def faceFlux (i : Fin 4) (t : ℝ) : ℝ :=
  ∫ y : Fin 3 → ℝ in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    M.densitize X (i.insertNth (α := fun _ => ℝ) t y) i

def fluxChange (i : Fin 4) := M.faceFlux X a b i (b i) - M.faceFlux X a b i (a i)

def netFlux := ∑ i, M.fluxChange X a b i

def sideFlux := M.fluxChange X a b 1 + M.fluxChange X a b 2 + M.fluxChange X a b 3

theorem netFlux_split : M.netFlux X a b = M.fluxChange X a b 0 + M.sideFlux X a b := by
  simp only [netFlux,Fin.sum_univ_four,sideFlux,add_assoc]

variable {M X a b}

structure RegularCurrent (M : Lorentz) (X : Vec → Vec) (a b : Vec) : Prop where
  ordered : a ≤ b
  domain : Icc a b ⊆ M.domain
  side : b 0 ≤ 0 ∨ 0 ≤ a 0
  cont : ContinuousOn X (Icc a b)
  diff : ∀ x ∈ Icc a b, x 0 ≠ 0 → DifferentiableAt ℝ X x
  integrable : Integrable (M.divergence X) (M.volumeOn (Icc a b))

theorem RegularCurrent.gauss (h : M.RegularCurrent X a b) :
    ∫ x, M.divergence X x ∂M.volumeOn (Icc a b) = M.netFlux X a b := by
  have hg : ∀ᵐ x ∂volume.restrict (Icc a b), x 0 ≠ 0 := by
    apply ae_restrict_of_ae
    rw [volume_pi]
    exact Measure.ae_eval_ne _ _ _
  let d := fun x => ∑ i : Fin 4, fderiv ℝ (M.densitize X) x (Pi.single i 1) i
  have he : (fun x => M.volumeDensity x * M.divergence X x) =ᵐ[volume.restrict (Icc a b)] d := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,hg] with x hx hn
    have hh := h.diff x hx hn
    rw [← M.volume_divergence (h.domain hx) hh]
    simp only [coordinateDiv,D_component _ _ (M.densitize_diff (h.domain hx) hh)]
    rfl
  have hi := ((M.physical_integrable measurableSet_Icc h.domain).mp h.integrable).congr he
  rw [M.physical_integral measurableSet_Icc h.domain,integral_congr_ae he]
  apply integral_divergence_of_hasFDerivAt_off_countable (n:=3) a b h.ordered
    (M.densitize X) (fderiv ℝ (M.densitize X)) ∅ countable_empty
    ((M.volumeContinuous h.domain).smul h.cont) _ hi
  intro x hx
  have hxb (i : Fin 4) := mem_pi.mp hx.1 i (mem_univ i)
  have hxm : x ∈ Icc a b := ⟨fun i => (hxb i).1.le,fun i => (hxb i).2.le⟩
  refine (M.densitize_diff (h.domain hxm) (h.diff x hxm ?_)).hasFDerivAt
  rcases h.side with hn|hp
  · exact ((hxb 0).2.trans_le hn).ne
  · exact (hp.trans_lt (hxb 0).1).ne'

variable {N : Lorentz} {Y : Vec → Vec} {c d : Vec}

/-- Matching over a single characteristic face. -/
structure FrontMatch (M N : Lorentz) (X Y : Vec → Vec) (a b c d : Vec) : Prop where
  left : b 0 = 0
  right : c 0 = 0
  lower : a ∘ (0 : Fin 4).succAbove = c ∘ (0 : Fin 4).succAbove
  upper : b ∘ (0 : Fin 4).succAbove = d ∘ (0 : Fin 4).succAbove
  normal : ∀ y : Fin 3 → ℝ, y ∈ Icc (a ∘ (0 : Fin 4).succAbove) (b ∘ (0 : Fin 4).succAbove) →
    let x := (0 : Fin 4).insertNth (α := fun _ => ℝ) 0 y
    M.volumeDensity x * X x 0 = N.volumeDensity x * Y x 0

theorem FrontMatch.cancel (h : FrontMatch M N X Y a b c d) :
    M.faceFlux X a b 0 (b 0) = N.faceFlux Y c d 0 (c 0) := by
  unfold faceFlux
  rw [h.left,h.right,← h.lower,← h.upper]
  apply setIntegral_congr_fun measurableSet_Icc
  exact h.normal

theorem FrontMatch.outer (h : FrontMatch M N X Y a b c d) :
    M.netFlux X a b + N.netFlux Y c d =
      N.faceFlux Y c d 0 (d 0) - M.faceFlux X a b 0 (a 0) +
        M.sideFlux X a b + N.sideFlux Y c d := by
  rw [netFlux_split,netFlux_split,fluxChange,fluxChange,h.cancel]
  abel

theorem FrontMatch.gauss (h : FrontMatch M N X Y a b c d)
    (h₁ : M.RegularCurrent X a b) (h₂ : N.RegularCurrent Y c d) :
    (∫ x, M.divergence X x ∂M.volumeOn (Icc a b)) +
      (∫ x, N.divergence Y x ∂N.volumeOn (Icc c d)) =
        N.faceFlux Y c d 0 (d 0) - M.faceFlux X a b 0 (a 0) +
          M.sideFlux X a b + N.sideFlux Y c d := by
  rw [h₁.gauss,h₂.gauss,h.outer]

end Vacuum.Geometry.Lorentz
