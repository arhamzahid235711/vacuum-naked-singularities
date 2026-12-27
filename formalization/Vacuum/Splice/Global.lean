module

public import Vacuum.Splice.Parametric
public import Vacuum.Band.Constraint

/-!
# Global compactified estimates from the crossing and two regular ends
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow.Optical

open Geometry Geometry.Lorentz


variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {e : (ℝ × Y) ≃L[ℝ] Vec} {δ a b u₀ t r σ : ℝ} {Γ : ℝ → Y → Symbol Vec}
variable {ι : Type*} {l : Filter ι} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {S : Set Y} {R : Set (Phase Y)} {Z : ℝ → X → Phase Y}
  {A : ι → ℝ → X → Phase Y} {p : X → Phase Y} {P : ι → X → Phase Y}
  {G : ι → ℝ → Y → Symbol Vec} {n : ℕ}
  {L : Set X} {T : Set (ℝ × X)} {b₀ : X → Fin 2 → X}
  {g : Vec → Bilinear} {M : ι → Lorentz} {D₀ : Set Vec}

open Splice
open Band (cylinder Patch TwoJets Profile)
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

variable {α β : ℝ} {U : ℝ × X → Vec} {f : ℝ × X → Profile}
    {F : ι → ℝ × X → Profile}

def front (r : ℝ) (Z : ℝ → X → Phase Y) (x : X) :=
  Vacuum.Optical.compact (clock Z (r,x))

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem front_eq (hw : α < β) (r : ℝ) (Z : ℝ → X → Phase Y) :
    place α β ∘ shift α β r Z = front r Z := by
  funext x
  exact congrArg Vacuum.Optical.compact (linear_rescale hw _)

theorem smooth_two (h : Band.SmoothSection K f) {z : ℝ × X} (hz : z ∈ cylinder K) :
    ContDiffAt ℝ 2 f z := by
  rw [show (2 : WithTop ℕ∞) = ↑(1:ℕ)+1 by norm_num,contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fderiv ℝ f,?_,h.second z hz⟩
  exact ⟨{w | ContDiffAt ℝ 1 f w},(h.first z hz).eventually (by simp),
    fun w hw => ((show ContDiffAt ℝ 1 f w from hw).differentiableAt (by simp)).hasFDerivAt⟩

theorem compactified [FiniteDimensional ℝ X] [NeBot l] {C D : ℝ}
    (q : TwoJets l K C D σ (fun i => shift α β r (A i)) (shift α β r Z)
      (fun i => physical (M i).g e u₀ δ α β b₀ (A i)) (physical g e u₀ δ α β b₀ Z))
    (hk : IsCompact K) (ha : 0 < α) (hw : α < β)
    (hg : Represents K α β g b₀ (param e u₀ δ α β Z) f)
    (hG : ∀ᶠ i in l, Represents K α β (M i).g b₀ (param e u₀ δ α β (A i)) (F i))
    (ht : Data l (ends K α β) 2 F f)
    (hn : Band.Normalized K f)
    (hN : ∀ i, Band.SmoothSection K (F i)) :
    ∃ B D, Band.Profiles l K B D σ (fun i => front r (A i)) (front r Z) F f := by
  have he : IsCompact (ends K α β) := (isCompact_Icc.union isCompact_Icc).prod hk
  have hm : ends K α β ⊆ cylinder K := by
    intro z hz
    refine ⟨?_,hz.2⟩
    rcases hz.1 with hx|hx
    · exact ⟨hx.1,hx.2.trans (Vacuum.Optical.compact_mem ha).2.le⟩
    · exact ⟨(Vacuum.Optical.compact_mem (ha.trans hw)).1.le.trans hx.1,hx.2⟩
  obtain ⟨B,hB⟩ := (place_window hk ha hw).stitch q (hg.agrees hk ha hw)
    (hG.mono fun _ hi => hi.agrees hk ha hw) he (cylinder_cover α β)
    (Eventually.of_forall fun i _ hz => smooth_two (hN i) (hm hz)) ht
  simp only [front_eq hw] at hB
  exact ⟨B,_,hB,hn,hN⟩

end Vacuum.Flow.Optical
