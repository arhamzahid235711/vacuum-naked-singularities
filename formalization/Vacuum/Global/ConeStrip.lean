module

public import Vacuum.Global.ConeHeight

/-!
# Exponentially cropped compact timelike strips
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Cone

variable {X I B : Type*} [TopologicalSpace X] [TopologicalSpace B]

/-- Geometry of a finite closed strip. The thin end of a crop is
always strictly inside its outer faces in the attached topology. -/
structure Strip (a : X → B) (p : B) (E : Type*) [NormedAddCommGroup E] where
  K : Set B
  t : B → ℝ
  x : B → E
  cap : ℝ
  width : ℝ
  compact : IsCompact K
  here : p ∈ K
  before : t p < cap
  marked : t p = ‖x p‖
  width_pos : 0 < width
  tc : ContinuousOn t K
  xc : ContinuousOn x K
  strict : ∀ u, a u ∈ K → ‖x (a u)‖ < t (a u)
  nonneg : ∀ q ∈ K, ‖x q‖ ≤ t q
  safe : ∀ q ∈ K, t q < cap → t q - ‖x q‖ < width → K ∈ 𝓝 q

namespace Strip
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a : X → B} {p : B} {M : Ambient X I} {C : ℝ} (S : Strip a p E)

/-- Only an upper radial speed estimate is needed. -/
def RadialBound (M : Ambient X I) (C : ℝ) :=
  ∀ γ u, M.CausalAt γ u → a (γ u) ∈ S.K → ∃ d v,
    HasDerivAt (S.t ∘ a ∘ γ) d u ∧ HasDerivAt (S.x ∘ a ∘ γ) v u ∧
      0 < d ∧ speed (S.x (a (γ u))) v ≤ (1+C*(S.t (a (γ u))-‖S.x (a (γ u))‖))*d

def box (hC : 0 ≤ C) (h : S.RadialBound M C) : M.CollarBox a p where
  K := S.K
  time := S.t
  height q := height C (S.t q) (S.x q)
  cap := S.cap
  width := S.width
  compact := S.compact
  here := S.here
  before := S.before
  zero := by simp [height,S.marked]
  width_pos := S.width_pos
  tc := S.tc
  hc := (S.tc.sub S.xc.norm).mul (Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := C+1)).mul S.tc))
  safe := by
    intro q hq ht hh
    apply S.safe q hq ht
    have hp : 0 ≤ S.t q := (norm_nonneg _).trans (S.nonneg _ hq)
    have he := Real.one_le_exp_iff.mpr (show 0 ≤ (C+1)*S.t q by positivity)
    exact (le_mul_of_one_le_right (sub_nonneg.mpr (S.nonneg q hq)) he).trans_lt hh
  positive u hu := mul_pos (sub_pos.mpr (S.strict u hu)) (Real.exp_pos _)
  grows := by
    intro γ s r hsr hc hk
    let T := S.t ∘ a ∘ γ
    let Y := S.x ∘ a ∘ γ
    have hd (u : ℝ) (hu : u ∈ Icc s r) : ∃ d v, HasDerivAt T d u ∧ HasDerivAt Y v u ∧
        0 < d ∧ speed (Y u) v ≤ (1+C*(T u-‖Y u‖))*d := h γ u (hc u hu) (hk u hu)
    have hf : ContinuousOn T (Icc s r) ∧ ContinuousOn Y (Icc s r) := by
      constructor <;> intro u hu <;> obtain ⟨d,v,ht,hx,_⟩ := hd u hu
      · exact ht.continuousAt.continuousWithinAt
      exact hx.continuousAt.continuousWithinAt
    constructor
    · refine grows (f := T) hsr hf.1 ?_
      intro u hu
      obtain ⟨d,_,ht,_,hd',_⟩ := hd u (Ico_subset_Icc_self hu)
      exact ⟨d,hd',ht.hasDerivWithinAt⟩
    refine grows (f := fun u => height C (T u) (Y u)) hsr
      ((hf.1.sub hf.2.norm).mul (Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := C+1)).mul hf.1))) ?_
    intro u hu
    have hi := Ico_subset_Icc_self hu
    obtain ⟨d,v,ht,hx,hpos,hv⟩ := hd u hi
    exact height_deriv hx ht hpos (S.strict _ (hk u hi)) hv

end Strip
end Vacuum.Global.Cone
