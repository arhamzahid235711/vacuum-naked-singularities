module

public import Vacuum.Band.Jet
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The correct local branch of a time change

A clock changes the radial coordinate and preserves the direction.
For differentiation at the end cuts we construct its inverse on an
open neighbourhood, not by extension by constants. Values of the
clock far outside the physical interval play no role.
-/
@[expose] public section
noncomputable section
open Set Filter Topology

namespace Vacuum.Clock

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {h : ℝ × X → ℝ} {z : ℝ × X}

def change (h : ℝ × X → ℝ) (z : ℝ × X) := (h z,z.2)

def good (h : ℝ × X → ℝ) :=
  {z | ContDiffAt ℝ 2 h z ∧ 0 < fderiv ℝ h z (1,0)}

theorem good_open (h : ℝ × X → ℝ) : IsOpen (good h) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hd := (hz.1.continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y := ((1:ℝ),(0:X))))
  exact (hz.1.eventually (by simp)).and (hd (lt_mem_nhds hz.2))

/-- Only allow the component of the regular radial set reached from zero. -/
def branch (h : ℝ × X → ℝ) :=
  {z : ℝ × X | ∀ t ∈ Icc (0 : ℝ) 1, (t*z.1,z.2) ∈ good h}

theorem branch_open (h : ℝ × X → ℝ) : IsOpen (branch h) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  let f := fun p : ℝ × ℝ × X => (p.1*p.2.1,p.2.2)
  have hf : Continuous f := by unfold f; fun_prop
  have hs : Icc (0 : ℝ) 1 ×ˢ {z} ⊆ f ⁻¹' good h := by
    rintro ⟨t,w⟩ ⟨ht,hw⟩
    change w = z at hw
    subst w
    exact hz t ht
  obtain ⟨_,V,_,hV,hu,hv,hs'⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton ((good_open h).preimage hf) hs
  exact mem_of_superset (hV.mem_nhds (hv (mem_singleton z)))
    (fun w hw t ht => hs' (show (t,w) ∈ _ from ⟨hu ht,hw⟩))

theorem on_branch (hz : z ∈ branch h) {t : ℝ} (ht : t ∈ uIcc 0 z.1) :
    (t,z.2) ∈ good h := by
  rw [← segment_eq_uIcc] at ht
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := ht
  simp only [smul_eq_mul,mul_zero,zero_add]
  exact hz b ⟨hb,by linarith⟩

theorem branch_good (hz : z ∈ branch h) : z ∈ good h := on_branch hz right_mem_uIcc

theorem along (hz : z ∈ good h) :
    HasDerivAt (fun t => h (t,z.2)) (fderiv ℝ h z (1,0)) z.1 :=
  (hz.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))


theorem branch_inj (h : ℝ × X → ℝ) : InjOn (change h) (branch h) := by
  rintro ⟨a,x⟩ ha ⟨b,y⟩ hb he
  have hxy : x = y := congrArg Prod.snd he
  subst y
  have hs (t : ℝ) (ht : t ∈ uIcc a b) : (t,x) ∈ good h := by
    rcases uIcc_subset_uIcc_union_uIcc (b := 0) ht with ht | ht
    · exact on_branch ha (by rwa [uIcc_comm] at ht)
    exact on_branch hb ht
  have hm : StrictMonoOn (fun t => h (t,x)) (uIcc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht => (along (hs t ht)).continuousAt.continuousWithinAt
    intro t ht
    have hg := hs _ (interior_subset ht)
    rw [(along hg).deriv]
    exact hg.2
  have heq : a = b := hm.injOn left_mem_uIcc right_mem_uIcc (congrArg Prod.fst he)
  rw [heq]

/-- A single-valued inverse on the correct component. -/
def undo (h : ℝ × X → ℝ) := Function.invFunOn (change h) (branch h)

theorem undo_change (hz : z ∈ branch h) : undo h (change h z) = z :=
  (branch_inj h).leftInvOn_invFunOn hz

end Vacuum.Clock
