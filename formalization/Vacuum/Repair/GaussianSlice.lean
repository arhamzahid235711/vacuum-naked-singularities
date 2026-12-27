module

public import Vacuum.Repair.GaugePropagation

/-!
# Unit-lapse, zero-shift spacelike slices and spatial derivatives of their metric
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

def face (y : Space) : Vec := pack (0,y)

structure Slice (M : Lorentz) (s : Set Space) (A : Data) : Prop where
  isOpen : IsOpen s
  domain : ∀ y ∈ s, face y ∈ M.domain
  smooth : ∀ y ∈ s, ContDiffAt ℝ ∞ M.g (face y)
  lapse : ∀ y ∈ s, ge M 0 0 (face y) = -1
  shift : ∀ y ∈ s, ∀ i : Index, ge M 0 i.succ (face y) = 0
  spatial : ∀ y ∈ s, ∀ i j : Index, ge M i.succ j.succ (face y) = A.g y i j
  normal : ∀ y ∈ s, ∀ i j : Index,
    P 0 (ge M i.succ j.succ) (face y) = -2 * A.K y i j

variable {M : Lorentz} {A : Data} {s : Set Space} {y : Space}

lemma spatial_partial {F : Scalar4} {f : Scalar}
    (hf : ContDiffAt ℝ ∞ F (face y)) (he : F ∘ face =ᶠ[𝓝 y] f) (i : Index) :
    P i.succ F (face y) = diff i f y := by
  have h₁ : SmoothAt (F ∘ pack) (0,y) := hf.comp (f:=pack) (0,y) pack.contDiff.contDiffAt
  have h₂ := del_pack (z:=(0,y)) i.succ hf
  rw [slit_succ,del_space h₁] at h₂
  rw [face,← h₂]
  change diff i (F ∘ face) y = _
  unfold diff
  rw [he.fderiv_eq]

namespace Slice
variable (h : Slice M s A)
include h

lemma ge_reg (hy : y ∈ s) (i j : Four) : ContDiffAt ℝ ∞ (ge M i j) (face y) :=
  ge_regular (h.smooth _ hy) i j

lemma shift' (hy : y ∈ s) (i : Index) : ge M i.succ 0 (face y) = 0 :=
  (M.g_symm (h.domain _ hy) _ _).trans (h.shift _ hy i)

lemma P_lapse (hy : y ∈ s) (i : Index) : P i.succ (ge M 0 0) (face y) = 0 := by
  have he : ge M 0 0 ∘ face =ᶠ[𝓝 y] fun _ => -1 :=
    (h.isOpen.eventually_mem hy).mono h.lapse
  rw [spatial_partial (h.ge_reg hy 0 0) he]
  simp [diff]

lemma P_shift (hy : y ∈ s) (i j : Index) : P i.succ (ge M 0 j.succ) (face y) = 0 := by
  have he : ge M 0 j.succ ∘ face =ᶠ[𝓝 y] fun _ => 0 :=
    (h.isOpen.eventually_mem hy).mono fun _ hz => h.shift _ hz j
  rw [spatial_partial (h.ge_reg hy 0 _) he]
  simp [diff]

lemma P_shift' (hy : y ∈ s) (i j : Index) : P i.succ (ge M j.succ 0) (face y) = 0 := by
  rw [P_congr _ (ge_symm (h.domain _ hy) j.succ 0),h.P_shift hy]

lemma P_spatial (hy : y ∈ s) (i j k : Index) :
    P i.succ (ge M j.succ k.succ) (face y) = A.dg i j k y :=
  spatial_partial (h.ge_reg hy _ _) (f:=A.met j k)
    ((h.isOpen.eventually_mem hy).mono fun _ hz => h.spatial _ hz j k) i

lemma symmetric (hy : y ∈ s) : A.SymmAt y := by
  constructor
  · intro i j
    rw [← h.spatial _ hy,← h.spatial _ hy]
    exact M.g_symm (h.domain _ hy) _ _
  intro i j
  have ht := P_congr 0 (ge_symm (h.domain _ hy) i.succ j.succ)
  rw [h.normal _ hy,h.normal _ hy] at ht
  linarith

end Slice

end Einstein
end Vacuum.Repair
