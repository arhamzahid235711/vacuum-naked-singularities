module

public import Vacuum.Geometry.RoundMeasured

/-!
Summing the inverse expansion over the exact order-n angular
Sobolev seminorm. The direction of all quantifiers retains
uniform constants across cut, chart and input changes on the
fixed compact patch K.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Set MeasureTheory

variable {f : Scalar} {n : ℕ} {m u v : ℝ} {K : Set Vec}

theorem slice_sumSq (hf : sliceReg n f u v) :
    slice u v (sumSq n f) = ∑ I ∈ bundle n, patch (cut I f u v) := by
  have he (I : List Slot) (hi : I ∈ bundle n) :
      Integrable (fun z => normSq (iter I f (place u v z))) (volume.restrict disk) := by
    have hc : Continuous (cut I f u v) :=
      continuous_iff_continuousAt.mpr fun z =>
        (iter_reg I (hf z) (n:=0) (by simpa using (mem_bundle n I).mp hi)).continuousAt.comp
          (place_regular u v z 1).continuousAt
    exact (continuous_normSq.comp hc).integrableOn_Icc
  rw [slice]
  unfold sumSq
  rw [integral_finsetSum (bundle n) he]
  simp only [patch,cut,Function.comp_apply,normSq_eq_norm_sq]

theorem slice_angular (hf : sliceReg (n+1) f u v) :
    slice u v (angularSum n f) =
      slice u v (sumSq n (du 2 f)) + slice u v (sumSq n (du 3 f)) := by
  have hh (i : Slot) : sliceReg n (du i f) u v := fun z => du_reg (hf z) i
  exact integral_add (f:=sumSq n (du 2 f) ∘ place u v) (g:=sumSq n (du 3 f) ∘ place u v)
    (hh 2).sum.integrableOn_Icc (hh 3).sum.integrableOn_Icc

namespace Transfer

def RotationBound (m : ℝ) (n : ℕ) (K : Set Vec) (P : Claim) :=
  ∀ (I : List Direction) (J : List Slot), temporal J → I.length + J.length ≤ n →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f u v d, onTile K u v → sliceReg (n+1) f u v → P f u v d →
      patchRotation m (lift I m (cut J f u v)) ≤ C*d

variable {F : Family Scalar} {P : Claim}

theorem RotationBound.atom (h : RotationBound m n K P) (ha : rotated m n F) :
    Measured n K P F := by
  rcases ha with ⟨i,I,J,ht,hj,rfl⟩
  obtain ⟨C,hC,hb⟩ := h I J ht hj
  refine ⟨C,hC,fun f u v d hk hf hp => ?_⟩
  obtain ⟨hd,he⟩ := hf.turns m (I:=basis i::I) (J:=J) (by simp; omega)
  rw [turns,lift] at he
  refine ⟨hd.continuousOn,?_⟩
  rw [he]
  apply le_trans _ (hb f u v d hk hf hp)
  exact Finset.single_le_sum (f:=fun j => patch (lie (basis j) m (lift I m (cut J f u v))))
    (fun _ _ => patch_nonneg _) (Finset.mem_univ i)

theorem RotationBound.partial (h : RotationBound m n K P)
    (hc : IsCompact K) (hk : K ⊆ Calc.patch) {i : Slot} (hi : Horizontal i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f u v d, onTile K u v → sliceReg (n+1) f u v → P f u v d →
      slice u v (sumSq n (du i f)) ≤ C*d := by
  have he (I : List Slot) (hI : I ∈ bundle n) :=
    span_measured hc hk (turns_inverse m I hi ((mem_bundle n I).mp hI)) (fun _ => h.atom)
  unfold Measured at he
  choose C hC hb using he
  refine ⟨∑ I ∈ (bundle n).attach, C I.val I.property,Finset.sum_nonneg fun I _ =>
    hC I.val I.property,fun f u v d ht hf hp => ?_⟩
  have hh : sliceReg n (du i f) u v := fun z => du_reg (hf z) i
  rw [slice_sumSq hh,← Finset.sum_attach (bundle n),Finset.sum_mul]
  exact Finset.sum_le_sum fun I _ => (hb I.val I.property f u v d ht hf hp).2

theorem RotationBound.inverse (h : RotationBound m n K P)
    (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f u v d, onTile K u v → sliceReg (n+1) f u v → P f u v d →
      slice u v (angularSum n f) ≤ C*d := by
  obtain ⟨A,hA,h₁⟩ := h.partial hc hk (.inl rfl)
  obtain ⟨B,hB,h₂⟩ := h.partial hc hk (.inr rfl)
  refine ⟨A+B,add_nonneg hA hB,fun f u v d ht hf hp => ?_⟩
  rw [slice_angular hf,add_mul]
  exact add_le_add (h₁ f u v d ht hf hp) (h₂ f u v d ht hf hp)

end Transfer
end Vacuum.Geometry.Spin.Spherical.Round
