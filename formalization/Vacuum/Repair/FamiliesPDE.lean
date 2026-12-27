module

public import Vacuum.Repair.SobolevSlice

/-!
# Uniform supremum and square-integral estimates for families of smooth slices
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {Ω : Type*}

abbrev Fields (Ω : Type*) := Ω → Scalar

def partJet (w : Word) (F : Fields Ω) : Fields Ω := fun q => jet w (F q)

def Nice (F : Fields Ω) := ∀ q, ContDiff ℝ ∞ (F q)

structure SupBound (F : Fields Ω) : Prop where
  nice : Nice F
  estimate : ∃ C ≥ (0:ℝ), ∀ q x, |F q x| ≤ C

def Controlled (e : Ω → ℝ) (F : Fields Ω) : Prop :=
  ∃ C ≥ (0:ℝ), ∀ q, L2Bound (C*e q) (F q)

variable {F G : Fields Ω} {e e' : Ω → ℝ}

lemma Nice.jet (hf : Nice F) (w : Word) : Nice (partJet w F) :=
  fun q => jet_smooth (hf q) w

lemma Nice.mul (hf : Nice F) (hg : Nice G) : Nice (F*G) :=
  fun q => (hf q).mul (hg q)

lemma Nice.add (hf : Nice F) (hg : Nice G) : Nice (F+G) :=
  fun q => (hf q).add (hg q)

lemma Nice.sub (hf : Nice F) (hg : Nice G) : Nice (F-G) :=
  fun q => (hf q).sub (hg q)

lemma partJet_add (hf : Nice F) (hg : Nice G) (w : Word) :
    partJet w (F+G) = partJet w F + partJet w G :=
  funext fun q => jet_add_smooth (hf q) (hg q) w

lemma partJet_mul (hf : Nice F) (hg : Nice G) (w : Word) (i : Index) :
    partJet (w++[i]) (F*G) =
      partJet w (partJet [i] F*G) + partJet w (F*partJet [i] G) := by
  have he : partJet [i] (F*G) = partJet [i] F * G + F * partJet [i] G :=
    funext fun q => diff_mul ((hf q).differentiable (by simp))
      ((hg q).differentiable (by simp)) i
  have ha : partJet (w++[i]) (F*G) = partJet w (partJet [i] (F*G)) :=
    funext fun q => jet_append w [i] _
  rw [ha,he,partJet_add ((hf.jet _).mul hg) (hf.mul (hg.jet _))]

lemma partJet_append (w v : Word) (F : Fields Ω) :
    partJet (w++v) F = partJet w (partJet v F) := funext fun q => jet_append w v (F q)

lemma partJet_sum {ι : Type*} (s : Finset ι) (f : ι → Fields Ω) (h : ∀ i ∈ s, Nice (f i))
    (w : Word) : partJet w (fun q x => ∑ i ∈ s, f i q x) =
      fun q x => ∑ i ∈ s, partJet w (f i) q x :=
  funext fun q => jet_sum_smooth s (fun i => f i q) (fun i hi => h i hi q) w

namespace SupBound

lemma zero : SupBound (0 : Fields Ω) := ⟨fun _ => contDiff_const,0,le_rfl,by simp⟩

lemma add (hf : SupBound F) (hg : SupBound G) : SupBound (F+G) := by
  obtain ⟨A,hA,hF⟩ := hf.estimate
  obtain ⟨B,hB,hG⟩ := hg.estimate
  exact ⟨hf.nice.add hg.nice,A+B,add_nonneg hA hB,fun q x =>
    (abs_add_le _ _).trans (add_le_add (hF q x) (hG q x))⟩

lemma mul (hf : SupBound F) (hg : SupBound G) : SupBound (F*G) := by
  obtain ⟨A,hA,hF⟩ := hf.estimate
  obtain ⟨B,hB,hG⟩ := hg.estimate
  refine ⟨hf.nice.mul hg.nice,A*B,mul_nonneg hA hB,fun q x => ?_⟩
  rw [Pi.mul_apply,Pi.mul_apply,abs_mul]
  exact mul_le_mul (hF q x) (hG q x) (abs_nonneg _) hA

lemma sum {ι : Type*} (s : Finset ι) (f : ι → Fields Ω)
    (h : ∀ i ∈ s, SupBound (f i)) : SupBound (fun q x => ∑ i ∈ s, f i q x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end SupBound

namespace Controlled

lemma nice (hf : Controlled e F) : Nice F := by
  obtain ⟨_,_,h⟩ := hf
  exact fun q => (h q).smooth

lemma zero (e : Ω → ℝ) : Controlled e 0 := by
  refine ⟨0,le_rfl,fun q => ?_⟩
  rw [zero_mul]
  exact L2Bound.zero

lemma mono (he : ∀ q, e q ≤ e' q) (hf : Controlled e F) : Controlled e' F := by
  obtain ⟨A,hA,h⟩ := hf
  exact ⟨A,hA,fun q => (h q).mono (mul_le_mul_of_nonneg_left (he q) hA)⟩

lemma add (hf : Controlled e F) (hg : Controlled e G) : Controlled e (F+G) := by
  obtain ⟨A,hA,hF⟩ := hf
  obtain ⟨B,hB,hG⟩ := hg
  refine ⟨A+B,add_nonneg hA hB,fun q => ?_⟩
  rw [add_mul]
  exact (hF q).add (hG q)

lemma sub (hf : Controlled e F) (hg : Controlled e G) : Controlled e (F-G) := by
  obtain ⟨A,hA,hF⟩ := hf
  obtain ⟨B,hB,hG⟩ := hg
  refine ⟨A+B,add_nonneg hA hB,fun q => ?_⟩
  rw [add_mul]
  exact (hF q).sub (hG q)

lemma mul (hf : Controlled e F) (hg : SupBound G) : Controlled e (F*G) := by
  obtain ⟨A,hA,hF⟩ := hf
  obtain ⟨B,hB,hG⟩ := hg.estimate
  refine ⟨B*A,mul_nonneg hB hA,fun q => ?_⟩
  rw [mul_assoc]
  exact (hF q).mul (hg.nice q) (hG q)

lemma mul_left (hf : Controlled e F) (hg : SupBound G) : Controlled e (G*F) := by
  rw [mul_comm G F]
  exact hf.mul hg

lemma sum {ι : Type*} (s : Finset ι) (f : ι → Fields Ω)
    (h : ∀ i ∈ s, Controlled e (f i)) : Controlled e (fun q x => ∑ i ∈ s, f i q x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero e
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Controlled

end Wave
end Vacuum.Repair
