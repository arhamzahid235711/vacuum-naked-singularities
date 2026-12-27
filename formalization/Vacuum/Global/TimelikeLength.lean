module

public import Vacuum.Global.NormalSeparation

/-!
# Local proper-time bound by signed separation

The target at the end of a curve is approached by nearby strict
future anchors. This keeps the square root smooth during every
comparison and avoids a singularity at zero separation.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Normal
open Geometry CoordinateData Variation

variable {M : Lorentz} {T : Vec → Vec} {p q x y : Vec}
  {A : Normal M T p} {σ : ℝ → Vec} {c t : ℝ}

def Timed (A : Normal M T p) (σ : ℝ → Vec) (c : ℝ) :=
  ∀ s ∈ Icc (0:ℝ) 1, σ s ∈ A.W ∧ ∃ v, HasDerivAt σ v s ∧
    FutureTimelike (M.g (σ s)) (T (σ s)) v ∧ M.g (σ s) v v = -c^2

namespace Timed
variable (H : A.Timed σ c)
include H

theorem slope (ht : t ∈ Icc (0:ℝ) 1) (hq : q ∈ A.W) (hp : 0 < A.L (σ t) q) :
    ∃ d < (0:ℝ), HasDerivAt (fun u => A.L (σ u) q) d t ∧
      d / (2*√(A.L (σ t) q)) ≤ -c := by
  obtain ⟨hx,v,hd,hv,hs⟩ := H t ht
  have h₁ := A.level_deriv hx hq hp
  have hsig := lorentz_signature M (A.inside hx)
  have ho := A.oriented.time _ (A.inside hx)
  have h₂ := branch_positive.mp hp
  refine ⟨_,?_,h₁.comp_hasDerivAt t hd,?_⟩
  · rw [map_smul,smul_apply,smul_eq_mul]
    exact mul_neg_of_pos_of_neg (by norm_num) (hsig.timelike_pair ho h₂ hv)
  have hh := hsig.reverse_bound ho h₂ hv hs
  rw [div_le_iff₀ (by positivity),map_smul,smul_apply,smul_eq_mul,A.level_eq hx hq hp,S,separation]
  linarith only [hh]

theorem cont (hq : q ∈ A.W) :
    ContinuousOn (fun t => A.L (σ t) q) (Icc (0:ℝ) 1) := by
  intro t ht
  obtain ⟨hx,v,hd,_⟩ := H t ht
  exact ((A.level_cont hx hq).comp hd.continuousAt).continuousWithinAt

theorem positive (hq : q ∈ A.W) (hp : 0 < A.L (σ 1) q) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < A.L (σ t) q := by
  have hs : Icc t (1:ℝ) ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_left ht.1
  apply hp.trans_le
  refine Ambient.monotone_positive ht.2 ((H.cont hq).mono hs) ?_ hp
  intro u hu hb
  obtain ⟨d,hd,hδ,_⟩ := H.slope (hs hu) hq hb
  exact ⟨d,hd,hδ⟩

theorem bound (hc : 0 < c) (hq : q ∈ A.W) (hp : 0 < A.L (σ 1) q) :
    c^2 ≤ A.S (σ 0) q := by
  let f (t : ℝ) := √(A.L (σ t) q)
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt f (deriv f t) t ∧ deriv f t ≤ -c := by
    have hi := Ioo_subset_Icc_self ht
    have hh := H.positive hq hp hi
    obtain ⟨d,_,he,hs⟩ := H.slope hi hq hh
    have hf : HasDerivAt f _ t := he.sqrt hh.ne'
    rw [hf.deriv]
    exact ⟨hf,hs⟩
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) zero_lt_one
    (H.cont hq).sqrt (fun t ht => (hd _ ht).1)
  rw [sub_zero,div_one] at he
  have hf : 0 ≤ f 1 := Real.sqrt_nonneg _
  have hh : c ≤ f 0 := by linarith only [he,(hd _ ht).2,hf]
  have ht₀ := left_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)
  have h₀ := H.positive hq hp ht₀
  have h₁ : c^2 ≤ (f 0)^2 := (sq_le_sq₀ hc.le (hc.le.trans hh)).mpr hh
  rwa [show (f 0)^2 = A.L (σ 0) q from Real.sq_sqrt h₀.le,
    A.level_eq (H _ ht₀).1 hq h₀] at h₁

theorem separation (hc : 0 < c) : A.Timelike (σ 0) (σ 1) ∧ c^2 ≤ A.S (σ 0) (σ 1) := by
  have h₀ := (H _ (left_mem_Icc.mpr zero_le_one)).1
  have h₁ := (H _ (right_mem_Icc.mpr zero_le_one)).1
  have hq := (A.ready _ h₁).future (A.oriented.time _ (A.inside h₁))
  have hh : ∃ᶠ q in 𝓝 (σ 1), q ∈ A.W ∧ 0 < A.L (σ 1) q :=
    ((hq.mono fun _ h => branch_positive.mpr h).and_eventually
      (A.openW.eventually_mem h₁)).mono fun _ h => h.symm
  have he : c^2 ≤ A.S (σ 0) (σ 1) := isClosed_Ici.mem_of_frequently_of_tendsto
    (hh.mono fun _ h => H.bound hc h.1 h.2) (A.target_cont h₀ h₁)
  have hn := neg_pos.mp ((sq_pos_of_pos hc).trans_le he)
  have hs := (A.tube _ h₀ _ h₁).limit
    (hh.mono fun _ h => branch_positive.mp (H.positive h.1 h.2
      (left_mem_Icc.mpr zero_le_one)))
  exact ⟨⟨hn,hs.2.lt_of_ne ((lorentz_signature M (A.inside h₀)).time_pair_ne
    (A.oriented.time _ (A.inside h₀)) hn)⟩,he⟩

end Timed
end Vacuum.Global.Normal
