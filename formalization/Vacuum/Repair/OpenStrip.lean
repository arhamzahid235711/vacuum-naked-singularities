module

public import Vacuum.Repair.AllCenters

/-!
# A smooth solution on the entire spatial strip with the full initial Sobolev order
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

variable {ι : Type} [Fintype ι] {m : ℕ} {p : Space}
    {t T ℓ M R c S K : ℝ} {D : Wave.Field ι}
    {Q : Quasi ι} {P : Base ι → Prop} {F : Space → Column ι}

namespace Quasi

structure Whole (Q : Quasi ι) (P : Base ι → Prop) (m : ℕ)
    (ℓ c M : ℝ) (I : Set ℝ) (Y : Column ι) : Prop where
  solve : Q.Solution {z | z.1 ∈ I} Y
  valid : ∀ z : Event, z.1 ∈ I → P (record Y z)
  speed : ∀ z : Event, z.1 ∈ I → Signal c (Q.matrix (record Y z))
  estimate : ∀ s ∈ I, Profile m ℓ M (sliceAt Y s)

def period (t T : ℝ) := {s : ℝ | |s-t| < T}

lemma strip_open (t T : ℝ) : IsOpen (strip t T) :=
  isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const

lemma diagonal_sample (h : ∀ p, Q.UnitStep P m t T c ℓ M p D (F p))
    (hl : 0 < ℓ) (hc : 0 ≤ c) (hct : c*T < 1)
    {s : ℝ} (hs : |s-t| < T*ℓ) (p : Space) :
    halfWindow m p ℓ M (sliceAt (diagonal F) s) := by
  obtain ⟨V,hv,he,ha⟩ := (h p).estimate s hs
  refine ⟨V,hv,he,fun x hx i => (ha x (by linarith) i).trans ?_⟩
  exact (diagonal_eq (p:=p) h hl hc hct (z:=(s,p+ℓ • x)) hs
    (by rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hl]
        exact mul_lt_of_lt_one_right hl hx) i).symm

theorem diagonal_solution (h : ∀ p, Q.UnitStep P m t T c ℓ M p D (F p))
    (hl : 0 < ℓ) (hc : 0 ≤ c) (hct : c*T < 1) :
    Q.Solution (strip t (T*ℓ)) (diagonal F) := by
  apply Solution.local
  intro z hz
  refine ⟨_,_,(h z.2).solve,⟨hz,by simp; positivity⟩,fun i => ?_⟩
  have hx : ∀ᶠ w : Event in 𝓝 z, ‖w.2-z.2‖ < ℓ :=
    (continuous_snd.sub continuous_const).norm.continuousAt (x:=z) |>.eventually
      (gt_mem_nhds (by simpa using hl))
  filter_upwards [(strip_open ..).eventually_mem hz,hx] with w hw hx'
  exact diagonal_eq h hl hc hct hw hx' i

theorem diagonal_whole (h : ∀ p, Q.UnitStep P m t T c ℓ M p D (F p))
    (hl : 0 < ℓ) (hc : 0 ≤ c) (hct : c*T < 1) (he : 0 ≤ M)
    (glue : ∀ p ℓ M, 0 ≤ M → ∀ U : Wave.Field ι,
      (∀ x, halfWindow m x ℓ M U) → window m p ℓ (K*M) U) :
    Q.Whole P m ℓ c (K*M) (period t (T*ℓ)) (diagonal F) ∧ sliceAt (diagonal F) t = D := by
  have hs := diagonal_solution h hl hc hct
  have mem (z : Event) (hz : z.1 ∈ period t (T*ℓ)) : z ∈ interiorBox (t,z.2) ℓ T :=
    ⟨hz,by simpa using mul_pos zero_lt_two hl⟩
  refine ⟨⟨hs,fun z hz => (h _).valid z (mem z hz),fun z hz => (h _).speed z (mem z hz),
    fun s ht => ⟨slice_smooth hs (t:=s) (fun _ => ht),
      fun p => glue _ _ _ he _ (diagonal_sample h hl hc hct ht)⟩⟩,?_⟩
  funext i x
  exact (h x).initial x (by simpa using mul_pos zero_lt_two hl) i

def UniformStep (Q : Quasi ι) (P : Base ι → Prop) (m : ℕ)
    (S ℓ c h b C : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) S, ∀ e > (0:ℝ), e ≤ b → ∀ D, Profile m ℓ e D →
    ∃ Y, Q.Whole P m ℓ c (C*e) (period t (2*h)) Y ∧ sliceAt Y t = D

theorem Localized.step (h : Q.Localized P S R) (hm : 7 ≤ m) :
    ∃ b > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ ℓ, 0 < ℓ → ℓ ≤ b →
      ∃ a > (0:ℝ), Q.UniformStep P m S ℓ c a b C := by
  obtain ⟨c,hc,T,hT,hct,b,hb,B,hB,go⟩ := h.launch hm
  obtain ⟨K,hK,hk⟩ := glue_window ι m
  refine ⟨b,hb,c,hc,K*B,mul_pos hK hB,fun ℓ hℓ hl =>
    ⟨T*ℓ/2,half_pos (mul_pos hT hℓ),fun t ht e he he' D hD => ?_⟩⟩
  choose Y hy using go ℓ hℓ hl t ht e he he' D hD
  rw [mul_assoc,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact ⟨_,diagonal_whole hy hℓ hc.le hct (mul_pos hB he).le hk⟩

end Quasi
end LocalWave
end Vacuum.Repair
