module

public import Vacuum.Repair.UnitStep

/-!
# One choice of chart radius, speed, lifespan and amplitude for all Euclidean centers
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

variable {ι : Type} [Fintype ι] {m : ℕ} {p : Space}
    {t T ℓ M R c S : ℝ} {D : Wave.Field ι}
    {Q : Quasi ι} {P : Base ι → Prop}

def boxSet (S R : ℝ) := Icc (0:ℝ) S ×ˢ closedBall (0:Space) R

lemma compact_box (S R : ℝ) : IsCompact (boxSet S R) :=
  isCompact_Icc.prod (isCompact_closedBall ..)

lemma box_mem {z : Event} : z ∈ boxSet S R ↔ z.1 ∈ Icc 0 S ∧ ‖z.2‖ ≤ R := by
  simp [boxSet]

namespace Quasi

structure Localized (Q : Quasi ι) (P : Base ι → Prop) (S R : ℝ) : Prop where
  exterior : Q.Exterior P R
  regular : ∀ p ∈ boxSet S (R+2), Q.regular p
  guard : ∀ p ∈ boxSet S (R+2), ∀ᶠ w in 𝓝 (p,(0 : State ι)), P w

def all_centers (Q : Quasi ι) (P : Base ι → Prop) (S : ℝ) (m : ℕ)
    (ℓ T c b C : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) S, ∀ e > (0:ℝ), e ≤ b → ∀ D, Profile m ℓ e D →
    ∀ p, ∃ Y, Q.UnitStep P m t T c ℓ (C*e) p D Y

theorem Localized.launch (h : Q.Localized P S R) (hm : 7 ≤ m) :
    ∃ c > (0:ℝ), ∃ T > (0:ℝ), c*T < 1 ∧
      ∃ b > (0:ℝ), ∃ C > (0:ℝ), ∀ ℓ, 0 < ℓ → ℓ ≤ b →
        Q.all_centers P S m ℓ T c b C := by
  obtain ⟨c,hc,hv⟩ := uniform_speed (compact_box ..) h.regular
  let T := 1 / (2*c)
  have ht : 0 < T := by unfold T; positivity
  have hct : c*T < 1 := by unfold T; field_simp; norm_num
  have hp (p) (hp : p ∈ boxSet S (R+2)) :
      ∀ᶠ u in 𝓝 (p,(0 : State ι)), Q.allowed P c u :=
    (h.regular p hp).1.and ((h.guard p hp).and (hv p hp))
  obtain ⟨d,hd,A,hA,go⟩ := Quasi.launch Q (compact_box ..) h.regular hp hm ht
  let b := min 1 (min d (d^2))
  have hb : 0 < b := lt_min one_pos (lt_min hd (pow_pos hd _))
  refine ⟨c,hc,T,ht,hct,b,hb,A+1,by positivity,fun ℓ hℓ hl t h₀ e he he' D hD p => ?_⟩
  rcases le_or_gt ‖p‖ (R+2) with hq|hq
  · obtain ⟨U,hu,hs,hi⟩ := hD.sample p
    obtain ⟨W,hw,hp⟩ := go (t,p) (box_mem.mpr ⟨h₀,hq⟩) ℓ hℓ
      (hl.trans ((min_le_right ..).trans (min_le_left ..))) e he
      (he'.trans ((min_le_right ..).trans (min_le_right ..))) U hu hs
    have hh := unit_of_box hℓ hw hp hi
    exact ⟨_,⟨hh.solve,hh.valid,hh.speed,hh.initial,fun _ ht =>
      (hh.estimate _ ht).mono (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) he.le)⟩⟩
  exact ⟨_,h.exterior.trivial hq (hl.trans (min_le_left ..)) hc.le
    (hD.mono (le_mul_of_one_le_left he.le (le_add_of_nonneg_left hA.le))) t T⟩

def strip (t T : ℝ) := {z : Event | |z.1-t| < T}

def diagonal (F : Space → Column ι) : Column ι := fun i z => F z.2 i z

lemma inner_subset {x : Space} (hx : ‖x-p‖ < ℓ) :
    around t (T*ℓ) x ℓ ⊆ interiorBox (t,p) ℓ T := by
  intro z hz
  exact ⟨hz.1,(norm_sub_le_norm_sub_add_norm_sub z.2 x p).trans_lt
    ((add_lt_add hz.2 hx).trans_eq (two_mul _).symm)⟩

theorem diagonal_eq {F : Space → Column ι}
    (h : ∀ p, Q.UnitStep P m t T c ℓ M p D (F p))
    (hl : 0 < ℓ) (hc : 0 ≤ c) (hct : c*T < 1)
    {z : Event} (hz : z ∈ strip t (T*ℓ)) (hx : ‖z.2-p‖ < ℓ) (i : ι) :
    diagonal F i z = F p i z := by
  have h₀ : ‖z.2-z.2‖ < ℓ := by simpa using hl
  have ha := inner_subset (t:=t) (T:=T) h₀
  have hb := inner_subset (t:=t) (T:=T) hx
  have he (x : Space) (hy : ‖x-z.2‖ < ℓ) (i : ι) : F z.2 i (t,x) = F p i (t,x) := by
    have ht : (t,x) ∈ around t (T*ℓ) z.2 ℓ :=
      ⟨by simpa using (abs_nonneg _).trans_lt (show |z.1-t| < T*ℓ from hz),hy⟩
    exact ((h _).initial _ (ha ht).2 i).trans ((h _).initial _ (hb ht).2 i).symm
  have hd : c*|z.1-t| < ℓ :=
    (mul_le_mul_of_nonneg_left (show |z.1-t| < T*ℓ from hz).le hc).trans_lt
      (by rw [← mul_assoc]; exact mul_lt_of_lt_one_left hl hct)
  exact (h _).solve.agreement (h p).solve ha hb hc
    (fun z hz => (h _).speed z (ha hz)) he (z:=z) hz (by simpa using hd) i

end Quasi
end LocalWave
end Vacuum.Repair
