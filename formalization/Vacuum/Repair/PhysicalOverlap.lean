module

public import Vacuum.Repair.CommonCone

/-!
# Exact uniqueness and affine transition equality on the entire overlap of harmonic Cauchy charts
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

def Matching (s : ℝ) (a : Space) (p : Space) (R : ℝ) (p' : Space) (R' : ℝ)
    (A B : Data) : Prop :=
  ∀ x ∈ ball p R, s • x+a ∈ ball p' R' → SameJets s A B x (s • x+a)

variable {T T' R R' s : ℝ} {z : Event} {a p p' : Space} {U V : Column Entry}
    {A B : Data}

theorem Reduced.overlap (h : Reduced T p R U) (k : Reduced T' p' R' V)
    (hi : Initialized p R A U) (ki : Initialized p' R' B V)
    (hs : 0 < s) (he : Matching s a p R p' R' A B)
    (hz : pack z ∈ diamond T p R) (hw : pack (hom s a z) ∈ diamond T' p' R') :
    evaluate U z = evaluate V (hom s a z) := by
  obtain ⟨t,b,ht,hb,hu,hv⟩ := common_cylinder hs hz hw
  have ht' := (abs_nonneg _).trans_lt ht
  have hp (x) (hx : ‖x-z.2‖ < b) : x ∈ ball p R :=
    cyl_ball (hu (cyl_face ht' hx))
  have hq (x) (hx : ‖x-z.2‖ < b) : s • x+a ∈ ball p' R' :=
    cyl_ball (hom_face s a x ▸ hv _ (cyl_face ht' hx))
  have h₁ (x) (hx : ‖x-z.2‖ < b) : evaluate U (0,x) = evaluate V (hom s a (0,x)) := by
    rw [hom_face,← current_pack,← current_pack V]
    exact (hi.values x (hp x hx)).trans
      ((he x (hp x hx) (hq x hx)).positions.trans (ki.values _ (hq x hx)).symm)
  have h₂ (x) (hx : ‖x-z.2‖ < b) (i) :
      td (U i) (0,x) = td (pull s a V i) (0,x) := by
    change Rates U x i = td (V i ∘ hom s a) (0,x)
    rw [pull_td (k.solves.regular i _ (hv _ (cyl_face ht' hx))),hom_face]
    change Rates U x i = s * Rates V (s • x+a) i
    rw [hi.rates _ (hp x hx),ki.rates _ (hq x hx)]
    exact (he x (hp x hx) (hq x hx)).velocities i
  have hh := h.restrict hu
  exact funext (hh.classical.unique (k.pulled hv) hh.solves.causal
    (fun x hx i => congrFun (h₁ x hx) i) h₂ ht (by simpa))

variable {M N : Lorentz} {m n : ℕ} {e d : ℝ}

theorem Realized.overlap (h : Realized m T R e A M) (k : Realized n T' R' d B N)
    (hs : 0 < s) (he : Matching s a 0 R 0 R' A B)
    (hz : pack z ∈ M.domain) (hw : pack (hom s a z) ∈ N.domain) :
    M.g (pack z) = N.g (pack (hom s a z)) := by
  rw [h.domain] at hz
  rw [k.domain] at hw
  obtain ⟨U,hr,hi,rfl⟩ := h.realization
  obtain ⟨V,kr,ki,rfl⟩ := k.realization
  rw [hr.chart_eq,kr.chart_eq]
  change metric (current U (pack z)) = metric (current V (pack (hom s a z)))
  rw [current_pack,current_pack,hr.overlap kr hi ki hs he hz hw]

theorem Realized.unique (h : Realized m T R e A M) (k : Realized n T' R' d A N)
    (hz : pack z ∈ M.domain) (hw : pack z ∈ N.domain) :
    M.g (pack z) = N.g (pack z) := by
  have hs : Matching 1 0 0 R 0 R' A A := by
    intro x _ _
    rw [one_smul,add_zero]
    exact ⟨rfl,fun _ _ => (one_mul _).symm,fun _ _ _ => (one_mul _).symm⟩
  have hid : hom 1 0 z = z := by
    change (1:ℝ) • z + 0 = z
    simp
  simpa only [hid] using h.overlap k one_pos hs hz (by simpa only [hid])

end Einstein
end Vacuum.Repair
