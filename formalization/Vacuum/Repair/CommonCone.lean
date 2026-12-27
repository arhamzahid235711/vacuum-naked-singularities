module

public import Vacuum.Repair.ScaleInitial

/-!
# A common backward or forward cone for every meeting point of two physical diamonds
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

variable {T T' R R' s : ℝ} {z : Event} {a p p' : Space}

lemma common_cylinder (hs : 0 < s) (h : pack z ∈ diamond T p R)
    (k : pack (hom s a z) ∈ diamond T' p' R') :
    ∃ t b, |z.1| < t ∧ 2*|z.1| < b ∧ cyl t z.2 b ⊆ cyl T p R ∧
      ∀ y ∈ cyl t z.2 b, hom s a y ∈ cyl T' p' R' := by
  obtain ⟨ht,hx⟩ := pack_diamond.mp h
  obtain ⟨ht',hx'⟩ := pack_diamond.mp k
  rw [hom_time,abs_mul,abs_of_pos hs] at ht'
  rw [hom_time,abs_mul,abs_of_pos hs,hom_space] at hx'
  let t := min T (T'/s)
  let b := min (R - ‖z.2-p‖) ((R' - ‖s • z.2+a-p'‖)/s)
  have ht₀ : |z.1| < t := lt_min ht ((lt_div_iff₀ hs).mpr (by linarith))
  have hx₀ : 2*|z.1| < b := lt_min (by linarith) ((lt_div_iff₀ hs).mpr (by linarith))
  refine ⟨t,b,ht₀,hx₀,?_,?_⟩
  · intro y hy
    refine ⟨hy.1.trans_le (min_le_left ..),?_⟩
    have hl := hy.2.trans_le (min_le_left ..)
    have hm := norm_add_le (y.2-z.2) (z.2-p)
    rw [sub_add_sub_cancel] at hm
    linarith
  intro y hy
  constructor
  · rw [hom_time,abs_mul,abs_of_pos hs,mul_comm]
    exact (lt_div_iff₀ hs).mp (hy.1.trans_le (min_le_right ..))
  have hl := (lt_div_iff₀ hs).mp (hy.2.trans_le (min_le_right ..))
  have hm := norm_add_le (s • (y.2-z.2)) (s • z.2+a-p')
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,smul_sub,
    show s • y.2-s • z.2 + (s • z.2+a-p') = s • y.2+a-p' by abel] at hm
  rw [hom_space]
  linarith

lemma cyl_face {t b : ℝ} {q y : Space} (ht : 0 < t) (hy : ‖y-q‖ < b) :
    (0,y) ∈ cyl t q b :=
  ⟨by simpa,hy⟩

lemma cyl_ball {y : Space} (hy : (0,y) ∈ cyl T p R) : y ∈ ball p R := by
  rw [mem_ball,dist_eq_norm]
  exact hy.2

end Einstein
end Vacuum.Repair
