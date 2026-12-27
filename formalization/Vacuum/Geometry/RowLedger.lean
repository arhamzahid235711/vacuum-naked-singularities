module

public import Vacuum.Geometry.RowProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Apply the component bounds to all four pairs. The total constant is
irrelevant to the exponents, but recording it makes explicit which
quantities must be small to absorb the linear part.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Shell.RowSize

open Complex

variable {s A : ℝ} {d : Deviations} (r : RowSize d A s) (h : Band s)
  (Y : Pack) (P mP T : ℂ)
include r h

theorem pair0 :
    power s * (normSq (d.L Y mP 0) + normSq (d.N Y P T 0)) ≤ 1024*A*buffer s Y P := by
  have hA := r.nonneg
  have hB := r.weak_nonneg
  have hC := le_mul_of_one_le_right hA h.strong
  have l₀ := r.weighted_extreme Y P (norm_linear d.AL d.Cm r.AL r.Cm).1
  have l₁ := r.weighted_first Y P h ((norm_linear d.BL d.Am r.BL r.Am).2.1.trans
    (mul_le_mul_of_nonneg_left hC (by norm_num)))
  have l₂ := r.weighted_weak Y P h (z:=3*d.Bm)
    (by rw [norm_three_mul]; linarith [r.Bm]) (show (2:Fin 5) ≤ 2 by decide)
  have n₀ := r.weighted_extreme Y P (z:=-4*d.Abar)
    (by rw [norm_neg_four_mul]; linarith [r.Abar])
  have n₁ := r.weighted_first Y P h (z:=4*d.Bbar)
    (by rw [norm_four_mul]; linarith [r.Bbar])
  have hl := mul_le_mul_of_nonneg_left
    (norm_three ((4*d.AL-d.Cm)*Y 0) ((4*d.BL-2*d.Am)*Y 1) (3*d.Bm*Y 2))
    (Band.pow_nonneg s)
  have hn := mul_le_mul_of_nonneg_left
    (norm_sub (-4*d.Abar*Y 0) (4*d.Bbar*Y 1)) (Band.pow_nonneg s)
  simp [Deviations.L,Deviations.N,-neg_mul]
  linarith only [l₀,l₁,l₂,n₀,n₁,hl,hn]

theorem pair1 :
    normSq (d.L Y mP 1) + normSq (d.N Y P T 1) ≤
      2560*A*buffer s Y P + 8*normSq mP + 4*normSq T := by
  have hA := r.nonneg
  have hB := r.weak_nonneg
  have hC := mul_nonneg hA (Band.pow_nonneg s)
  have l₀ := r.extreme Y P (z:=d.CL) (by linarith [r.CL])
  have l₁ := r.ordinary Y P h (norm_linear d.AL d.Cm r.AL r.Cm).2.2.1
    (show (1:Fin 5) ≤ 1 by decide)
  have l₂ := r.ordinary Y P h (z:=3*d.BL) (by rw [norm_three_mul]; linarith [r.BL])
    (show (1:Fin 5) ≤ 2 by decide)
  have l₃ := r.weak Y P (z:=2*d.Bm) (by rw [norm_two_mul]; linarith [r.Bm])
    (show (2:Fin 5) ≤ 3 by decide)
  have n₁ := r.ordinary Y P h (z:=-2*d.Abar)
    (by rw [norm_neg_two_mul]; linarith [r.Abar]) (show (1:Fin 5) ≤ 1 by decide)
  have n₂ := r.corrected Y P (z:=3*d.Bbar) (by rw [norm_three_mul]; linarith [r.Bbar])
  have hl := norm_five (d.CL*Y 0) ((2*d.AL-2*d.Cm)*Y 1) (3*d.BL*Y 2) (2*d.Bm*Y 3) mP
  have hn := norm_three' (-2*d.Abar*Y 1) (3*d.Bbar*(Y 2-P)) T
  simp [Deviations.L,Deviations.N,-neg_mul]
  linarith only [l₀,l₁,l₂,l₃,n₁,n₂,hl,hn]

theorem pair2 :
    normSq (d.L Y mP 2) + normSq (d.N Y P T 2) ≤ 1280*A*buffer s Y P := by
  have hA := r.nonneg
  have hB := r.weak_nonneg
  have l₁ := r.ordinary Y P h (z:=2*d.CL)
    (by rw [norm_two_mul]; linarith [r.bounded_CL h]) (show (1:Fin 5) ≤ 1 by decide)
  have l₂ := r.ordinary Y P h (z:=3*d.Cm) (by rw [norm_three_mul]; linarith [r.Cm])
    (show (1:Fin 5) ≤ 2 by decide)
  have l₃ := r.ordinary Y P h (norm_linear d.BL d.Am r.BL r.Am).2.2.2.1
    (show (1:Fin 5) ≤ 3 by decide)
  have l₄ := r.weak Y P (z:=d.Bm) (by linarith [r.Bm])
    (show (2:Fin 5) ≤ 4 by decide)
  have n₁ := r.ordinary Y P h (z:=-2*d.Cbar)
    (by rw [norm_neg_two_mul]; linarith [r.Cbar]) (show (1:Fin 5) ≤ 1 by decide)
  have n₃ := r.weak Y P (z:=2*d.Bbar) (by rw [norm_two_mul]; linarith [r.Bbar])
    (show (2:Fin 5) ≤ 3 by decide)
  have hl := norm_four (2*d.CL*Y 1) (3*d.Cm*Y 2) ((2*d.BL+2*d.Am)*Y 3) (d.Bm*Y 4)
  have hn := norm_sub (-2*d.Cbar*Y 1) (2*d.Bbar*Y 3)
  simp [Deviations.L,Deviations.N,-neg_mul]
  linarith only [l₁,l₂,l₃,l₄,n₁,n₃,hl,hn]

theorem pair3 :
    normSq (d.L Y mP 3) + normSq (d.N Y P T 3) ≤ 1536*A*buffer s Y P := by
  have hA := r.nonneg
  have hB := r.weak_nonneg
  have l₂ := r.ordinary Y P h (z:=3*d.CL)
    (by rw [norm_three_mul]; linarith [r.bounded_CL h]) (show (1:Fin 5) ≤ 2 by decide)
  have l₃ := r.ordinary Y P h (norm_linear d.AL d.Cm r.AL r.Cm).2.2.2.2.1
    (show (1:Fin 5) ≤ 3 by decide)
  have l₄ := r.ordinary Y P h (norm_linear d.BL d.Am r.BL r.Am).2.2.2.2.2
    (show (1:Fin 5) ≤ 4 by decide)
  have n₂ := r.ordinary Y P h (z:=-3*d.Cbar)
    (by rw [norm_neg_three_mul]; linarith [r.Cbar]) (show (1:Fin 5) ≤ 2 by decide)
  have n₃ := r.ordinary Y P h (z:=2*d.Abar) (by rw [norm_two_mul]; linarith [r.Abar])
    (show (1:Fin 5) ≤ 3 by decide)
  have n₄ := r.weak Y P (z:=d.Bbar) (by linarith [r.Bbar])
    (show (2:Fin 5) ≤ 4 by decide)
  have hl := norm_three' (3*d.CL*Y 2) ((2*d.AL+4*d.Cm)*Y 3) ((d.BL+4*d.Am)*Y 4)
  have hn := norm_three (-3*d.Cbar*Y 2) (2*d.Abar*Y 3) (d.Bbar*Y 4)
  simp [Deviations.L,Deviations.N,-neg_mul]
  linarith only [l₂,l₃,l₄,n₂,n₃,n₄,hl,hn]

theorem ledger :
    (∑ i, rowWeight s i * (normSq (d.L Y mP i) + normSq (d.N Y P T i))) ≤
      6400*A*buffer s Y P + 8*normSq mP + 4*normSq T := by
  simp [Fin.sum_univ_four,rowWeight]
  linarith only [r.pair0 h Y P mP T,r.pair1 h Y P mP T,
    r.pair2 h Y P mP T,r.pair3 h Y P mP T]

end Vacuum.Geometry.Spin.Shell.RowSize
