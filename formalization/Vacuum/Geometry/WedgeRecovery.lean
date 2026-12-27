module

public import Vacuum.Geometry.CompactDivergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Signed estimate (12) on affine optical strips. In particular this
allows the exact ratio band from the tilted collar to s=1/3 and
truncations closing at a time slice. The two extensions need only
share the first metric jet and frame values at their common front.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set MeasureTheory Shell

variable {K : Set Vec} {D : ℝ} {M N : Lorentz} {E F : Tetrad}
    {r q : Wedge} {n : ℕ} {a b c d : Vec}

theorem SmoothPiece.wedge (h : SmoothPiece M E n (r.strip a b))
    (hr : r.Range a b) (hs : b 0 ≤ 0 ∨ 0 ≤ a 0) (C : Cutoff) :
    r.Regular M (hierarchy n C M E) a b :=
  ⟨hr,hs,h.domain,h.hierarchy_cont C,fun _ => h.hierarchy_diff C,h.hierarchy_integrable C⟩

theorem Joint.wedge_normal (h : Joint M N E F a b c d)
    (hm : M.IsVacuum) (hn : N.IsVacuum)
    (hs : r.Range a b) (ht : q.Range c d)
    (hl : SmoothPiece M E n (r.strip a b)) (hr : SmoothPiece N F n (q.strip c d)) (C : Cutoff) :
    Lorentz.FrontMatch M N (hierarchy n C M E) (hierarchy n C N F) a b c d := by
  refine ⟨h.left,h.right,h.lower,h.upper,?_⟩
  intro y hy
  let x := (0 : Fin 4).insertNth (α:=fun _ => ℝ) 0 y
  have hz : x 0 = 0 := by simp [x]
  have hu : (0:ℝ) ∈ Icc (a 0) (b 0) := h.left ▸ right_mem_Icc.mpr (hs.ordered 0)
  have hv : (0:ℝ) ∈ Icc (c 0) (d 0) := h.right ▸ left_mem_Icc.mpr (ht.ordered 0)
  have hy' := hy
  rw [h.lower,h.upper] at hy'
  have hx : x ∈ r.strip a b := ⟨x,Fin.insertNth_mem_Icc.mpr ⟨hu,hy⟩,r.fixed hz⟩
  have hx' : x ∈ q.strip c d := ⟨x,Fin.insertNth_mem_Icc.mpr ⟨hv,hy'⟩,q.fixed hz⟩
  exact hierarchy_normal (h.trace y hy) hm hn (hl.reserve hx) (hr.reserve hx') C

theorem coercive_piece (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) (hD : 0 ≤ D) :
    ∃ H A : ℝ, 1 ≤ H ∧ 0 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad}
      {S : Set Vec} {ε : ℝ},
      SmoothPiece M E n S → ShellNorms n M E (M.volumeOn S) K D ε → ∀ C : Cutoff,
      (∫ x, M.divergence (hierarchy n C M E) x ∂M.volumeOn S) +
        C.μ/(256*H) * rawBulk n M E (M.volumeOn S) ≤ A * ε^4 := by
  obtain ⟨A,hA,ha⟩ := hierarchy_integral n hc hk hD
  obtain ⟨H,hH,hh⟩ := comparison_integral n hc hk
  refine ⟨H,A,hH,hA,?_⟩
  intro M E S ε h hs C
  exact (add_le_add le_rfl (hh hs C)).trans (ha hs C (h.hierarchy_integrable C))

theorem recovered_piece (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) (hD : 0 ≤ D) :
    ∃ δ H A : ℝ, 0 < δ ∧ 1 ≤ H ∧ 0 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad}
      {S : Set Vec} {ε : ℝ},
      SmoothPiece M E n S → RecoveryNorms n M E (M.volumeOn S) K D ε → ε ≤ δ →
      ∀ C : Cutoff, (∫ x, M.divergence (hierarchy n C M E) x ∂M.volumeOn S) +
        C.μ/(256*H) * rawBulk n M E (M.volumeOn S) ≤ A * ε^4 := by
  obtain ⟨H,A,hH,hA,ha⟩ := coercive_piece n hc hk hD
  obtain ⟨B,hB,hb⟩ := recovered_shell n hc hk hD
  have hp : 0 < B := by linarith
  refine ⟨1/32768/B,H,A*B^4,by positivity,hH,by positivity,?_⟩
  intro M E S ε h hu he C
  exact (ha h (hb hu ((le_div_iff₀' hp).mp he)) C).trans_eq (by ring)

theorem recovered_wedge (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) (hD : 0 ≤ D) :
    ∃ δ H A : ℝ, 0 < δ ∧ 1 ≤ H ∧ 0 ≤ A ∧
      ∀ {M N : Lorentz} {E F : Tetrad} {a b c d : Vec} {r q : Wedge} {ε η : ℝ},
      M.IsVacuum → N.IsVacuum → r.Range a b → q.Range c d →
      SmoothPiece M E n (r.strip a b) → SmoothPiece N F n (q.strip c d) →
      Joint M N E F a b c d →
      RecoveryNorms n M E (M.volumeOn (r.strip a b)) K D ε →
      RecoveryNorms n N F (N.volumeOn (q.strip c d)) K D η → ε ≤ δ → η ≤ δ →
      ∀ C : Cutoff,
      q.face N (hierarchy n C N F) c d 0 (d 0) -
        r.face M (hierarchy n C M E) a b 0 (a 0) +
        r.sides M (hierarchy n C M E) a b + q.sides N (hierarchy n C N F) c d +
        C.μ/(256*H) * (rawBulk n M E (M.volumeOn (r.strip a b)) +
          rawBulk n N F (N.volumeOn (q.strip c d))) ≤
      A * (ε^4 + η^4) := by
  obtain ⟨δ,H,A,hδ,hH,hA,ha⟩ := recovered_piece n hc hk hD
  refine ⟨δ,H,A,hδ,hH,hA,?_⟩
  intro M N E F a b c d r q ε η hm hn hs ht hl hr h hu hv he hf C
  rw [← Wedge.signed (h.wedge_normal hm hn hs ht hl hr C)
    (hl.wedge hs (.inl h.left.le) C) (hr.wedge ht (.inr h.right.ge) C)]
  linear_combination ha hl hu he C + ha hr hv hf C

end Vacuum.Geometry.Spin.Spherical.Calc
