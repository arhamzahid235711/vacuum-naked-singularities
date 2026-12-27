module

public import Vacuum.Geometry.WedgeFaces

/-!
The signed-shell estimate on every ratio interval in the actual
band. All constants come from the single compact reference domain
and are independent of the interval. The working upper endpoint
1/5 and overlap endpoint 1/3 are both allowed.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.RatioBand

open Set MeasureTheory Shell

variable {a b D : ℝ}

theorem split_exact (ha : a ≤ 0) (hb : 0 ≤ b) : strip a 0 ∪ strip 0 b = strip a b := by
  apply Subset.antisymm (front ha hb)
  intro x hx
  obtain ⟨hv,hs,he⟩ := strip_iff.mp hx
  rcases le_total (x 0/x 1) 0 with h|h
  · exact .inl (strip_iff.mpr ⟨hv,⟨hs.1,h⟩,he⟩)
  · exact .inr (strip_iff.mpr ⟨hv,⟨h,hs.2⟩,he⟩)

def wall (M : Lorentz) (X : Vec → Vec) (t : ℝ) :=
  ∫ y in faceSet (start 0) (stop 0) 0,
    let x := Wedge.ratio.map (liftFace 0 t y)
    M.volumeDensity x * sloped t (X x)

theorem wall_eq (M : Lorentz) (X : Vec → Vec) (a b t : ℝ) :
    Wedge.ratio.face M X (start a) (stop b) 0 t = wall M X t := by
  have he : faceSet (start a) (stop b) 0 = faceSet (start 0) (stop 0) 0 := by
    unfold faceSet
    congr 1
  rw [optical_face,wall,he]
  simp only [Wedge.ratio,mul_one]

theorem estimate (n : ℕ) (hD : 0 ≤ D) :
    ∃ δ H A : ℝ, 0 < δ ∧ 1 ≤ H ∧ 0 ≤ A ∧
      ∀ {M N : Lorentz} {E F : Tetrad} {a b ε η : ℝ},
      a ∈ Icc (-1:ℝ) 0 → b ∈ Icc 0 (1/3:ℝ) →
      M.IsVacuum → N.IsVacuum →
      SmoothPiece M E n (strip a 0) → SmoothPiece N F n (strip 0 b) →
      Joint M N E F (start a) (stop 0) (start 0) (stop b) →
      RecoveryNorms n M E (M.volumeOn (strip a 0)) full D ε →
      RecoveryNorms n N F (N.volumeOn (strip 0 b)) full D η → ε ≤ δ → η ≤ δ →
      ∀ C : Cutoff,
      wall N (hierarchy n C N F) b - wall M (hierarchy n C M E) a +
        Wedge.ratio.sides M (hierarchy n C M E) (start a) (stop 0) +
        Wedge.ratio.sides N (hierarchy n C N F) (start 0) (stop b) +
        C.μ/(256*H) * (rawBulk n M E (M.volumeOn (strip a 0)) +
          rawBulk n N F (N.volumeOn (strip 0 b))) ≤
      A * (ε^4 + η^4) := by
  obtain ⟨δ,H,A,hδ,hH,hA,ha⟩ := recovered_wedge n (compact _ _) included hD
  refine ⟨δ,H,A,hδ,hH,hA,?_⟩
  intro M N E F a b ε η hl hr hm hn hs ht h hu hv he hf C
  have hh := ha hm hn (range hl.2) (range hr.1) hs ht h hu hv he hf C
  rw [wall_eq,wall_eq] at hh
  exact hh

end Vacuum.Geometry.Spin.Spherical.Calc.RatioBand
