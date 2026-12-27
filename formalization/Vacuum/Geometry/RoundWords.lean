module

public import Vacuum.Geometry.RoundSigns
public import Vacuum.Geometry.RoundGlobal
public import Vacuum.Geometry.ShellReserve

/-!
All curvature and correction commutations on a vacuum overlap, even
at the smoothed front. No separate derivative matching on the overlap
is imposed.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Filter Complex
open scoped Topology

structure Covered (M N : Lorentz) (E F : Tetrad) (n : ℕ) (x : Vec) : Prop where
  point : angles x ∈ punctured
  overlap : TransitionAt M N E F changeChart changePhase x
  front : Reserve M E n x
  back : Reserve N F n (changeChart x)
  vacuum : M.IsVacuum

namespace Covered
variable {M N : Lorentz} {E F : Tetrad} {n : ℕ} {x : Vec}
  (h : Covered M N E F n x)
include h

theorem germ : ∀ᶠ y in 𝓝 x, Covered M N E F n y := by
  filter_upwards [angles.continuous.continuousAt.eventually (punctured_open.eventually_mem h.point),
    transition_near h.overlap h.front.toFrameTwo h.back.toFrameTwo,h.front.germ,
    h.overlap.isometry.diff.continuousAt.eventually h.back.germ] with y hy hn hl hr
  exact ⟨hy,hn,hl,hr,h.vacuum⟩

theorem words_transfer (J : Index) (hj : J.length ≤ n) :
    (∀ i, curvatureWord (modes J) N F (changeChart x) i =
      wordSign J * dyadPhase (changePhase x) i * curvatureWord (modes J) M E x i) ∧
    correctionWord (modes J) N F (changeChart x) = wordSign J * correctionWord (modes J) M E x := by
  induction J generalizing x with
  | nil =>
    simp only [modes,List.map_nil,curvatureWord,words,Lie.lifted,wordSign,one_mul,
      correctionWord,scalarWord]
    exact ⟨h.overlap.dyad_W h.vacuum (chart_smooth h.point 3),h.overlap.correction⟩
  | cons i J ih =>
    have he := h.germ.mono fun _ hy => ih hy (Nat.le_trans (by simp) hj)
    have hh : (modes J).length ≤ n := by simpa [modes] using (Nat.le_trans
      (show J.length ≤ (i::J).length by simp) hj)
    have hl := h.front.weaken hh
    have hr := h.back.weaken hh
    constructor
    · intro j
      have ht := counterpart_lift (basisMode i) h.point
        (hl.curvature.differentiableAt one_ne_zero) (hr.curvature.differentiableAt one_ne_zero)
        (he.mono fun _ h' => h'.1) j
      rw [counterpart_basis,rescale_lift] at ht
      change (basisMode i).generator.lift (curvatureWord (modes J) N F) (changeChart x) j =
        wordSign (i::J) * dyadPhase (changePhase x) j *
          (basisMode i).generator.lift (curvatureWord (modes J) M E) x j
      rw [wordSign,mul_assoc (parity i : ℂ),mul_assoc (parity i : ℂ),← ht,
        ← mul_assoc,parity_sq,one_mul]
    · have ht := counterpart_travel (basisMode i) h.point
        (hl.repair.differentiableAt one_ne_zero) (hr.repair.differentiableAt one_ne_zero)
        (he.mono fun _ h' => h'.2)
      rw [counterpart_basis,rescale_travel] at ht
      change travel (basisMode i) (correctionWord (modes J) N F) (changeChart x) =
        wordSign (i::J) * travel (basisMode i) (correctionWord (modes J) M E) x
      rw [wordSign,mul_assoc,← ht,← mul_assoc,parity_sq,one_mul]

end Covered
end Vacuum.Geometry.Spin.Spherical.Round
