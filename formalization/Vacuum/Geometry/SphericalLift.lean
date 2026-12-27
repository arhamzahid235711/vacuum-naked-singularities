module

public import Vacuum.Geometry.SphericalGenerator
public import Vacuum.Geometry.LiftComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Actual infinitesimal symmetries of the polar model. Applying an
arbitrary word in these generators to a physical vacuum equation now
requires no reference-chart compatibility hypotheses.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical

open Filter
open scoped Topology

variable {x : Vec}

namespace Mode

variable (m : Mode)

theorem D_screen (hx : x ∈ region) (i : Slot) :
    D (m.vector x) (fun y => speed y • axis i) x =
      (speed x * (-slope x*m.boost.numerator x-m.rotation.twist x-m.dilation)) • axis i := by
  rw [D_smul _ (speed_diff hx) (differentiableAt_const _),D_const,smul_zero,zero_add,
    m.D_speed_vector hx]

theorem bracket (hx : x ∈ region) (i : Slot) :
    br (field i) m.generator.Z x = Lie.series field m.generator.F i x := by
  have hr := (radius_pos hx).ne'
  have hf := (factor_pos x).ne'
  funext k
  fin_cases i <;> fin_cases k <;>
    simp [br,field,generator,m.D_vector hx,m.D_screen hx,derivative,
      Lie.series,Lie.basis_apply,Lie.Generator.F,Lie.full,spin,Coefficients.matrix,
      Fin.sum_univ_four] <;> first | ring1 | (unfold speed; field_simp)

theorem adapted (hx : x ∈ region) : Lie.Adapted m.generator field x := by
  have hd := (m.matrix_reg hx 1).differentiableAt one_ne_zero
  exact ⟨m.vector_reg hx 2,fun i => differentiableAt_pi.mp (differentiableAt_pi.mp hd i),
    Eventually.of_forall (fun y => Lie.skew_matrix (m.spin y)),
    (region_open.eventually_mem hx).mono fun _ hy => m.bracket hy⟩

theorem smooth (hx : x ∈ region) (n : ℕ) : Lie.Smooth m.generator n x :=
  ⟨m.vector_reg hx n,m.matrix_reg hx n⟩

/-- The exact u factor in the lowering entry of the complex spin action. -/
def leakage (x : Vec) : ℂ :=
  ⟨-m.boost.grad₁ x/(radius x*factor x),m.boost.grad₂ x/(radius x*factor x)⟩

theorem lowering (x : Vec) :
    (Lie.project (m.generator.A x)).C = (x 0 : ℂ) * m.leakage x := by
  apply Complex.ext <;>
    simp [Lie.project,generator,spin,leakage,Coefficients.matrix,Coefficients.C] <;> ring

theorem leakage_reg (hx : x ∈ region) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n m.leakage x := by
  have hf : ContDiffAt ℝ n factor x := by unfold factor; fun_prop
  have hr : ContDiffAt ℝ n radius x := by unfold radius; fun_prop
  have hn := mul_ne_zero (radius_pos hx).ne' (factor_pos x).ne'
  exact mk_regular ((m.boost.grad₁_reg x n).neg.div (hr.mul hf) hn)
    ((m.boost.grad₂_reg x n).div (hr.mul hf) hn)

end Mode

def words (I : List Mode) : List Lie.Generator := I.map Mode.generator

theorem ready (I : List Mode) (hx : x ∈ region) : Lie.Ready (words I) field x := by
  constructor
  · intro g hg
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hg
    exact m.adapted hx
  · intro g hg
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hg
    exact m.smooth hx _

theorem commuted (I : List Mode) (hx : x ∈ region)
    {M : Lorentz} {E : Tetrad} (h : FrameTwo M E x) (hv : M.IsVacuum)
    (hg : ContDiffAt ℝ (↑(I.length+3 : ℕ)) M.g x)
    (he : ∀ i, ContDiffAt ℝ (↑(I.length+1 : ℕ)) (E i) x) :
    let Y := Lie.lifted (words I) (W M E)
    Lie.principalPart E Y x - Lie.model (polar x) (Y x) =
      Lie.transported (words I) (Lie.residual M spacetime E field (W M E)) x +
      Lie.principalPart (E-field) Y x := by
  apply Lie.commuted_vacuum (ready I hx) h hv _ _ (frame hx) (model hx)
  · simpa [words] using hg
  · simpa [words] using he

end Vacuum.Geometry.Spin.Spherical
