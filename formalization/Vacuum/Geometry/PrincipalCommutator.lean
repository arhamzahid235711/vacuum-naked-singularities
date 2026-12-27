module

public import Vacuum.Geometry.DefectRows
import Mathlib.Tactic.Abel

/-!
High-order principal commutators. The terms with j+1 derivatives
on curvature cancel. The proof uses actual first-order operators,
a geometric bracket identity, and induction on arbitrary Lie words.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

namespace Lie

variable {x : Vec} {E : Tetrad} {Y V : Vec → Pack} {G : Generator}

theorem rawJet_diff (h : ∀ i, DifferentiableAt ℝ (E i) x) (hy : ContDiffAt ℝ 2 Y x) :
    DifferentiableAt ℝ (rawJet E Y) x :=
  differentiableAt_pi.mpr fun i => directional_diff hy (h i)

theorem principal_diff (h : ∀ i, DifferentiableAt ℝ (E i) x) (hy : ContDiffAt ℝ 2 Y x) :
    DifferentiableAt ℝ (principalPart E Y) x :=
  symL.differentiableAt.comp x (rawJet_diff h hy)

theorem principal_add (E : Tetrad) (hy : DifferentiableAt ℝ Y x)
    (hv : DifferentiableAt ℝ V x) :
    principalPart E (fun y => Y y + V y) x =
      principalPart E Y x + principalPart E V x := by
  have he : rawJet E (fun y => Y y + V y) x = rawJet E Y x + rawJet E V x :=
    funext fun _ => D_add _ hy hv
  rw [principalPart,he,symbol_add]; rfl

theorem principal_bracket (h : ∀ i, DifferentiableAt ℝ (E i) x)
    (hz : DifferentiableAt ℝ G.Z x) (hy : ContDiffAt ℝ 2 Y x) :
    D (G.Z x) (principalPart E Y) x -
      principalPart E (fun y => D (G.Z y) Y y) x =
      principalPart (fun i => br G.Z (E i)) Y x := by
  have he : D (G.Z x) (rawJet E Y) x - rawJet E (fun y => D (G.Z y) Y y) x =
      rawJet (fun i => br G.Z (E i)) Y x := by
    funext i
    rw [Pi.sub_apply,D_pi _ (rawJet_diff h hy)]
    exact br_apply hy hz (h i)
  unfold principalPart
  rw [D_symbol _ (rawJet_diff h hy),← symbol_sub,he]

theorem principal_commute (h : ∀ i, DifferentiableAt ℝ (E i) x)
    (hz : DifferentiableAt ℝ G.Z x) (ha : Diff G.A x) (hy : ContDiffAt ℝ 2 Y x) :
    G.rows (principalPart E Y) x - principalPart E (G.lift Y) x =
      principalPart (fun i => br G.Z (E i)) Y x +
        primed (G.A x) (principalPart E Y x) + G.scale • principalPart E Y x -
        principalPart E (fun y => action (G.A y) (Y y)) x := by
  unfold Generator.lift
  rw [Generator.rows,principal_add _ (directional_diff hy hz)
    (action_diff ha (hy.differentiableAt (by norm_num))),← principal_bracket h hz hy]
  abel

end Lie

namespace Spherical.Calc.Defect

variable {q : Data} {x : Vec}

def error (J : List Mode) (q : Data) (x : Vec) :=
  Lie.transported (words J) (Lie.principalPart (drift q.1) q.2) x -
    Lie.principalPart (drift q.1) (Lie.lifted (words J) q.2) x

theorem lifted_two (J : List Mode) (hx : x ∈ patch)
    (h : test (J.length+1) q x) :
    ContDiffAt ℝ 2 (Lie.lifted (words J) q.2) x := by
  have hs : ∀ g ∈ words J, Lie.Smooth g (2 + (words J).length - 1) x := by
    intro g hg
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hg
    exact m.smooth hx.1 _
  have he := Lie.lifted_reg (Y:=q.2) (words J) 2 hs
  rw [Nat.cast_ofNat] at he
  apply he
  exact h.2.of_le (Nat.cast_le.mpr (by simp [words]; omega))

theorem step (J : List Mode) (m : Mode) (he : RowsBound scale J.length (error J))
    (hx : x ∈ patch) (h : test (J.length+1) q x) :
    let V := Lie.lifted (words J) q.2
    let X := drift q.1
    let F := Lie.principalPart X V
    error (m::J) q x =
      m.generator.rows (error J q) x +
      (Lie.principalPart (brackets m q.1) V x +
        Lie.primed (m.generator.A x) (F x) + m.generator.scale • F x -
        Lie.principalPart X (fun y => Lie.action (m.generator.A y) (V y)) x) := by
  dsimp only
  have hv := lifted_two J hx h
  have hh := drift_diff h.velocity
  have hd := m.adapted hx.1
  have ha :
      Lie.transported (words J) (Lie.principalPart (drift q.1) q.2) =
        fun y => error J q y + Lie.principalPart (drift q.1)
          (Lie.lifted (words J) q.2) y := by
    funext y
    rw [error,sub_add_cancel]
  change m.generator.rows
      (Lie.transported (words J) (Lie.principalPart (drift q.1) q.2)) x -
    Lie.principalPart (drift q.1) (m.generator.lift (Lie.lifted (words J) q.2)) x = _
  rw [ha,Lie.Generator.rows_add _ (he.diff hx h) (Lie.principal_diff hh hv),add_sub_assoc,
    Lie.principal_commute hh (hd.vector.differentiableAt (by norm_num)) hd.matrix hv]
  rfl

theorem expansion (J : List Mode) : RowsBound scale J.length (error J) := by
  induction J with
  | nil =>
    apply RowsBound.zero.eq
    intro q x _ _
    simp [error,words,Lie.transported,Lie.lifted]
  | cons m J ih =>
    have hy : PackBound packInputs.scale J.length (Lie.lifted (words J)) := ⟨filtration J⟩
    have h₁ := principal hy
    have h₂ := bracket hy m
    have h₃ := ((h₂.add (h₁.primed m)).add (h₁.smul m.generator.scale)).sub
      (principal (hy.acted m))
    apply ((ih.lift m).add h₃).eq
    exact fun _ _ hx h => (step J m ih hx h).symm

end Spherical.Calc.Defect
end Vacuum.Geometry.Spin
