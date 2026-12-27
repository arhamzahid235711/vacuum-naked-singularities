module

public import Vacuum.Geometry.HierarchyGauss
import Mathlib.Tactic.FinCases

/-!
The unweighted normal trace is fixed by the common first geometric
jet. Each generator is tangent to the front. Its lowering coefficient
vanishes there. Hence arbitrary commuted traces of slots 1–4 and of
the correction agree without any matching of W₀ or higher jets.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter Shell
open scoped Topology

variable {M N : Lorentz} {E F : Tetrad} {x : Vec} {n : ℕ} {J : List Mode}

theorem matched_near (h : JetMatch M N E F x) :
    ∀ᶠ y in 𝓝 x, y 0 = 0 → JetMatch M N E F y := by
  filter_upwards [h.left.front_near,h.right.front_near,eventually_eventually_nhds.mpr h.trace]
    with y hl hr ht
  exact fun hy => ⟨hl hy,hr hy,ht⟩

theorem front_tangent (m : Mode) (h : x 0 = 0) : m.vector x 0 = 0 := by
  simp [Mode.vector,h]

theorem action_trace (m : Mode) {Y Z : Pack} (h : x 0 = 0)
    (he : ∀ i : Fin 5, i ≠ 0 → Y i = Z i) (i : Fin 5) (hi : i ≠ 0) :
    Lie.action (m.generator.A x) Y i = Lie.action (m.generator.A x) Z i := by
  have hn : next Y i = next Z i := by
    fin_cases i <;> simp [next,he 1 (by decide),he 2 (by decide),he 3 (by decide),he 4 (by decide)]
  simp only [Lie.action,term,m.lowering,h,Complex.ofReal_zero,zero_mul,mul_zero,add_zero,he i hi,hn]

theorem word_trace (h : JetMatch M N E F x) (hm : M.IsVacuum) (hn : N.IsVacuum)
    (hl : Reserve M E J.length x) (hr : Reserve N F J.length x) :
    (∀ i : Fin 5, i ≠ 0 → curvatureWord J M E x i = curvatureWord J N F x i) ∧
      correctionWord J M E x = correctionWord J N F x := by
  induction J generalizing x with
  | nil => exact ⟨fun _ hi => h.W_eq hm hn hi,h.correction_eq⟩
  | cons m J ih =>
    have hl' := hl.weaken (k:=J.length) (by simp)
    have hr' := hr.weaken (k:=J.length) (by simp)
    have ht : ∀ᶠ y in 𝓝 x, y 0 = 0 →
        (∀ i : Fin 5, i ≠ 0 → curvatureWord J M E y i = curvatureWord J N F y i) ∧
          correctionWord J M E y = correctionWord J N F y := by
      filter_upwards [matched_near h,hl'.germ,hr'.germ] with y hy ha hb
      exact fun he => ih (hy he) ha hb
    have hv := front_tangent m h.left.front
    constructor
    · intro i hi
      have ha := hl'.curvature.differentiableAt one_ne_zero
      have hb := hr'.curvature.differentiableAt one_ne_zero
      have hd := D_front_congr h.left.front hv
        (differentiableAt_pi.mp ha i) (differentiableAt_pi.mp hb i)
        (ht.mono fun _ hy he => (hy he).1 i hi)
      have he := action_trace m h.left.front (ih h hl' hr').1 i hi
      change D (m.vector x) (curvatureWord J M E) x i +
          Lie.action (m.generator.A x) (curvatureWord J M E x) i =
        D (m.vector x) (curvatureWord J N F) x i +
          Lie.action (m.generator.A x) (curvatureWord J N F x) i
      rw [Lie.D_pi _ ha,Lie.D_pi _ hb,hd,he]
    · exact D_front_congr h.left.front hv
        (hl'.repair.differentiableAt one_ne_zero) (hr'.repair.differentiableAt one_ne_zero)
        (ht.mono fun _ hy he => (hy he).2)

theorem hierarchy_normal (h : JetMatch M N E F x) (hm : M.IsVacuum) (hn : N.IsVacuum)
    (hl : Reserve M E n x) (hr : Reserve N F n x) (C : Cutoff) :
    M.volumeDensity x * hierarchy n C M E x 0 = N.volumeDensity x * hierarchy n C N F x 0 := by
  rw [hierarchical_u h.left,hierarchical_u h.right]
  have he : uHierarchy n M E x = uHierarchy n N F x := by
    apply Finset.sum_congr rfl
    intro I hi
    obtain ⟨ha,hp⟩ := word_trace h hm hn (hl.weaken (modes_le hi)) (hr.weaken (modes_le hi))
    rw [uDensity,uDensity,ha 2 (by decide),ha 3 (by decide),ha 4 (by decide),hp]
  unfold Lorentz.volumeDensity Lorentz.detG
  rw [h.metric,he]

end Vacuum.Geometry.Spin.Spherical.Calc
