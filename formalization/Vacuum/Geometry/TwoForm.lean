module

public import Vacuum.Geometry.NullGeometry
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The stress of a two-form represented by a skew endomorphism A, where
F(v,w)=g(Av,w). The conventional squared contraction of F is −tr(A²)
in this representation. All contractions below use the physical metric.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

abbrev Operator := Vec →L[ℝ] Vec

def operatorTrace (A : Operator) : ℝ := ∑ i, A (axis i) i

namespace Lorentz

variable (M : Lorentz) {x K N : Vec} {J : Fin 2 → Vec} {A : Operator}

def Skew (x : Vec) (A : Operator) : Prop :=
  ∀ u v, M.g x (A u) v + M.g x u (A v) = 0

/-- The two-form built from the physical metric and its skew endomorphism. -/
def form (x : Vec) (A : Operator) (u v : Vec) : ℝ := M.g x (A u) v

/-- Maxwell stress, bilinear in the direction slots. -/
def stress (x : Vec) (A : Operator) (u v : Vec) : ℝ :=
  M.g x (A u) (A v) + M.g x u v * operatorTrace (A.comp A) / 4

/-- The future current is the negative of the raised stress applied to
the observer. -/
def stressCurrent (A : Operator) (T : Vec) : Vec :=
  A (A T) - (operatorTrace (A.comp A) / 4) • T

def curvatureEnd (x a b : Vec) : Operator :=
  -(D a M.Γ x b - D b M.Γ x a + (M.Γ x a).comp (M.Γ x b) - (M.Γ x b).comp (M.Γ x a))

theorem curvatureEnd_apply (x a b v : Vec) : M.curvatureEnd x a b v = -M.R x a b v := rfl

theorem curvatureEnd_skew (hx : x ∈ M.domain) (a b : Vec) :
    M.Skew x (M.curvatureEnd x a b) := by
  intro u v
  rw [M.curvatureEnd_apply, M.curvatureEnd_apply, map_neg, neg_apply, map_neg,
    ← neg_add, M.R_adjoint hx, neg_zero]

theorem curvatureEnd_form (hx : x ∈ M.domain) (a b u v : Vec) :
    M.form x (M.curvatureEnd x a b) u v = M.rm x u v a b := by
  rw [M.rm_exchange hx, M.rm_skew_last hx, form, M.curvatureEnd_apply, map_neg, neg_apply]
  rfl

variable {M}

theorem Skew.flip (h : M.Skew x A) (hx : x ∈ M.domain) (u v : Vec) :
    M.form x A u v = -M.form x A v u := by
  rw [form, form, M.g_symm hx (A v)]
  exact eq_neg_of_add_eq_zero_left (h u v)

theorem Skew.diag (h : M.Skew x A) (hx : x ∈ M.domain) (u : Vec) :
    M.g x (A u) u = 0 := by
  have e := h u u
  rw [M.g_symm hx u] at e
  linear_combination e / 2

theorem Skew.current_pair (h : M.Skew x A) (T v : Vec) :
    M.g x (stressCurrent A T) v = -M.stress x A T v := by
  rw [stressCurrent, stress, map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]
  linear_combination h (A T) v

theorem IsScreen.trace_square (s : M.IsScreen x K J) (n : M.IsPartner x K N J)
    (h : M.Skew x A) :
    operatorTrace (A.comp A) = M.g x (A K) (A N) -
      ∑ i, ∑ j, (M.gram x J)⁻¹ i j * M.g x (A (J j)) (A (J i)) := by
  have e := s.trace n (A.comp A).toLinearMap
  change operatorTrace (A.comp A) = -M.g x N (A (A K)) / 2 -
    M.g x K (A (A N)) / 2 + ∑ i, M.screenDual x J i (A (A (J i))) at e
  have hs (u v : Vec) : M.g x u (A (A v)) = -M.g x (A u) (A v) :=
    eq_neg_of_add_eq_zero_right (h u (A v))
  rw [e, hs, hs, M.g_symm s.at_point (A N)]
  simp only [screenDual_apply, hs, mul_neg, Finset.sum_neg_distrib]
  ring


theorem IsScreen.zero_stress (s : M.IsScreen x K J) (n : M.IsPartner x K N J)
    (h : M.Skew x A)
    (hN : M.form x A K N = 0) (hK : ∀ i, M.form x A K (J i) = 0)
    (hJ : ∀ i j, M.form x A (J i) (J j) = 0) (T : Vec) :
    M.stress x A K T = 0 := by
  unfold form at hN hK hJ
  have ha : A K = 0 := by
    apply M.g_ext s.at_point
    intro v
    obtain ⟨w,rfl⟩ := s.frame_surjective n v
    simp [frame_apply,hN,hK,h.diag s.at_point]
  have hv (i : Fin 2) : M.g x K (A (J i)) = 0 := by
    have e := h K (J i)
    simpa [ha] using e
  have he (i j : Fin 2) : M.g x (A (J j)) (A (J i)) = 0 := by
    rw [s.pair_project (hv j) (hv i)]
    simp [hJ]
  simp [stress, s.trace_square n h, ha, he]

theorem IsScreen.pair_orthonormal (s : M.IsScreen x K J) (n : M.IsPartner x K N J)
    (hg : M.gram x J = 1) (u v : Vec) :
    M.g x u v = -M.g x u K * M.g x v N / 2 - M.g x u N * M.g x v K / 2 +
      (M.g x u (J 0) * M.g x v (J 0) + M.g x u (J 1) * M.g x v (J 1)) := by
  have e (i : Fin 2) : M.screenDual x J i v = M.g x v (J i) := by
    rw [screenDual_apply, hg, M.g_symm s.at_point v]
    simp [Matrix.one_apply]
  rw [s.pair_full n, M.g_symm s.at_point N, M.g_symm s.at_point K, Fin.sum_univ_two,e,e]

/-- The precise initial null flux used in MG for a unit screen. -/
theorem IsScreen.null_flux (s : M.IsScreen x K J) (n : M.IsPartner x K N J)
    (h : M.Skew x A) (hg : M.gram x J = 1) :
    M.stress x A K ((1/2:ℝ) • (K + N)) =
      ((M.form x A K (J 0))^2 + (M.form x A K (J 1))^2) / 2 +
      (M.form x A K N)^2 / 8 + (M.form x A (J 0) (J 1))^2 / 2 := by
  have he : operatorTrace (A.comp A) = M.g x (A K) (A N) -
      (M.g x (A (J 0)) (A (J 0)) + M.g x (A (J 1)) (A (J 1))) := by
    rw [s.trace_square n h, hg]
    simp [Fin.sum_univ_two]
  have hf (u v : Vec) : M.g x (A u) v = -M.g x (A v) u := h.flip s.at_point _ _
  rw [stress, he, map_smul, map_add, map_smul, map_add, map_smul, map_add, s.null, n.paired,
    s.pair_orthonormal n hg (A K) (A K),
    s.pair_orthonormal n hg (A K) (A N), s.pair_orthonormal n hg (A (J 0)) (A (J 0)),
    s.pair_orthonormal n hg (A (J 1)) (A (J 1))]
  simp only [form, smul_eq_mul, h.diag s.at_point, hf N K,
    hf (J 0) K, hf (J 0) N, hf (J 1) K, hf (J 1) N, hf (J 1) (J 0)]
  ring

end Lorentz
end Vacuum.Geometry
