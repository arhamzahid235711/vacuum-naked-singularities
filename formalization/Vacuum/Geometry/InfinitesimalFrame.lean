module

public import Vacuum.Geometry.FrameSeries
public import Vacuum.Geometry.SpinCodazzi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
Infinitesimal frame symmetry and preservation of the connection.
Only the first-order bracket condition and skewness of the prescribed
infinitesimal frame action are used. The differentiated identity for
the connection is a conclusion.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Lie

open Filter
open scoped Topology

structure Generator where
  Z : Vec → Vec
  A : Vec → Mat
  scale : ℝ

def Generator.F (G : Generator) (x : Vec) : Mat := full (G.A x) G.scale

structure Adapted (G : Generator) (E : Tetrad) (x : Vec) : Prop where
  vector : ContDiffAt ℝ 2 G.Z x
  matrix : Diff G.A x
  skew : ∀ᶠ y in 𝓝 x, Skew (G.A y)
  bracket : ∀ᶠ y in 𝓝 x, ∀ i, br (E i) G.Z y = series E G.F i y

def omega (M : Lorentz) (E : Tetrad) (i : Slot) (x : Vec) : Mat := raised M E x i

theorem omega_skew (M : Lorentz) (E : Tetrad) (i : Slot) (x : Vec) :
    Skew (omega M E i x) := skew_matrix (coeff M E x (E i x))

variable {M : Lorentz} {E : Tetrad} {x : Vec} {G : Generator}

theorem omega_diff (h : FrameTwo M E x) (i : Slot) : Diff (omega M E i) x := by
  intro j k
  fin_cases k
  · exact (div_diff (h.rot_diff i j 1).neg 2).congr_of_eventuallyEq
      (h.frame_near.mono fun _ hy => hy.raised_N i j)
  · exact (div_diff (h.rot_diff i j 0).neg 2).congr_of_eventuallyEq
      (h.frame_near.mono fun _ hy => hy.raised_L i j)
  · exact (h.rot_diff i j 2).congr_of_eventuallyEq
      (h.frame_near.mono fun _ hy => hy.raised_e i j (Or.inl rfl))
  · exact (h.rot_diff i j 3).congr_of_eventuallyEq
      (h.frame_near.mono fun _ hy => hy.raised_e i j (Or.inr rfl))

def change (G : Generator) (M : Lorentz) (E : Tetrad) (x : Vec) (i : Slot) : Mat :=
  dMat G.A (E i x) x + dMat (omega M E i) (G.Z x) x +
    cross (G.A x) (omega M E i x) + ∑ k, G.F x i k • omega M E k x

namespace Adapted

variable (g : Adapted G E x)
include g

theorem F_diff : Diff G.F x := g.matrix.full _

theorem skew_here : Skew (G.A x) := g.skew.self_of_nhds

theorem bracket_here (i : Slot) :
    br (E i) G.Z x = basis E x (G.F x i) := g.bracket.self_of_nhds i

theorem change_skew (h : FrameTwo M E x) (i : Slot) : Skew (change G M E x i) :=
  (((dMat_skew g.skew g.matrix _).add
    (dMat_skew (Eventually.of_forall (omega_skew M E i)) (omega_diff h i) _)).add
    (g.skew_here.cross (omega_skew M E i x))).add
    (skew_sum _ fun j => (omega_skew M E j x).smul _)

theorem change_row (M : Lorentz) (i j : Slot) :
    change G M E x i j =
    (∑ k, G.F x j k • omega M E i x k) + dMat G.F (E i x) x j +
      (∑ k, G.F x i k • omega M E k x j) -
      ((∑ k, omega M E i x j k • G.F x k) - dMat (omega M E i) (G.Z x) x j) := by
  funext k
  have hd : dMat G.F (E i x) x j k = dMat G.A (E i x) x j k :=
    d_full g.matrix G.scale j k (E i x)
  have he : cross (G.A x) (omega M E i x) = cross (G.F x) (omega M E i x) :=
    (cross_full _ _ _).symm
  simp only [change,he,cross,Pi.add_apply,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,hd]
  abel

theorem variation_frame (h : FrameTwo M E x) (i j : Slot) :
    M.variation G.Z (E i) (E j) x = basis E x (change G M E x i j) := by
  have hb (k : Slot) : br (E k) G.Z =ᶠ[𝓝 x] series E G.F k :=
    g.bracket.mono fun _ hy => hy k
  have ha (k l : Slot) : M.along (E k) (E l) =ᶠ[𝓝 x] series E (omega M E k) l :=
    h.frame_near.mono fun _ hy => hy.expand_along k l
  have he (k l : Slot) : M.along (E k) (E l) x = basis E x (omega M E k x l) :=
    (ha k l).self_of_nhds
  have hf (k l : Slot) : M.cov id (E k x) (E l) x = basis E x (omega M E k x l) := he k l
  rw [Lorentz.variation,along_congr_right M _ (hb j),
    along_congr_left M (hb i).self_of_nhds,along_series,br_congr_left (ha i j),
    br_series G.Z (omega_diff h i) h.diff,g.change_row]
  rw [show M.along (E i) (series E G.F j) x =
      M.cov id (E i x) (series E G.F j) x from rfl,cov_series M g.F_diff h.diff]
  simp only [map_add,map_sub,map_sum,map_smul,he,hf,g.bracket_here]

theorem change_zero (h : FrameTwo M E x) (i : Slot) : change G M E x i = 0 := by
  apply skew_symmetric_zero _ (g.change_skew h) _ i
  intro a b k
  have e := M.variation_symmetric h.here.inside (h.regular a) (h.regular b) g.vector
  rw [g.variation_frame h,g.variation_frame h] at e
  exact congrFun (basis_injective h.here e) k

end Adapted
end Vacuum.Geometry.Spin.Lie
