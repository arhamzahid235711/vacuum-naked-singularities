module

public import Vacuum.Global.FrontInterior

/-!
# Connecting the classical interior test to the regular Weyl component

The tangent extreme component is W₄ in the reversed chart. Only its
modulus matters. The transfer needs a uniform transverse modulus at the
front and classical convergence at fixed positive distance. No separate
uniform bound or limit on the front is imposed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global
open Geometry Geometry.Spin

theorem tidal_eq_W4 {M : Lorentz} {E : Tetrad} {x : Vec} (h : NullAt M E x)
    (hv : M.IsVacuum) : tidalSquare M E x = 4 * ‖W M E x 4‖^2 := by
  simp [tidalSquare,h.table hv,write,Spin.code,table,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  ring

def SmoothFront.W4 (F : SmoothFront) := W F.metric F.frame F.point 4

theorem SmoothFront.tidal_eq (F : SmoothFront) (hv : F.metric.IsVacuum) :
    F.tidal = 4 * ‖F.W4‖ ^ 2 := tidal_eq_W4 F.adapted.here hv


private theorem sq_cont {x y B ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : y ≤ B) (hb : 0 < B) (hd : |x-y| < min 1 (ε / (4*(2*B+1)))) :
    |4*x^2 - 4*y^2| < ε := by
  have hsum : x+y ≤ 2*B+1 := by
    linarith only [hm,(abs_lt.mp (lt_min_iff.mp hd).1).2]
  have hs := (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp hd).2
  rw [show 4*x^2 - 4*y^2 = (x-y)*(4*(x+y)) by ring, abs_mul, abs_of_nonneg
    (show 0 ≤ 4*(x+y) by positivity)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 4)) (abs_nonneg _)) hs

namespace Ambient
variable {X I ι : Type*} [TopologicalSpace X] (A : Ambient X I)

/-- Each limiting scalar is computed from the physical Lorentz metric
on an actual interior patch. Equality of connection germs suffices. -/
def InteriorW4 (V : Set X) (s : ℝ) : Prop :=
  ∃ x ∈ V, ∃ i, x ∈ (A.base i).source ∧
    ∃ (M : Lorentz) (E : Tetrad), NullAt M E (A.base i x) ∧ M.IsVacuum ∧
      (A.data i).Γ =ᶠ[𝓝 (A.base i x)] M.Γ ∧ ‖W M E (A.base i x) 4‖ = s

/-- Equicontinuity and convergence of the modulus suffice. In particular,
the choice of polarization does not have to converge. -/
structure WeylRecovery (V : Set X) (l : Filter ι) (F : ι → SmoothFront) where
  vacuum : ∀ᶠ i in l, (F i).metric.IsVacuum
  sample : ι → ℝ → ℂ
  value : ℝ → ℂ
  modulus : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᶠ i in l,
    |‖sample i s‖ - ‖(F i).W4‖| < ε
  limit : ∀ᶠ s in 𝓝[>] (0 : ℝ), Tendsto (fun i => ‖sample i s‖) l (𝓝 ‖value s‖)
  classical : ∀ᶠ s in 𝓝[>] (0 : ℝ), A.InteriorW4 V ‖value s‖

variable {A} {V : Set X} {l : Filter ι} {F : ι → SmoothFront}

theorem InteriorW4.tidal {r : ℝ} (h : A.InteriorW4 V r) : A.InteriorTidal V (4*r^2) := by
  obtain ⟨x,hx,i,hi,M,E,hE,hv,he,rfl⟩ := h
  exact ⟨x,hx,i,hi,M,E,hE.inside,he,tidal_eq_W4 hE hv⟩

namespace WeylRecovery
variable (H : A.WeylRecovery V l F)

include H in
theorem bounded : ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in l, ‖(F i).W4‖ ≤ B := by
  obtain ⟨s,hs,hl⟩ := ((H.modulus 1 (by norm_num)).and H.limit).exists
  refine ⟨‖H.value s‖+2, by positivity, ?_⟩
  filter_upwards [hs,hl.eventually_lt_const (show ‖H.value s‖ < ‖H.value s‖+1 by linarith)]
    with i hi hi'
  linarith only [(abs_lt.mp hi).1, hi']

def front : A.FrontRecovery V l F where
  sample := fun i s => 4*‖H.sample i s‖^2
  value := fun s => 4*‖H.value s‖^2
  modulus := by
    intro ε hε
    obtain ⟨B,hB,hb⟩ := H.bounded
    filter_upwards [H.modulus (min 1 (ε / (4*(2*B+1)))) (by positivity)] with s hs
    filter_upwards [hs,hb,H.vacuum] with i hi hi' hv
    rw [(F i).tidal_eq hv]
    exact sq_cont (norm_nonneg _) (norm_nonneg _) hi' hB hi
  limit := by
    filter_upwards [H.limit] with s hs
    exact (hs.pow 2).const_mul 4
  classical := by
    filter_upwards [H.classical] with s hs
    exact hs.tidal

end WeylRecovery
end Ambient
end Vacuum.Global
